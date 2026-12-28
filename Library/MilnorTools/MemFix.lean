/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Library.MilnorTools.PureMinusOne
import Library.ParkingComplex.Step81.Main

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

private abbrev Vec (n : ℕ) := Fin n → ℝ

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def form {n : ℕ} (B : Mat n) (x y : Vec n) : ℝ := x ⬝ᵥ (B *ᵥ y)

private def root {n : ℕ} (j : Fin n) : Vec n := Pi.single j 1

private def IsFinCox {n : ℕ} (B : Mat n) : Prop :=
  B.PosDef ∧ ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ B i j = -Real.sqrt (B i i * B j j) * Real.cos (Real.pi / m) ∧
    (m % 2 = 1 → B i i = B j j)

private def IsFinIrr {n : ℕ} (B : Mat n) : Prop :=
  IsFinCox B ∧ 0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, B i j ≠ 0

private noncomputable def refl {n : ℕ} (B : Mat n) (r : Vec n) : Mat n :=
  1 - (2 / form B r r) • vecMulVec r (B *ᵥ r)

private noncomputable def sref {n : ℕ} (B : Mat n) (i : Fin n) : Mat n := refl B (root i)

private def InW {n : ℕ} (B : Mat n) (g : Mat n) : Prop := ∃ l : List (Fin n), g = (l.map (sref B)).prod

private def InWL {n : ℕ} (B : Mat n) (L : Finset (Fin n)) (g : Mat n) : Prop :=
  ∃ l : List (Fin n), (∀ i ∈ l, i ∈ L) ∧ g = (l.map (sref B)).prod

private def IsRoot {n : ℕ} (B : Mat n) (r : Vec n) : Prop := ∃ (g : Mat n) (i : Fin n), InW B g ∧ r = g *ᵥ root i

private def IsPosRoot {n : ℕ} (B : Mat n) (r : Vec n) : Prop := IsRoot B r ∧ ∀ i, 0 ≤ r i

private def VL {n : ℕ} (L : Finset (Fin n)) : Submodule ℝ (Vec n) := Submodule.span ℝ (root '' (L : Set (Fin n)))

private def Fix {n : ℕ} (g : Mat n) : Submodule ℝ (Vec n) := LinearMap.ker (Matrix.toLin' (g - 1))

private def Neg {n : ℕ} (g : Mat n) : Submodule ℝ (Vec n) := LinearMap.ker (Matrix.toLin' (g + 1))

private noncomputable def lT {n : ℕ} (g : Mat n) : ℕ := (1 - g).rank

private def IsBip {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) : Prop :=
  (∀ j, χ j = 0 ∨ χ j = 1) ∧ ∀ i j, i ≠ j → B i j ≠ 0 → χ i ≠ χ j

private noncomputable def colProdL {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) (e : ℤ) (L : Finset (Fin n)) : Mat n :=
  1 - ∑ j, if χ j = e ∧ j ∈ L then (2 / B j j) • vecMulVec (root j) (B *ᵥ root j) else 0

private noncomputable def colProd {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) (e : ℤ) : Mat n := colProdL B χ e Finset.univ

end FLK

namespace FLKAux

open Matrix

variable {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}

private theorem mem_fix {g : FLK.Mat n} {x : FLK.Vec n} :
    x ∈ FLK.Fix g ↔ g *ᵥ x = x := by
  simp [FLK.Fix, Matrix.toLin'_apply, sub_eq_zero]

private theorem mem_neg {g : FLK.Mat n} {x : FLK.Vec n} :
    x ∈ FLK.Neg g ↔ g *ᵥ x = -x := by
  simp [FLK.Neg, Matrix.toLin'_apply, eq_neg_iff_add_eq_zero]

private def colourNodes (χ : Fin n → ℤ) (e : ℤ) := Finset.univ.filter fun i => χ i = e

private noncomputable def correction (B : FLK.Mat n) (i : Fin n) : FLK.Mat n :=
  (2 / B i i) • vecMulVec (FLK.root i) (B *ᵥ FLK.root i)

private theorem colour_sum :
    FLK.colProd B χ e = 1 - ∑ i ∈ colourNodes χ e, correction B i := by
  simp [FLK.colProd, FLK.colProdL, colourNodes, correction, Finset.sum_filter]

private theorem root_form (i : Fin n) (x : FLK.Vec n) :
    FLK.form B (FLK.root i) x = (B *ᵥ x) i := by
  simp [FLK.form, FLK.root, single_dotProduct]

private theorem sref_eq (i : Fin n) : FLK.sref B i = 1 - correction B i := by
  rw [FLK.sref, FLK.refl, root_form]
  simp [correction, FLK.root, Matrix.col_apply]

private theorem same_colour_orthogonal (hχ : FLK.IsBip B χ) {i j : Fin n}
    (hne : i ≠ j) (h : χ i = χ j) : B i j = 0 := by
  by_contra hn
  exact hχ.2 i j hne hn h

private theorem correction_mul {i j : Fin n} (h : B j i = 0) :
    correction B i * correction B j = 0 := by
  simp [correction, Matrix.vecMulVec_mul_vecMulVec, FLK.root, dotProduct_single, Matrix.col_apply, h]

private theorem colour_word (hχ : FLK.IsBip B χ) :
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

private theorem correction_act (hB : FLK.IsFinIrr B) (i : Fin n) (x : FLK.Vec n) :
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

private theorem colour_act (hB : FLK.IsFinIrr B) (x : FLK.Vec n) :
    FLK.colProd B χ e *ᵥ x =
      x - ∑ i ∈ colourNodes χ e, ((2 / B i i) * (B *ᵥ x) i) • FLK.root i := by
  simp only [colour_sum, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
    correction_act hB]

private theorem colour_act_at (hB : FLK.IsFinIrr B) (x : FLK.Vec n) (j : Fin n) :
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

private theorem colour_root (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem fix_iff_pairings (hB : FLK.IsFinIrr B) (x : FLK.Vec n) :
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

private theorem finrank_VL (S : Finset (Fin n)) : Module.finrank ℝ (FLK.VL S) = S.card := by
  have h : LinearIndependent ℝ (FLK.root (n := n)) := by
    have hh : (FLK.root (n := n)) = (Pi.basisFun ℝ (Fin n) : Fin n → FLK.Vec n) :=
      funext fun i => (Pi.basisFun_apply ℝ (Fin n) i).symm
    rw [hh]
    exact (Pi.basisFun ℝ (Fin n)).linearIndependent
  rw [FLK.VL, Set.image_eq_range]
  exact (Module.finrank_eq_card_basis (Module.Basis.span
    (h.comp (fun i : S => i.val) Subtype.val_injective))).trans (Fintype.card_coe S)

private theorem colour_neg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem colour_complementary (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem colour_square (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    FLK.colProd B χ e * FLK.colProd B χ e = 1 := by
  let c := FLK.colProd B χ e
  apply Matrix.mulVec_injective
  funext x
  have hx : x ∈ FLK.Fix c ⊔ FLK.Neg c := (colour_complementary hB hχ).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  change (c * c) *ᵥ (a + b) = _
  simp [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, mem_fix.mp ha, mem_neg.mp hb]

private theorem fix_neg (g : FLK.Mat n) : FLK.Fix (-g) = FLK.Neg g := by
  ext x
  rw [mem_fix, mem_neg, Matrix.neg_mulVec, neg_eq_iff_eq_neg]

private theorem rank_fix (g : FLK.Mat n) :
    FLK.lT g + Module.finrank ℝ (FLK.Fix g) = n := by
  have hh := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (1-g))
  have hker : LinearMap.ker (Matrix.toLin' (1-g)) = FLK.Fix g := by
    ext x
    simp [mem_fix, Matrix.toLin'_apply, sub_eq_zero, eq_comm]
  rw [hker] at hh
  change FLK.lT g + Module.finrank ℝ (FLK.Fix g) = Module.finrank ℝ (FLK.Vec n) at hh
  simpa using hh

private theorem group_product {a b : FLK.Mat n} (ha : FLK.InW B a) (hb : FLK.InW B b) :
    FLK.InW B (a*b) := by
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨l++m, by simp⟩

private theorem col_in_group (hχ : FLK.IsBip B χ) : FLK.InW B (FLK.colProd B χ e) := by
  obtain ⟨l, _, hl⟩ := colour_word hχ (e := e)
  exact ⟨l, hl⟩

private theorem supported_mem_VL (S : Finset (Fin n)) (x : FLK.Vec n)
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

private theorem action_root {g : FLK.Mat n} {x : FLK.Vec n} (hg : FLK.InW B g) (hx : FLK.IsRoot B x) :
    FLK.IsRoot B (g *ᵥ x) := by
  obtain ⟨w, i, hw, rfl⟩ := hx
  exact ⟨g*w, i, group_product hg hw, Matrix.mulVec_mulVec _ _ _⟩

private theorem simple_flip (hB : FLK.IsFinIrr B) (i : Fin n) :
    FLK.sref B i *ᵥ FLK.root i = -FLK.root i := by
  rw [sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  have h : (B *ᵥ FLK.root i) i = B i i := congrFun (Matrix.mulVec_single_one B i) i
  rw [h, div_mul_cancel₀ _ hB.1.1.diag_pos.ne', two_smul]
  abel

private theorem neg_root (hB : FLK.IsFinIrr B) {x : FLK.Vec n} (hx : FLK.IsRoot B x) :
    FLK.IsRoot B (-x) := by
  obtain ⟨g, i, hg, rfl⟩ := hx
  refine ⟨g*(FLK.sref B i), i, group_product hg ⟨[i], by simp⟩, ?_⟩
  rw [← Matrix.mulVec_mulVec, simple_flip hB, Matrix.mulVec_neg]

private theorem fix_one_dim {a b g : FLK.Mat n} (hg : IsUnit g) (h : g*a = b*g) :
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

private theorem reflection_powers {a b : FLK.Mat n} (ha : a*a = 1) (hb : b*b = 1) (k : ℕ) :
    b*(a*b)^k = (b*a)^k*b ∧ (a*b)^k*(b*a)^k = 1 ∧ (b*a)^k*(a*b)^k = 1 := by
  have hab : (a*b)*(b*a) = 1 := by rw [mul_assoc, ← mul_assoc b, hb, one_mul, ha]
  have hba : (b*a)*(a*b) = 1 := by rw [mul_assoc, ← mul_assoc a, ha, one_mul, hb]
  have hc : Commute (a*b) (b*a) := hab.trans hba.symm
  refine ⟨?_, by rw [← hc.mul_pow, hab, one_pow], by rw [← hc.symm.mul_pow, hba, one_pow]⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← mul_assoc b, ← mul_assoc, ← pow_succ]

private theorem simple_isRoot (i : Fin n) : FLK.IsRoot B (FLK.root i) :=
  ⟨1, i, ⟨[], rfl⟩, by simp⟩

private theorem simple_inW (i : Fin n) : FLK.InW B (FLK.sref B i) := ⟨[i], by simp⟩

private theorem root_colour_span (hB : FLK.IsFinIrr B) (_hχ : FLK.IsBip B χ)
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

private noncomputable def positiveRep (r : FLK.Vec n) : FLK.Vec n := by
  classical
  exact if ∀ i, 0 ≤ r i then r else -r

private theorem positiveRep_spec (hB : FLK.IsFinIrr B)
    (hsign : ∀ r : FLK.Vec n, FLK.IsRoot B r → r ≠ 0 ∧ ((∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0)))
    {r : FLK.Vec n} (hr : FLK.IsRoot B r) :
    FLK.IsPosRoot B (positiveRep r) ∧ (positiveRep r = r ∨ positiveRep r = -r) := by
  classical
  unfold positiveRep
  split_ifs with h
  · exact ⟨⟨hr,h⟩, Or.inl rfl⟩
  · have hn := ((hsign _ hr).2).resolve_left h
    exact ⟨⟨neg_root hB hr, fun i => neg_nonneg.mpr (hn i)⟩, Or.inr rfl⟩

private theorem conjugate_colour_count (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem group_pow {g : FLK.Mat n} (hg : FLK.InW B g) (k : ℕ) :
    FLK.InW B (g^k) := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih => rw [pow_succ]; exact group_product ih hg

private theorem simple_square (hB : FLK.IsFinIrr B) (i : Fin n) : FLK.sref B i * FLK.sref B i = 1 := by
  let s := FLK.sref B i
  apply Matrix.mulVec_injective
  funext x
  have h : s *ᵥ x = x - ((2 / B i i)*(B *ᵥ x) i) • FLK.root i := by
    rw [show s = 1-correction B i from sref_eq _, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  change (s*s) *ᵥ x = _
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_sub, Matrix.mulVec_smul, h, show s *ᵥ _ = _ from simple_flip hB i,
    smul_neg, Matrix.one_mulVec]
  abel

private theorem root_ne_zero (hB : FLK.IsFinIrr B) {x : FLK.Vec n} (hx : FLK.IsRoot B x) : x ≠ 0 := by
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

private theorem word_preserves_length (hB : FLK.IsFinIrr B) (l : List (Fin n)) (x : FLK.Vec n) :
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

private inductive Walk (B : FLK.Mat n) : ℕ → FLK.Mat n → Prop
  | nil : Walk B 0 1
  | snoc {k g} (w : Walk B k g) (i : Fin n) : Walk B (k+1) (g * FLK.sref B i)

private theorem walk_mul {k l : ℕ} {g h : FLK.Mat n} (p : Walk B k g) (q : Walk B l h) :
    Walk B (k+l) (g*h) := by
  induction q with
  | nil => simpa using p
  | snoc q i ih => simpa [mul_assoc, Nat.add_assoc] using ih.snoc i

private theorem walk_group {k : ℕ} {g : FLK.Mat n} (p : Walk B k g) : FLK.InW B g := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | snoc w i ih => exact group_product ih (simple_inW i)

private theorem group_walk {g : FLK.Mat n} (hg : FLK.InW B g) : ∃ k, Walk B k g := by
  obtain ⟨l,rfl⟩ := hg
  induction l with
  | nil => exact ⟨0, Walk.nil⟩
  | cons i l ih =>
    obtain ⟨k,h⟩ := ih
    have hi : Walk B 1 (FLK.sref B i) := by simpa using (Walk.nil (B := B)).snoc i
    exact ⟨1+k, walk_mul hi h⟩

private theorem walk_unit (hB : FLK.IsFinIrr B) {k : ℕ} {g : FLK.Mat n} (p : Walk B k g) : IsUnit g := by
  induction p with
  | nil => exact isUnit_one
  | snoc w i ih =>
    have hh := simple_square hB i
    exact ih.mul (show IsUnit (FLK.sref B i) from ⟨⟨_,_,hh,hh⟩,rfl⟩)

private theorem form_symm (hB : FLK.IsFinIrr B) (x y : FLK.Vec n) : FLK.form B x y = FLK.form B y x := by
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

private theorem form_plus (hB : FLK.IsFinIrr B) (x y : FLK.Vec n) :
    FLK.form B (x+y) (x+y) = FLK.form B x x + 2*FLK.form B x y + FLK.form B y y := by
  have hh := form_symm hB y x
  simp only [FLK.form, Matrix.mulVec_add, add_dotProduct, dotProduct_add] at *
  linarith

private theorem group_isometry (hB : FLK.IsFinIrr B) {g : FLK.Mat n} (hg : FLK.InW B g) (x y : FLK.Vec n) :
    FLK.form B (g *ᵥ x) (g *ᵥ y) = FLK.form B x y := by
  obtain ⟨l,rfl⟩ := hg
  have hh := word_preserves_length hB l (x+y)
  rw [Matrix.mulVec_add, form_plus hB, form_plus hB x y, word_preserves_length hB, word_preserves_length hB] at hh
  linarith

private theorem conjugate_simple (hB : FLK.IsFinIrr B) {g : FLK.Mat n} (hg : FLK.InW B g)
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

private noncomputable def rootLength (B : FLK.Mat n) (i : Fin n) : ℝ := Real.sqrt (B i i)

private noncomputable def unitRoot (B : FLK.Mat n) (i : Fin n) : FLK.Vec n := (rootLength B i)⁻¹ • FLK.root i

private theorem rootLength_pos (hB : FLK.IsFinIrr B) (i : Fin n) : 0 < rootLength B i :=
  Real.sqrt_pos_of_pos hB.1.1.diag_pos

private theorem from_unitRoot (hB : FLK.IsFinIrr B) (i : Fin n) :
    rootLength B i • unitRoot B i = FLK.root i := by
  simp [unitRoot, smul_smul, (rootLength_pos hB i).ne']

private theorem reflect_pair (hB : FLK.IsFinIrr B) (i j : Fin n) (φ : ℝ)
    (hij : B i j = -(rootLength B i * rootLength B j) * Real.cos φ) :
    FLK.sref B i *ᵥ unitRoot B j = unitRoot B j + (2*Real.cos φ) • unitRoot B i := by
  have hden : B i i = rootLength B i * rootLength B i := (Real.mul_self_sqrt hB.1.1.diag_pos.le).symm
  rw [unitRoot, Matrix.mulVec_smul, sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  rw [show (B *ᵥ FLK.root j) i = B i j from congrFun (Matrix.mulVec_single_one B j) i, hij, hden]
  simp only [unitRoot, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp [(rootLength_pos hB i).ne', (rootLength_pos hB j).ne']

private theorem reflect_self (hB : FLK.IsFinIrr B) (i : Fin n) :
    FLK.sref B i *ᵥ unitRoot B i = -unitRoot B i := by simp [unitRoot, Matrix.mulVec_smul, simple_flip hB]

private noncomputable def stair (m r : ℕ) : ℝ := Real.sin ((r:ℝ)*(Real.pi/m)) / Real.sin (Real.pi/m)

private theorem angle_sin_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi/m) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mpr
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h)]

private theorem stair_one {m : ℕ} (hm : 2 ≤ m) : stair m 1 = 1 := by
  simp [stair, (angle_sin_pos hm).ne']

private theorem stair_last {m : ℕ} (hm : 2 ≤ m) :
    stair m m = 0 ∧ stair m (m-1) = 1 := by
  have h : (m:ℝ)*(Real.pi/m) = Real.pi := by field_simp
  have he : ((m-1:ℕ):ℝ)*(Real.pi/m) = Real.pi - Real.pi/m := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, h]
  simp [stair, h, he, Real.sin_pi_sub, (angle_sin_pos hm).ne']

private theorem stair_pos {m r : ℕ} (hm : 2 ≤ m) (h₁ : 0 < r) (h₂ : r < m) : 0 < stair m r := by
  apply div_pos _ (angle_sin_pos hm)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have hφ : (0:ℝ) < Real.pi/m := by positivity
  have h := mul_lt_mul_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h₂) hφ
  rwa [show (m:ℝ)*(Real.pi/m) = Real.pi by field_simp] at h

private theorem stair_rec {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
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

private def GoodRoot (x : FLK.Vec n) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j : Fin n, ∀ a : ℝ, 0 < a → x = a • FLK.root j → a = 1

private theorem good_simple (i : Fin n) : GoodRoot (FLK.root i) := by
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

private theorem good_pair {x y : FLK.Vec n} (hx : GoodRoot x) (hy : GoodRoot y) (hne : x ≠ y)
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

private def GoodOrShort (B : FLK.Mat n) (N : ℕ) (w : FLK.Mat n) (i : Fin n) : Prop :=
  GoodRoot (w *ᵥ FLK.root i) ∨ ∃ k < N, Walk B k (w * FLK.sref B i)

private theorem simple_walk (i : Fin n) : Walk B 1 (FLK.sref B i) := by
  simpa using (Walk.nil (B := B)).snoc i

private theorem alternating_descent (hB : FLK.IsFinIrr B) {N m : ℕ} (hm : 2 ≤ m) (i : Fin n)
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

private theorem good_or_shorten (hB : FLK.IsFinIrr B) (N : ℕ) :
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

private theorem good_signed_word (hB : FLK.IsFinIrr B) (N : ℕ) :
    ∀ w, Walk B N w → ∀ i, GoodRoot (w *ᵥ FLK.root i) ∨ GoodRoot (-(w *ᵥ FLK.root i)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro w hw i
    rcases good_or_shorten hB N w hw i with hg | ⟨k,hk,hw'⟩
    · exact Or.inl hg
    · have h := ih k hk _ hw' i
      rw [← Matrix.mulVec_mulVec, simple_flip hB i, Matrix.mulVec_neg, neg_neg] at h
      exact h.symm

private theorem good_signed_root (hB : FLK.IsFinIrr B) {r : FLK.Vec n} (hr : FLK.IsRoot B r) :
    GoodRoot r ∨ GoodRoot (-r) := by
  obtain ⟨g,i,hg,rfl⟩ := hr
  obtain ⟨k,hk⟩ := group_walk hg
  exact good_signed_word hB k g hk i

private theorem root_sign_coherence (hB : FLK.IsFinIrr B) (r : FLK.Vec n) (hr : FLK.IsRoot B r) :
    (∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0) := by
  rcases good_signed_root hB hr with h | h
  · exact Or.inl h.1
  · exact Or.inr fun i => neg_nonneg.mp (h.1 i)

private theorem simple_ray_reduced (hB : FLK.IsFinIrr B) (i : Fin n) (a : ℝ) (ha : 0 < a)
    (hr : FLK.IsRoot B (a • FLK.root i)) : a = 1 := by
  rcases good_signed_root hB hr with h | h
  · exact h.2 i a ha rfl
  · have hh := h.1 i
    simp [FLK.root] at hh
    linarith

private theorem offdiag_nonpos (hB : FLK.IsFinIrr B) {i j : Fin n} (hi : i ≠ j) : B i j ≤ 0 := by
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

private noncomputable def adjacency (B : FLK.Mat n) (χ : Fin n → ℤ) := FLK.colProd B χ 0 + FLK.colProd B χ 1

private theorem adjacency_colours (he : e = 0 ∨ e = 1) :
    adjacency B χ = FLK.colProd B χ e + FLK.colProd B χ (1-e) := by
  rcases he with rfl | rfl <;> simp [adjacency, add_comm]

private theorem adjacency_act (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (x : FLK.Vec n) (i : Fin n) :
    (adjacency B χ *ᵥ x) i = 2*x i - (2/B i i)*(B *ᵥ x) i := by
  rw [adjacency, Matrix.add_mulVec, Pi.add_apply, colour_act_at hB, colour_act_at hB]
  rcases hχ.1 i with h | h <;> simp [h] <;> ring

private theorem adjacency_entries (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i j : Fin n) :
    adjacency B χ i j = if i=j then 0 else -(2/B i i)*B i j := by
  have h := adjacency_act hB hχ (FLK.root j) i
  by_cases he : i=j
  · subst j
    simpa [FLK.root, Matrix.col_apply, (hB.1.1.diag_pos (i := i)).ne'] using h
  · simpa [FLK.root, Matrix.col_apply, Pi.single_eq_of_ne he, he] using h

private theorem adjacency_nonneg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i j : Fin n) :
    0 ≤ adjacency B χ i j := by
  rw [adjacency_entries hB hχ]
  split
  · rfl
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg (by norm_num) hB.1.1.diag_pos.le))
      (offdiag_nonpos hB (by assumption))

private theorem positive_weight (hB : FLK.IsFinIrr B) :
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

private theorem concave_sequence_impossible (y t : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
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

private noncomputable def chain (H : FLK.Mat n) : ℕ → FLK.Mat n
  | 0 => 1
  | 1 => H
  | k+2 => H*chain H (k+1) - chain H k

private theorem chain_commute (H : FLK.Mat n) : ∀ k, Commute (chain H k) H
  | 0 => Commute.one_left _
  | 1 => Commute.refl _
  | k+2 => ((Commute.refl H).mul_left (chain_commute H (k+1))).sub_left (chain_commute H k)

private def tone (a : ℤ) (k : ℕ) := if k%2=0 then a else 1-a

private theorem tone_succ (a : ℤ) (k : ℕ) : tone a (k+1) = 1-tone a k := by
  unfold tone; split <;> split <;> omega

private theorem tone_other (a : ℤ) (k : ℕ) : tone (1-a) k = 1-tone a k := by
  unfold tone; split <;> omega

private theorem tone_binary {a : ℤ} (h : a=0 ∨ a=1) (k : ℕ) : tone a k=0 ∨ tone a k=1 := by
  unfold tone; split <;> omega

private def Supported (χ : Fin n → ℤ) (a : ℤ) (v : FLK.Vec n) : Prop := ∀ j, χ j ≠ a → v j=0

private theorem chain_support (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i : Fin n) :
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

private noncomputable def alt (B : FLK.Mat n) (χ : Fin n → ℤ) (a : ℤ) : ℕ → FLK.Mat n
  | 0 => 1
  | k+1 => FLK.colProd B χ (tone a k) * alt B χ a k

private theorem alt_inW (hχ : FLK.IsBip B χ) (a : ℤ) : ∀ k, FLK.InW B (alt B χ a k)
  | 0 => ⟨[],rfl⟩
  | k+1 => group_product (col_in_group hχ) (alt_inW hχ a k)

private theorem supported_actions (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {a : ℤ} (ha : a=0 ∨ a=1)
    {x : FLK.Vec n} (hx : Supported χ a x) :
    FLK.colProd B χ a *ᵥ x = -x ∧ FLK.colProd B χ (1-a) *ᵥ x = adjacency B χ *ᵥ x + x := by
  have h : x ∈ FLK.Neg (FLK.colProd B χ a) := by
    rw [colour_neg hB hχ]
    apply supported_mem_VL
    simpa [colourNodes,Supported] using hx
  refine ⟨mem_neg.mp h, ?_⟩
  rw [adjacency_colours ha, Matrix.add_mulVec, mem_neg.mp h]
  abel

private theorem alternating_columns (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i : Fin n) :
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

private theorem chain_next_nonneg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (k : ℕ)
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

private theorem zero_column_propagates (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem some_chain_zero (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem alt_peel (a : ℤ) : ∀ k, alt B χ a (k+1) = alt B χ (1-a) k * FLK.colProd B χ a
  | 0 => by simp [alt,tone]
  | k+1 => by
    change FLK.colProd B χ (tone a (k+1)) * alt B χ a (k+1) =
      (FLK.colProd B χ (tone (1-a) k) * alt B χ (1-a) k) * FLK.colProd B χ a
    rw [alt_peel a k,tone_succ,tone_other,mul_assoc]

private theorem alt_even (a : ℤ) : ∀ s, alt B χ a (2*s) = (FLK.colProd B χ (1-a)*FLK.colProd B χ a)^s
  | 0 => by simp [alt]
  | s+1 => by
    rw [show 2*(s+1) = 2*s+1+1 by omega, alt, alt, alt_even a s,
      show tone a (2*s+1)=1-a by simp [tone], show tone a (2*s)=a by simp [tone], pow_succ']
    simp only [mul_assoc]

private theorem alternating_endpoint (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {k : ℕ}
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

private theorem nonnegative_group_element (hB : FLK.IsFinIrr B) {M : FLK.Mat n}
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

private theorem perpendicular_colour_count (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem finite_group (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem gram_pair {n : ℕ} (β : Fin n → V) (i : Fin n) (x : FLK.Vec n) :
    ((Matrix.gram ℝ β) *ᵥ x) i = ⟪β i, Fintype.linearCombination ℝ β x⟫ := by
  simp [Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, inner_sum,
    real_inner_smul_right, mul_comm]

private theorem word_coordinates {n : ℕ} (β : Fin n → V)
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

private theorem lift_word {n : ℕ} {C : Finset ι} (e : Fin n ≃ ↥C)
    (l : List ι) (hl : ∀ i ∈ l, i ∈ C) :
    ∃ k : List (Fin n), k.map (fun j => (e j).val) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨k, hk⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    exact ⟨e.symm ⟨i, hl i List.mem_cons_self⟩ :: k, by simp [hk]⟩

private theorem connected_gram {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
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

private theorem reindex_sum {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C) (c : ι → ℝ) :
    Fintype.linearCombination ℝ (fun j => α (e j)) (fun j => c (e j)) =
      ∑ i ∈ C, c i • α i := by
  rw [Fintype.linearCombination_apply]
  exact (e.sum_comp (fun i : C => c i • α i)).trans (C.sum_coe_sort (fun i => c i • α i))

private theorem positive_coordinates {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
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

private theorem negation_coordinates {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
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

private theorem component_root_count [DecidableEq ι] {C X : Finset ι}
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

private theorem reindexed_colouring [DecidableEq ι] {n : ℕ} {C X Y : Finset ι}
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

private theorem finite_positive_roots [DecidableEq ι] {C X Y : Finset ι}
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

private theorem coordinates_of_word {n : ℕ} {D : Finset ι}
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

private theorem word_mono {T : Set ι} (sub : S ⊆ T) {g : Module.End ℝ V}
    (hw : InW α S g) : InW α T g := by
  obtain ⟨l,hl,eq⟩ := hw
  exact ⟨l,fun i hi => sub (hl i hi),eq⟩

open InvolutionCount in
private theorem signed_root [DecidableEq ι] (F : DiagramData α) {g : Module.End ℝ V}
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

private theorem word_one : InW α S 1 := ⟨[], by simp, by simp⟩

private theorem word_mul {g h : Module.End ℝ V} (hg : InW α S g) (hh : InW α S h) :
    InW α S (g * h) := by
  obtain ⟨l, hl, rfl⟩ := hg
  obtain ⟨k, hk, rfl⟩ := hh
  refine ⟨l ++ k, ?_, by simp⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hl i) (hk i)

private theorem reflection_square (a : V) (ha : ‖a‖ = 1) : sref a * sref a = 1 := by
  have h : ⟪a, a⟫ = 1 := by simp [ha]
  ext x
  change x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a -
    (2 * ⟪a, x - (2 * ⟪a, x⟫ / ⟪a, a⟫) • a⟫ / ⟪a, a⟫) • a = x
  simp only [inner_sub_right, real_inner_smul_right, h, div_one, mul_one]
  module

private theorem word_inverse (hα : ∀ i, ‖α i‖ = 1) {g : Module.End ℝ V}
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

private theorem word_displacement {S : Set ι} {g : Module.End ℝ V} (hg : InW α S g) (z : V) :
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

private theorem normal_components_disjoint {L C E : Finset ι}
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

private theorem component_colour_card [DecidableEq ι] {L : Finset ι}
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

private theorem span_rank (F : DiagramData α) (S : Finset ι) : Module.finrank ℝ (parSpan α S) = S.card := by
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
private theorem comp_subset {L C : Finset ι} (h : IsComp α (L : Set ι) (C : Set ι)) :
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

private noncomputable def sumComponents {κ : Type} [Fintype κ] (P : κ → Submodule ℝ V) :
    (∀ i, P i) →ₗ[ℝ] V where
  toFun x := ∑ i, (x i : V)
  map_add' x z := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

private theorem component_sum_bijective [Fintype ι] (F : DiagramData α) {L : Finset ι}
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
private theorem negFixed_iff (D : Finset ι) (v : Module.End ℝ V) (x : V) :
    x ∈ fixedWithin α D (-v) ↔ x ∈ parSpan α D ∧ v x = -x := by
  change (x ∈ parSpan α D ∧ -(v x) - x = 0) ↔ _
  rw [sub_eq_zero,neg_eq_iff_eq_neg]

omit [DecidableEq ι] in
private theorem negative_vector_mem_span {D : Finset ι} {v : Module.End ℝ V}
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
private theorem comp_connected {L C : Finset ι} (h : IsComp α (L : Set ι) (C : Set ι)) :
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
private theorem count_zero_of_no_neg (hα : ∀ i, ‖α i‖ = 1) {D : Finset ι} {X : Set ι}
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

private theorem simple_positive (D : Finset ι) (i : ι) (hi : i ∈ D) :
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
private theorem preserves_parSpan {D : Finset ι} {v : Module.End ℝ V}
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

private theorem conj_square_one (F : DiagramData α) {y t : Module.End ℝ V}
    (c : ConjIn α (F.D : Set ι) y t) (sq : y*y=1) : t*t=1 := by
  obtain ⟨g,hg,conj⟩ := c
  obtain ⟨k,_,_,gk⟩ := word_inverse F.unit hg
  have ttg : (t*t)*g=g := by rw [mul_assoc,conj,←mul_assoc t,conj,mul_assoc,sq,mul_one]
  calc
    t*t = (t*t)*(g*k) := by rw [gk,mul_one]
    _ = 1 := by rw [←mul_assoc,ttg,gk]

omit [DecidableEq ι] in
private theorem word_norm (hα : ∀ i, ‖α i‖ = 1) {g : Module.End ℝ V}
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
private theorem posRoot_norm (hα : ∀ i, ‖α i‖ = 1) {D : Finset ι} {a : V}
    (ha : IsPosRootIn α D a) : ‖a‖ = 1 := by
  obtain ⟨⟨g, hg, i, _, rfl⟩, _⟩ := ha
  exact (word_norm hα hg _).trans (hα i)

private theorem pairing_vector (F : DiagramData α) (d : ι → ℝ) :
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

private theorem separator (F : DiagramData α) (i : ι) :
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

private theorem map_reach {η κ : Type} {β : η → V} {γ : κ → V} {S : Set η} {T : Set κ}
    (f : η → κ) (mem : ∀ i ∈ S, f i ∈ T)
    (edge : ∀ i ∈ S, ∀ j ∈ S, (diagram β).Adj i j → (diagram γ).Adj (f i) (f j))
    {i j : η} (p : Relation.ReflTransGen (AdjIn β S) i j) :
    Relation.ReflTransGen (AdjIn γ T) (f i) (f j) := by
  induction p with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨mem _ e.1,mem _ e.2.1,edge _ e.1 _ e.2.1 e.2.2⟩

private theorem image_connected (F : DiagramData α) :
    Connected (id : V → V) (α '' (F.D : Set ι)) := by
  refine ⟨F.connected.1.image α,?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact map_reach (β := α) (γ := id) (S := (F.D : Set ι)) (T := α '' (F.D : Set ι))
    α (fun a ha => ⟨a,ha,rfl⟩)
    (fun a _ b _ e => ⟨fun h => e.1 (F.independent.injective h),e.2⟩) (F.connected.2 _ hi _ hj)

omit [DecidableEq ι] in
private theorem comp_of_connected_iff {η : Type} {β : η → V} {S T : Set η}
    (conn : Connected β S) : IsComp β S T ↔ T = S := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact Set.ext fun j => ⟨And.left,fun hj => ⟨hj,conn.2 _ hi _ hj⟩⟩
  · rintro rfl
    obtain ⟨i,hi⟩ := conn.1
    exact ⟨i,hi,Set.ext fun j => ⟨fun hj => ⟨hj,conn.2 _ hi _ hj⟩,And.left⟩⟩

omit [DecidableEq ι] in
private theorem inW_image {D : Finset ι} {y : Module.End ℝ V} (hy : InW α (D : Set ι) y) :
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

private theorem path_image {D : Finset η} (p : IsPathDiagram β D)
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

private theorem image_reach_iff (f : η → κ) (g : κ → η) (left : Function.LeftInverse g f)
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

private theorem image_comp_iff (f : η → κ) (g : κ → η) (left : Function.LeftInverse g f)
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

private theorem image_branch_mem (f : η → κ) (inj : Function.Injective f)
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

private theorem image_oddBranch_iff (f : η → κ) (g : κ → η) (left : Function.LeftInverse g f)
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
private theorem conj_trans {u v w : Module.End ℝ V}
    (huv : ConjIn α S u v) (hvw : ConjIn α S v w) : ConjIn α S u w := by
  obtain ⟨g, hg, he⟩ := huv
  obtain ⟨k, hk, hf⟩ := hvw
  exact ⟨k * g, word_mul hk hg, by rw [← mul_assoc, hf, mul_assoc, he, mul_assoc]⟩

omit [DecidableEq ι] in
private theorem conj_symm (hα : ∀ i, ‖α i‖ = 1) {u v : Module.End ℝ V}
    (hc : ConjIn α S u v) : ConjIn α S v u := by
  obtain ⟨g, hg, he⟩ := hc
  obtain ⟨k, hk, hkg, hgk⟩ := word_inverse hα hg
  refine ⟨k, hk, ?_⟩
  calc
    u * k = (k * (g * u)) * k := by rw [← mul_assoc, hkg, one_mul]
    _ = k * v := by rw [← he, mul_assoc k, mul_assoc v, hgk, mul_one]

omit [DecidableEq ι] in
private theorem nMax_conj (hα : ∀ i, ‖α i‖ = 1) {D : Finset ι} {u t : Module.End ℝ V}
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
private theorem parabolic_fixes_perpendicular {g : Module.End ℝ V} (hg : InW α S g)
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

private def colourSign (J K : Finset ι) (i : ι) : ℤ :=
  (if i ∈ J then 1 else 0) - (if i ∈ K then 1 else 0)

private def excess (J K C : Finset ι) : ℤ := ((J ∩ C).card : ℤ) - ((K ∩ C).card : ℤ)

private theorem excess_sum (J K C : Finset ι) :
    excess J K C = ∑ i ∈ C, colourSign J K i := by
  classical
  simp [excess,colourSign,Finset.sum_sub_distrib,Finset.inter_comm]

private theorem sign_on_edge (F : DiagramData α) {i j : ι} (hi : i ∈ F.D) (hj : j ∈ F.D)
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
private theorem even_chain_sum (s : ι → ℤ) (l : List ι)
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
private theorem degree_le_two_of_path {D : Finset ι} (path : IsPathDiagram α D) :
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
private theorem triod_excess (F : DiagramData α) (shape : IsTriodDiagram α F.D)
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

private def OrderedPath {η : Type} (β : η → V) (l : List η) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length, i.val < j.val →
    ((diagram β).Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val)

private theorem ordered_prepend {η : Type} {β : η → V} {p a : η} {l : List η}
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
private noncomputable def neighborsIn {η : Type} (β : η → V) (D : Finset η) (i : η) :=
  D.filter fun j => (diagram β).Adj i j

open Classical in
private theorem path_from_endpoint {η : Type} {β : η → V}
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

private theorem path_of_endpoint {η : Type} {β : η → V}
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
private theorem off_nonpos (h : IsFin B) {i j : δ} (hne : i ≠ j) : B i j ≤ 0 := by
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
private theorem weight_symm (h : IsFin B) (i j : δ) :
    weight B i j = weight B j i := by
  have hs : B j i = B i j := by simpa using h.1.isHermitian.apply i j
  unfold weight
  rw [hs, mul_comm (B i i) (B j j)]

omit [Fintype δ] [DecidableEq δ] in
private theorem weight_bounds (h : IsFin B) {i j : δ} (e : (diagram B).Adj i j) :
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

private theorem positive_solution (h : IsFin B) :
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

private theorem potential (h : IsFin B) :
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

private structure Budget (B : Matrix δ δ ℝ) where
  fin : IsFin B
  f : δ → ℝ
  nonneg : ∀ i, 0 ≤ f i
  row : ∀ (i : δ) (s : Finset δ), (∀ j ∈ s, (diagram B).Adj i j) →
    ∑ j ∈ s, weight B i j * f j < 2 * f i

variable (A : Budget B)

omit [Fintype δ] [DecidableEq δ] in
private theorem cost_ge {i j} (e : (diagram B).Adj i j) :
    A.f j ≤ weight B i j * A.f j := by
  simpa using mul_le_mul_of_nonneg_right (weight_bounds A.fin e).1 (A.nonneg j)

omit [Fintype δ] [DecidableEq δ] in
private theorem one_cost {i j} (e : (diagram B).Adj i j) :
    weight B i j * A.f j < 2 * A.f i := by
  classical
  simpa using A.row i {j} (by simpa using e)

omit [Fintype δ] in
private theorem pair_cost {i j k} (ej : (diagram B).Adj i j)
    (ek : (diagram B).Adj i k) (hne : j ≠ k) :
    weight B i j * A.f j + weight B i k * A.f k < 2 * A.f i := by
  classical
  rw [← Finset.sum_pair (f := fun v => weight B i v * A.f v) hne]
  apply A.row
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

private theorem half_lt_cost {i j} (e : (diagram B).Adj i j) :
    A.f i / 2 < weight B i j * A.f j := by
  linarith [cost_ge A e.symm, one_cost A e.symm, cost_ge A e]

omit [Fintype δ] [DecidableEq δ] in
private theorem light_of_fall {i j} (e : (diagram B).Adj i j)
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

private noncomputable def neighbors (B : Matrix δ δ ℝ) (i : δ) : Finset δ :=
  open Classical in Finset.univ.filter fun j => (diagram B).Adj i j

omit [DecidableEq δ] in
@[simp] private theorem mem_neighbors {i j} :
    j ∈ neighbors B i ↔ (diagram B).Adj i j := by classical simp [neighbors]

private theorem many_cost {i : δ} {s : Finset δ} (hs : s.Nonempty)
    (hadj : ∀ j ∈ s, (diagram B).Adj i j) :
    (s.card : ℝ) * (A.f i / 2) < ∑ j ∈ s, weight B i j * A.f j := by
  simpa using Finset.sum_lt_sum_of_nonempty hs (fun j hj => half_lt_cost A (hadj j hj))

include A in
private theorem degree_le (i : δ) : deg B i ≤ 3 := by
  by_contra! h
  let s := neighbors B i
  have hcard : 4 ≤ s.card := by change 4 ≤ deg B i; omega
  have hcast : (4 : ℝ) ≤ s.card := by exact_mod_cast hcard
  have hadj : ∀ j ∈ s, (diagram B).Adj i j := fun _ hj => mem_neighbors.mp hj
  have hlow := many_cost A (Finset.card_pos.mp (by omega : 0 < s.card)) hadj
  have hupp := A.row i s hadj
  nlinarith [mul_le_mul_of_nonneg_right hcast (A.nonneg i)]

private theorem branch_fall {i j} (hb : 3 ≤ deg B i) (e : (diagram B).Adj i j) :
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
private theorem acyclic : (diagram B).IsAcyclic := by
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

private inductive Descent (A : Budget B) (b : δ) : δ → Prop where
  | root : Descent A b b
  | step {u v} : Descent A b u → (diagram B).Adj u v → A.f v < A.f u →
      weight B u v = 1 → Descent A b v

private theorem descent_neighbor {b u v : δ} (hb : 3 ≤ deg B b) (hu : Descent A b u)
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

private theorem descend_walk {b u v : δ} (hb : 3 ≤ deg B b)
    (p : (diagram B).Walk u v) (hu : Descent A b u) : Descent A b v := by
  induction p with
  | nil => exact hu
  | cons e _ ih => exact ih (descent_neighbor A hb hu e).1

private theorem all_descend {b : δ} (hb : 3 ≤ deg B b) (hc : (diagram B).Connected)
    (v : δ) : Descent A b v := by
  obtain ⟨p⟩ := hc.preconnected b v
  exact descend_walk A hb p .root

include A in
private theorem branch_unique {b v : δ} (hb : 3 ≤ deg B b) (hv : 3 ≤ deg B v)
    (hc : (diagram B).Connected) : b = v := by
  have h := all_descend A hb hc v
  cases h with
  | root => rfl
  | step _ e hlt _ =>
    exact False.elim ((not_lt_of_ge (cost_ge A e.symm)) ((branch_fall A hv e.symm).trans hlt))

private theorem budget_of_fin (h : IsFin B) : Nonempty (Budget B) := by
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
private theorem induced_connected {D : Finset ι} (hc : Connected α (D : Set ι)) :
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
private theorem induced_degree (D : Finset ι) (i : D) :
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
private theorem finite_diagram_tree (F : DiagramData α) :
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
private theorem distinct_arms {η : Type} {β : η → V} (D : Finset η) {b i j : η}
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
private theorem connected_insert_adj {η : Type} {β : η → V} {b i : η} {C : Finset η}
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
private theorem tree_path_or_triod {η : Type} {β : η → V} (D : Finset η)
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

private theorem positive_root_halfspace (F : DiagramData α) :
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

private def perpendicularRoots (F : DiagramData α) : Set V :=
  {a | IsPosRootIn α F.D a ∧ ∀ k ∈ F.D, k ∉ F.J → ⟪a,α k⟫ = 0}

private theorem count_when_negates_span (F : DiagramData α) {y : Module.End ℝ V}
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

private theorem elliptic_law_when_negates_span (F : DiagramData α) {y : Module.End ℝ V}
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

private theorem elliptic_involution_negates (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) (he : IsEllipticIn α F.D y)
    (sq : ∀ x ∈ parSpan α F.D, y (y x) = x) :
    ∀ x ∈ parSpan α F.D, y x = -x := by
  intro x hx
  have remove := he (y x + x) ((parSpan α F.D).add_mem (preserves_parSpan hy hx) hx)
    (by rw [map_add,sq x hx,add_comm])
  exact eq_neg_of_add_eq_zero_left remove

private theorem law_of_negates_span (F : DiagramData α) {y : Module.End ℝ V}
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

private theorem positive_rep_on_span (F : DiagramData α) {L : Finset ι} (sub : L ⊆ F.D)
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

private theorem reflection_positive_unless_simple (F : DiagramData α) {a : V}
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
private theorem component_factor {L C : Finset ι} (comp : IsComp α (L : Set ι) (C : Set ι))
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
private theorem root_mem_span {D : Finset ι} {a : V} (h : IsPosRootIn α D a) : a ∈ parSpan α D := by
  obtain ⟨c,e,_⟩ := h.2
  rw [e]
  exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)

private theorem correction_root_mem_normal_span (F : DiagramData α) {y t : Module.End ℝ V}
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

private theorem factors_preserve_correction_space (F : DiagramData α) {y t : Module.End ℝ V}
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

private theorem component_spans_orthogonal {L C E : Finset ι}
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

private theorem simpleRays_of_orthogonal_union {κ : Type} (P : κ → Submodule ℝ V)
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

private theorem components_of_separated_union {κ η : Type} (β : η → V) (R : Set η) (T : κ → Set η)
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
private def hasCorrectionBranch (R : Set V) (y : Module.End ℝ V) : Prop :=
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

private theorem group_finite (F : DiagramData α) : {g | InW α (F.D : Set ι) g}.Finite := by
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

private theorem regular_in_subspace (F : DiagramData α) (H : Submodule ℝ V) :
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

private theorem dominant_pair (F : DiagramData α) (u d : V) :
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

private theorem signed_image (F : DiagramData α) {g : Module.End ℝ V}
    (hg : InW α (F.D : Set ι) g) {a : V} (ha : IsPosRootIn α F.D a) :
    IsPosRootIn α F.D (g a) ∨ IsPosRootIn α F.D (-g a) := by
  obtain ⟨v,hv,i,hi,rfl⟩ := ha.1
  exact signed_root F (word_mul hg hv) hi

private theorem standard_positive_slice_with_point (F : DiagramData α) (H : Submodule ℝ V) :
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

private theorem standard_positive_slice (F : DiagramData α) (H : Submodule ℝ V) :
    ∃ (M : Finset ι) (g k : Module.End ℝ V), M ⊆ F.D ∧ InW α (F.D : Set ι) g ∧
      InW α (F.D : Set ι) k ∧ k*g=1 ∧ g*k=1 ∧
      g '' {a : V | IsPosRootIn α F.D a ∧ ∀ z ∈ H, ⟪a,z⟫=0} = {b | IsPosRootIn α M b} := by
  obtain ⟨M,g,k,sub,hg,hk,kg,gk,_,_,_,_,eq⟩ := standard_positive_slice_with_point F H
  exact ⟨M,g,k,sub,hg,hk,kg,gk,eq⟩

private theorem map_simple_ray {R T : Set V} {g k : Module.End ℝ V}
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

private theorem extreme_parabolic_simple {M : Finset ι} {a : V}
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

private theorem correction_branch_location (F : DiagramData α) (y : Module.End ℝ V)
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
private theorem correction_as_test (F : DiagramData α) (y : Module.End ℝ V) :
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

private theorem transport_reflection_word {S : Set V} {w s : Module.End ℝ V}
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

private theorem branch_test_image {R T : Set V} {y t s : Module.End ℝ V}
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

private theorem simple_axis_in_slice (F : DiagramData α) {i : ι} (hi : i ∈ F.D)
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

private theorem simple_axis_component {R : Set V} {C : Finset V} {a : V}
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

private theorem branch_test_internal_reflection {R : Set V} {a : V} {y t : Module.End ℝ V}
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

private theorem correction_test_reflection (F : DiagramData α) {i : ι} (hi : i ∈ F.D)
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

private theorem inW_ext_on_span {D : Finset ι}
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

private theorem orthogonal_to_support_iff {L : Finset ι} {x : V} :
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

private theorem colour_flip [DecidableEq ι] {D X : Finset ι}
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
private theorem simple_path_coordinates {E : Finset ι} (hli : LinearIndependent ℝ α)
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

private theorem path_actions {E : Finset ι} {n : ℕ} (s : Fin n → ι)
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

private theorem path_coordinate_range {E : Finset ι} {n : ℕ} (s : Fin n → ι)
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

private theorem path_positions_one_cycle {E : Finset ι} {n : ℕ} (T : V →ₗ[ℝ] (Fin (n+1) → ℝ))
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

private theorem path_rotate_representative {E : Finset ι} {n : ℕ} (hn : 0 < n)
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

private theorem path_root_positions {E : Finset ι} {n : ℕ} (s : Fin n → ι)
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

private theorem positive_root_mem {E : Finset ι} {a : V} (ha : IsPosRootIn α E a) : a ∈ spanE[α,E] := by
  obtain ⟨⟨g, hg, j, hj, rfl⟩, _⟩ := ha
  exact preserves_parSpan hg (Submodule.subset_span ⟨_,hj,rfl⟩)

private theorem path_colour_parity [DecidableEq ι] {E A B : Finset ι} {n : ℕ} (hn : 0 < n)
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

private theorem parity_colour_card [DecidableEq ι] {E A : Finset ι} {n : ℕ}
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

private theorem incidence_sum {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (k : Fin (n+1)) :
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

private theorem total_incidence {n : ℕ} (k : Fin (n+1)) :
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

private theorem even_incidence {n : ℕ} (hn : n%2 = 1) (k : Fin (n+1)) :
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

private theorem counted_path_endpoints {E X : Finset ι} {n : ℕ} (hn : 0 < n)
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

private theorem path_nMax_eq {E : Finset ι} {X : Set ι} {f : Module.End ℝ V} {N : ℕ}
    (hle : ∀ w, NCount α E X w ≤ N) (hex : ∃ w, ConjIn α (E : Set ι) f w ∧ N ≤ NCount α E X w) :
    nMax α E X f = N := by
  obtain ⟨w, hw, hN⟩ := hex
  let S := {k : ℕ | ∃ g, ConjIn α (E : Set ι) f g ∧ k = NCount α E X g}
  have hmem : NCount α E X w ∈ S := ⟨w,hw,rfl⟩
  have upper : N ∈ upperBounds S := by rintro k ⟨g,_,rfl⟩; exact hle g
  exact le_antisymm (csSup_le ⟨_,hmem⟩ upper) (hN.trans (le_csSup ⟨N,upper⟩ hmem))

private theorem simple_path_nMax [DecidableEq ι] {E X : Finset ι} {n : ℕ} (hn : 0 < n)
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

private theorem rotation_negative_dimension (F : DiagramData α) {n : ℕ}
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

private theorem word_fixed (l : List ι) (x : V)
    (h : ∀ i ∈ l, sref (α i) x = x) :
    ((l.map fun i => sref (α i)).prod) x = x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj)), h i (by simp)]

private theorem word_negates (l : List ι) (j : ι) (x : V)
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

private theorem colour_negates (S : Finset ι) (hunit : ∀ i, ‖α i‖ = 1)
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

private theorem sref_apply_unit {b : V} (hb : ‖b‖ = 1) (x : V) :
    sref b x = x - (2 * ⟪b, x⟫) • b := by
  simp [sref, hb]

private theorem sref_square {b : V} (hb : ‖b‖ = 1) : sref b * sref b = 1 := by
  ext x
  simp only [Module.End.mul_apply, Module.End.one_apply, sref_apply_unit hb,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]
  module

private theorem sref_comm {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ho : ⟪a, b⟫ = 0) :
    Commute (sref a) (sref b) := by
  have ho' : ⟪b, a⟫ = 0 := by rwa [real_inner_comm]
  change sref a * sref b = sref b * sref a
  ext x
  simp only [Module.End.mul_apply, sref_apply_unit ha, sref_apply_unit hb,
    inner_sub_right, real_inner_smul_right, ho, ho', mul_zero, sub_zero]
  abel

omit [DecidableEq ι] in
private theorem colour_square (S : Finset ι) (hunit : ∀ i, ‖α i‖ = 1)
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

private theorem odd_orbit_ne_neg (q : Module.End ℝ V) (hodd : Odd (orderOf q))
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

private theorem bipartite_power_reverse (sx sy : Module.End ℝ V)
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
private theorem word_sub_mem_span (S : Set ι) (l : List ι) (hunit : ∀ i, ‖α i‖ = 1)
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
private theorem word_fixed_orthogonal (l : List ι) (hl : l.Nodup)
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

private theorem square_one_injective (s : Module.End ℝ V) (hs : s * s = 1) :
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
private theorem part_unique {D : Finset ι} {X : Set ι} {a u v : V}
    (hli : LinearIndependent ℝ α) (hu : IsPartOn α D X a u) (hv : IsPartOn α D X a v) : u = v := by
  classical
  obtain ⟨f, hf, rfl⟩ := hu
  obtain ⟨g, hg, rfl⟩ := hv
  apply Finset.sum_congr rfl
  intro i hi
  rw [linearIndependent_iff'ₛ.mp hli D f g (hf.symm.trans hg) i (Finset.mem_filter.mp hi).1]

omit [DecidableEq ι] in
private theorem inW_mul {D : Set ι} {u v : Module.End ℝ V}
    (hu : InW α D u) (hv : InW α D v) : InW α D (u * v) := by
  obtain ⟨l, hl, rfl⟩ := hu
  obtain ⟨t, ht, rfl⟩ := hv
  exact ⟨l ++ t, fun i hi => (List.mem_append.mp hi).elim (hl i) (ht i), by simp⟩

omit [DecidableEq ι] in
private theorem inW_injective {D : Set ι} (hunit : ∀ i, ‖α i‖ = 1)
    {u : Module.End ℝ V} (hu : InW α D u) : Function.Injective u := by
  obtain ⟨l, hl, rfl⟩ := hu
  clear hl
  induction l with
  | nil => exact Function.injective_id
  | cons i l ih => exact (square_one_injective _ (sref_square (hunit i))).comp ih

omit [DecidableEq ι] in
private theorem conjugate_again {D : Set ι} {v w : Module.End ℝ V}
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

private theorem bipartite_is_coxeter {D X Y : Finset ι} (hcol : AreColourClasses α D X Y) :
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
private theorem inner_of_coxeter_angles (hunit : ∀ i, ‖α i‖ = 1)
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
private theorem diagram_leaf (hunit : ∀ i, ‖α i‖ = 1) (hli : LinearIndependent ℝ α)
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

private theorem swap_product_order {G : Type*} [Group G] (x y : G) :
    orderOf (x * y) = orderOf (y * x) :=
  (show SemiconjBy y (x * y) (y * x) by simp [SemiconjBy, mul_assoc]).orderOf_eq y

private theorem absorb_leaf {G : Type*} [Group G] (f : ι → G) (D : Finset ι) {a b : ι}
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

private theorem word_order_independent {G : Type*} [Group G]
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
private theorem positive_not_negative {D : Finset ι} (hli : LinearIndependent ℝ α)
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

private theorem fixed_by_colour_iff {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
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
private theorem inW_inner {D : Set ι} {w : Module.End ℝ V} (hw : InW α D w)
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

private theorem weight_seed_flip {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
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

private theorem simple_positive {D : Finset ι} {j : ι} (hj : j ∈ D) :
    IsPosRootIn α D (α j) := by
  refine ⟨⟨1, ⟨[], by simp, rfl⟩, j, hj, rfl⟩,
    fun k => if k = j then 1 else 0, ?_, ?_⟩
  · simp [ite_smul, hj]
  · intro k _
    by_cases hk : k = j <;> simp [hk]

private theorem simple_wall_crossing {D : Finset ι} {j : ι} (hj : j ∈ D)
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

private theorem crossing_in_word {D : Finset ι} (hli : LinearIndependent ℝ α)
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
private theorem intertwine_reflection {D : Set ι} (hunit : ∀ i, ‖α i‖ = 1)
    {g : Module.End ℝ V} (hg : InW α D g) {i j : ι} (he : g (α i) = α j) :
    g * sref (α i) = sref (α j) * g := by
  ext x
  have hin : ⟪α j, g x⟫ = ⟪α i, x⟫ := he ▸ inW_inner hg hunit (α i) x
  simp only [Module.End.mul_apply, sref_apply_unit (hunit i), sref_apply_unit (hunit j),
    map_sub, map_smul, he, hin]

private theorem positive_word {D : Finset ι} (hli : LinearIndependent ℝ α)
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

private theorem sum_weights_positive {D : Finset ι} (weight : ι → V)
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
private theorem conjIn_mem {D : Set ι} (hunit : ∀ i, ‖α i‖ = 1)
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

private theorem finite_positive_roots {D : Finset ι} {w0 : Module.End ℝ V}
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

private theorem inW_eq_one_of_fixes {D : Finset ι} {g : Module.End ℝ V}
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

private theorem alternating_root {i j : ι} {θ : ℝ} (hunit : ∀ k, ‖α k‖ = 1)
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

private theorem alternating_braid {i j : ι} {m : ℕ} (hm : 2 ≤ m)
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

private theorem alternating_mem {i j u : ι} {k : ℕ} (hu : u ∈ alternatingWord i j k) :
    u = i ∨ u = j := by
  induction k with
  | zero => simp [alternatingWord] at hu
  | succ k ih =>
    rw [alternatingWord_succ'] at hu
    rcases List.mem_cons.mp hu with hh | hh
    · split at hh <;> tauto
    · exact ih hh

private theorem alternating_suffix (i j : ι) {m k : ℕ} (hm : m ≤ k) :
    ∃ p, alternatingWord i j k = p ++ alternatingWord i j m := by
  induction k, hm using Nat.le_induction with
  | base => exact ⟨[], rfl⟩
  | succ k hk ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨_ :: p, by rw [alternatingWord_succ', hp]; rfl⟩

/-- The length-m braid prevents an alternating suffix of length at least m
from being followed by its next letter in a shortest word of its parity. -/
private theorem alternating_length_bound {D : Finset ι} {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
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

private theorem extend_positive_alternating {D : Finset ι} {i j : ι} (hi : i ∈ D)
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

private theorem inW_pow {D : Finset ι} {g : Module.End ℝ V} (hg : InW α D g) (k : ℕ) :
    InW α D (g ^ k) := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih => rw [pow_succ]; exact inW_mul ih hg

private theorem signed_root_witness {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1) {a : V}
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

private theorem colour_weight {D S : Finset ι} (hS : S ⊆ D)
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

private theorem colour_crossing {D S : Finset ι} (hS : S ⊆ D)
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

private theorem bipartite_seeds {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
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

private theorem dominant_word_height {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1)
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

private theorem backwards_word {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1)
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
private theorem weight_label_unique {D : Finset ι} (hli : LinearIndependent ℝ α)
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
private theorem weight_period {D X Y : Finset ι} (hconn : Connected α D)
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

private theorem inW_preserves_span {D : Finset ι} (hunit : ∀ i, ‖α i‖ = 1)
    {g : Module.End ℝ V} (hg : InW α D g) {x : V} (hx : x ∈ Submodule.span ℝ (α '' (D : Set ι))) :
    g x ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
  obtain ⟨l, hl, rfl⟩ := hg
  simpa only [sub_add_cancel] using Submodule.add_mem _ (word_sub_mem_span (D : Set ι) l hunit hl x) hx

private theorem seed_power_injective {D X Y : Finset ι} (hconn : Connected α D)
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

private theorem opposition_on_weights {D : Finset ι} {w0 : Module.End ℝ V} {τ : ι → ι}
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

private theorem seed_half_turn {D X Y : Finset ι} (hcol : AreColourClasses α D X Y)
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

private theorem parabolicCountFormula : LSC31U.T8Statement := by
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
private theorem support_of_dominant_fixed (F : DiagramData α) {L : Finset ι} (sub : L ⊆ F.D)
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

private theorem fixed_eq_bot_of_dim_zero (F : DiagramData α) {v : Module.End ℝ V}
    (zero : fixDim α F.D v = 0) : fixedWithin α F.D v = ⊥ := by
  let : FiniteDimensional ℝ (parSpan α F.D) := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let : FiniteDimensional ℝ (fixedWithin α F.D v) := Submodule.finiteDimensional_of_le (show fixedWithin α F.D v ≤ parSpan α F.D from inf_le_left)
  exact Submodule.finrank_eq_zero.mp (by exact_mod_cast zero)

private theorem normal_value_of_no_negative_eigenspace (F : DiagramData α)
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

private theorem central_square_commute (F : DiagramData α) {z : Module.End ℝ V}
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

private def swapDiagram (F : DiagramData α) : DiagramData α :=
  { F with J := F.K, K := F.J, colours := ⟨(Finset.union_comm ..).trans F.colours.1,
      F.colours.2.1.symm,F.colours.2.2.2,F.colours.2.2.1⟩ }

private theorem correction_zero_of_path (F : DiagramData α) (path : IsPathDiagram α F.D)
    (v : Module.End ℝ V) : correction F v=0 := by
  classical
  rw [correction_as_test]
  apply if_neg
  intro h
  obtain ⟨i,m⟩ := correction_branch_location F v h
  have ⟨hi,deg⟩ := Finset.mem_filter.mp m
  have le := degree_le_two_of_path path i hi
  omega

private theorem central_count_clauses [Fintype ι] (F : DiagramData α) {z c v : Module.End ℝ V}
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

private theorem central_parity [Fintype ι] (F : DiagramData α) {z c : Module.End ℝ V}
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

theorem central_elliptic_count [Fintype ι] (F : DiagramData α) {z v : Module.End ℝ V}
    (hz : InW α (F.D : Set ι) z) (act : ∀ x ∈ parSpan α F.D, z x = -x)
    (hv : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v) :
    2 * (nMax α F.D (F.J : Set ι) v : ℤ) = fixDim α F.D (-v) + (F.J.card : ℤ) -
      F.K.card - (if orderOf (colourWord α F.K * colourWord α F.J) % 4=0 then
        correction (swapDiagram F) (z*v) else correction F (z*v)) := by
  classical
  let G := swapDiagram F
  let c := colourWord α F.K * colourWord α F.J
  have hc : IsCoxeterElement α F.D c := ParabolicCount.bipartite_is_coxeter F.colours
  have clauses := central_count_clauses F hz act hc hv
  obtain ⟨even,balanced⟩ := central_parity F hz act hc
  change _ = _ - (if orderOf c % 4=0 then correction G (z*v) else correction F (z*v))
  by_cases h : orderOf c % 4=0
  · rw [if_pos h,clauses.2.1 h]
    have eq := central_parabolic_maximum G hz act hv ell
    change 2 * (FStar α F.D z v F.K : ℤ) = fixDim α F.D (-v) + (F.K.card : ℤ) - F.J.card - correction G (z*v) at eq
    have e := balanced h
    omega
  · have rem : orderOf c % 4=2 := by rw [Nat.not_odd_iff_even] at even; obtain ⟨q,e⟩ := even; omega
    rw [if_neg h,clauses.2.2 rem]
    exact central_parabolic_maximum F hz act hv ell

theorem elliptic_law_central_path [Fintype ι] (F : DiagramData α) {v : Module.End ℝ V}
    (hv : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v) (path : IsPathDiagram α F.D)
    (central : HasNegOneIn α F.D) :
    2 * (nMax α F.D (F.J : Set ι) v : ℤ) = fixDim α F.D (-v) + (F.J.card : ℤ) -
      F.K.card - correction F v := by
  obtain ⟨z,hz,act⟩ := central
  rw [central_elliptic_count F hz act hv ell,correction_zero_of_path F path v,
    correction_zero_of_path F path (z*v),correction_zero_of_path (swapDiagram F) path (z*v),ite_self]

namespace PathOpposition

theorem no_two_heavy_path_edges (hind : LinearIndependent ℝ α) (hunit : ∀ j, ‖α j‖ = 1)
    (p : ℕ → ι) (n : ℕ)
    (hfirst : ∀ j, 1 ≤ j → j ≤ n + 2 → p j ≠ p 0)
    (hoff : ∀ i j, i < j → j ≤ n + 2 → ⟪α (p i), α (p j)⟫ ≤ 0)
    (hmid : ∀ i, 1 ≤ i → i ≤ n → ⟪α (p i), α (p (i+1))⟫ ≤ -(1/2 : ℝ))
    (hleft : ⟪α (p 0), α (p 1)⟫ ≤ -Real.sqrt 2 / 2)
    (hright : ⟪α (p (n+1)), α (p (n+2))⟫ ≤ -Real.sqrt 2 / 2) : False := by
  classical
  let b := Real.sqrt 2
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let a := fun i => α (p i)
  let x := fun k => a 0 + b • ∑ j ∈ Finset.range k, a (j+1)
  have hu (i : ℕ) : ‖a i‖ = 1 := hunit _
  have hx0 : x 0 = a 0 := by simp [x]
  have hstep k : x (k+1) = x k + b • a (k+1) := by
    simp [x, Finset.sum_range_succ, smul_add, add_assoc]
  have ho (k j : ℕ) (hkj : k < j) (hj : j ≤ n+2) : ⟪x k, a j⟫ ≤ 0 := by
    change ⟪a 0 + b • ∑ m ∈ Finset.range k, a (m+1), a j⟫ ≤ 0
    rw [inner_add_left, real_inner_smul_left, sum_inner]
    apply add_nonpos (hoff _ _ (by omega) hj)
    apply mul_nonpos_of_nonneg_of_nonpos hb
    apply Finset.sum_nonpos
    intro m hm
    exact hoff _ _ (by have := Finset.mem_range.mp hm; omega) hj
  have hadd (v : V) (j : ℕ) : ‖v + b • a j‖ ^ 2 =
      ‖v‖ ^ 2 + 2 * (b * ⟪v, a j⟫) + 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hb, hu, mul_one, hb2]
  have hnorm (k : ℕ) (hk : k ≤ n) : ‖x (k+1)‖ ^ 2 ≤ 1 := by
    induction k with
    | zero =>
      rw [hstep, hx0, hadd, hu]
      have h : ⟪a 0, a 1⟫ ≤ -b/2 := hleft
      nlinarith [mul_le_mul_of_nonneg_left h hb]
    | succ k ih =>
      have hprev := ih (by omega)
      have hnon := ho k (k+2) (by omega) (by omega)
      have hm : ⟪a (k+1), a (k+2)⟫ ≤ -(1/2 : ℝ) := hmid (k+1) (by omega) hk
      have hp : ⟪x (k+1), a (k+2)⟫ ≤ -b/2 := by
        rw [hstep, inner_add_left, real_inner_smul_left]
        linarith [mul_le_mul_of_nonneg_left hm hb]
      rw [hstep (k+1), hadd]
      nlinarith [mul_le_mul_of_nonneg_left hp hb]
  have hlast : ⟪x (n+1), a (n+2)⟫ ≤ -1 := by
    rw [hstep, inner_add_left, real_inner_smul_left]
    have he : ⟪a (n+1), a (n+2)⟫ ≤ -b/2 := hright
    nlinarith [ho n (n+2) (by omega) le_rfl, mul_le_mul_of_nonneg_left he hb]
  have hzero : x (n+1) + a (n+2) = 0 := by
    apply norm_eq_zero.mp
    have hs := norm_add_sq_real (x (n+1)) (a (n+2))
    rw [hu] at hs
    nlinarith [hnorm n le_rfl, norm_nonneg (x (n+1) + a (n+2))]
  let P := Submodule.span ℝ (α '' {j | j ≠ p 0})
  have hm (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n+2) : a j ∈ P :=
    Submodule.subset_span ⟨p j, hfirst j h1 h2, rfl⟩
  have hrest : b • (∑ j ∈ Finset.range (n+1), a (j+1)) + a (n+2) ∈ P := by
    apply P.add_mem _ (hm _ (by omega) le_rfl)
    apply P.smul_mem
    apply P.sum_mem
    intro j hj
    exact hm _ (by omega) (by have := Finset.mem_range.mp hj; omega)
  change (a 0 + b • ∑ j ∈ Finset.range (n+1), a (j+1)) + a (n+2) = 0 at hzero
  rw [add_assoc, add_eq_zero_iff_eq_neg] at hzero
  exact (hind.notMem_span_image (s := {j | j ≠ p 0}) (x := p 0) (by simp))
    (show a 0 ∈ P from hzero ▸ P.neg_mem hrest)

/-- The four-vertex test from C2, S4, with coefficients 1, 2, 2, 1. -/
theorem four_vertex_middle_angle {a b c d : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (hab : ⟪a, b⟫ ≤ -(1/2 : ℝ))
    (hcd : ⟪c, d⟫ ≤ -(1/2 : ℝ)) (hac : ⟪a, c⟫ ≤ 0) (had : ⟪a, d⟫ ≤ 0)
    (hbd : ⟪b, d⟫ ≤ 0) {m : ℕ} (hm : 2 ≤ m)
    (hbc : ⟪b, c⟫ = -Real.cos (Real.pi / m)) : m ≤ 4 := by
  by_contra! hn
  have hf : (5 : ℝ) ≤ m := by exact_mod_cast (show 5 ≤ m by omega)
  have hcos : Real.cos (Real.pi / 5) ≤ Real.cos (Real.pi / m) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · linarith [Real.pi_pos]
    · exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hf
  rw [Real.cos_pi_div_five] at hcos
  have hr : 2 < Real.sqrt 5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  let v := a + (2 : ℝ) • b + (2 : ℝ) • c + d
  have hs : 0 ≤ ⟪v,v⟫ := real_inner_self_nonneg
  dsimp [v] at hs
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b, real_inner_comm a c, real_inner_comm a d, real_inner_comm b c,
    real_inner_comm b d, real_inner_comm c d, real_inner_self_eq_norm_sq, ha, hd] at hs
  norm_num [norm_smul, hb, hc] at hs
  linarith

/-- Integrality of the scaled simple-root pairings is preserved word by word. -/
private theorem word_scaled_pairing (hunit : ∀ i, ‖α i‖ = 1)
    (d : ι → ℝ) {D : Set ι}
    (hc : ∀ i ∈ D, ∀ j ∈ D, ∃ k : ℤ,
      (2 * ⟪α i, α j⟫) * d j = (k : ℝ) * d i)
    {s : ι} (hs : s ∈ D) (hd : d s = 1) {g : Module.End ℝ V} (hg : InW α D g) :
    ∀ j ∈ D, ∃ k : ℤ, (2 * ⟪g (α s), α j⟫) * d j = k := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil =>
    intro j hj
    obtain ⟨k, hk⟩ := hc s hs j hj
    exact ⟨k, by simpa [hd] using hk⟩
  | cons i l ih =>
    have hi := hl i (by simp)
    have hrest := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    intro j hj
    obtain ⟨z, hz⟩ := hrest j hj
    obtain ⟨u, hu⟩ := hrest i hi
    obtain ⟨k, hk⟩ := hc i hi j hj
    let v := ((l.map fun j => sref (α j)).prod) (α s)
    change 2 * ⟪v, α j⟫ * d j = z at hz
    change 2 * ⟪v, α i⟫ * d i = u at hu
    refine ⟨z - u*k, ?_⟩
    change 2 * ⟪v - (2 * ⟪α i, v⟫ / ⟪α i, α i⟫) • α i, α j⟫ * d j = _
    have hii : ⟪α i, α i⟫ = 1 := by simp [hunit]
    rw [hii, div_one, inner_sub_left, real_inner_smul_left, real_inner_comm v (α i)]
    push_cast
    linear_combination hz - (2 * ⟪v, α i⟫) * hk - (k : ℝ) * hu

theorem no_opposition_across_four (hunit : ∀ i, ‖α i‖ = 1) {D : Set ι} (side : ι → Bool)
    (hsame : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → side i = side j →
      ⟪α i, α j⟫ = 0 ∨ ⟪α i, α j⟫ = -(1/2 : ℝ))
    (hcross : ∀ i ∈ D, ∀ j ∈ D, side i ≠ side j →
      ⟪α i, α j⟫ = 0 ∨ ⟪α i, α j⟫ = -Real.sqrt 2 / 2)
    {s t : ι} (hs : s ∈ D) (ht : t ∈ D) (hsf : side s = false) (htt : side t = true)
    {g : Module.End ℝ V} (hg : InW α D g) : g (α s) ≠ -α t := by
  let d := fun i => if side i then Real.sqrt 2 else 1
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hpair (i) (hi : i ∈ D) (j) (hj : j ∈ D) :
      ∃ k : ℤ, (2 * ⟪α i, α j⟫) * d j = (k : ℝ) * d i := by
    by_cases he : i = j
    · subst j
      exact ⟨2, by simp [hunit]⟩
    by_cases hside : side i = side j
    · rcases hsame i hi j hj he hside with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨-1, by simp [d, hside, h]⟩
    · rcases hcross i hi j hj hside with h | h
      · exact ⟨0, by simp [h]⟩
      · cases hsi : side i <;> cases hsj : side j
        · exact (hside (hsi.trans hsj.symm)).elim
        · exact ⟨-2, by simp [d, hsi, hsj, h]; nlinarith⟩
        · exact ⟨-1, by simp [d, hsi, hsj, h]; ring⟩
        · exact (hside (hsi.trans hsj.symm)).elim
  intro heq
  obtain ⟨z, hz⟩ := word_scaled_pairing hunit d hpair hs (by simp [d, hsf]) hg t ht
  simp [heq, hunit, d, htt] at hz
  have hs₁ : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs₂ : Real.sqrt 2 < 3/2 := by nlinarith [Real.sqrt_nonneg 2]
  have hz₁ : (-3 : ℤ) < z := by exact_mod_cast (show (-3 : ℝ) < z by linarith)
  have hz₂ : z < (-2 : ℤ) := by exact_mod_cast (show (z : ℝ) < -2 by linarith)
  omega

private theorem word_inner (hunit : ∀ i, ‖α i‖ = 1) {S : Set ι}
    {g : Module.End ℝ V} (hg : InW α S g) (a b : V) : ⟪g a, g b⟫ = ⟪a, b⟫ := by
  have h := norm_add_sq_real (g a) (g b)
  rw [← map_add, word_norm hunit hg, word_norm hunit hg, word_norm hunit hg] at h
  linarith [norm_add_sq_real a b]

private theorem cos_angle_mono {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Real.cos (Real.pi / k) ≤ Real.cos (Real.pi / m) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · positivity
  · exact div_le_self Real.pi_pos.le hk'
  · exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hm'

/-- On a path with at least three vertices, opposition acting by reversal forces
every edge label to be three. The ambient space can contain an orthogonal complement. -/
theorem reversed_path_labels_three (hind : LinearIndependent ℝ α) (hunit : ∀ j, ‖α j‖ = 1)
    (p : ℕ → ι) (N : ℕ) (hN : 2 ≤ N) (hp : Set.InjOn p (Set.Iic N))
    (m : ℕ → ℕ) (hedge : ∀ j < N, 3 ≤ m j ∧
      ⟪α (p j), α (p (j+1))⟫ = -Real.cos (Real.pi / m j))
    (hfar : ∀ i j, i+1 < j → j ≤ N → ⟪α (p i), α (p j)⟫ = 0)
    {g : Module.End ℝ V} (hg : InW α (p '' Set.Iic N) g)
    (hrev : ∀ j ≤ N, g (α (p j)) = -α (p (N-j))) : ∀ i < N, m i = 3 := by
  classical
  let e := fun j => ⟪α (p j), α (p (j+1))⟫
  have weak (j) (hj : j < N) : e j ≤ -(1/2 : ℝ) := by
    have hc := cos_angle_mono (k := 3) (by decide) (hedge j hj).1
    norm_num [Real.cos_pi_div_three] at hc
    change ⟪_, _⟫ ≤ _
    rw [(hedge j hj).2]
    linarith
  have heavy (j) (hj : j < N) (hm : 4 ≤ m j) : e j ≤ -Real.sqrt 2 / 2 := by
    have hc := cos_angle_mono (k := 4) (by decide) hm
    norm_num [Real.cos_pi_div_four] at hc
    change ⟪_, _⟫ ≤ _
    rw [(hedge j hj).2]
    linarith
  have off (a b) (hab : a < b) (hb : b ≤ N) : ⟪α (p a), α (p b)⟫ ≤ 0 := by
    by_cases h : a+1 = b
    · subst b
      exact (weak a (by omega)).trans (by norm_num)
    · exact (hfar a b (by omega) hb).le
  have unique (i j) (hij : i < j) (hj : j < N)
      (hiw : e i ≤ -Real.sqrt 2 / 2) (hjw : e j ≤ -Real.sqrt 2 / 2) : False := by
    let n := j-i-1
    have hid : i + (n+1) = j := by dsimp [n]; omega
    apply no_two_heavy_path_edges hind hunit (fun k => p (i+k)) n
    · intro k hk hk' he
      have := hp (show i+k ∈ Set.Iic N from by change i+k ≤ N; omega)
        (show i+0 ∈ Set.Iic N from by change i+0 ≤ N; omega) he
      omega
    · intro a b hab hb
      exact off (i+a) (i+b) (by omega) (by omega)
    · intro k hk hk'
      exact weak (i+k) (by omega)
    · exact hiw
    · change e (i+(n+1)) ≤ _
      rwa [hid]
  intro i hi
  by_contra hm3
  have him := (hedge i hi).1
  have hiw := heavy i hi (by omega)
  let h := N-(i+1)
  have hh : h < N := by dsimp [h]; omega
  have hmirror : e h = e i := by
    have eq := word_inner hunit hg (α (p i)) (α (p (i+1)))
    rw [hrev i (by omega), hrev (i+1) (by omega), inner_neg_left, inner_neg_right, neg_neg,
      show N-i = h+1 by dsimp [h]; omega] at eq
    exact (real_inner_comm (α (p (h+1))) (α (p h))).trans eq
  have hcenter : h = i := by
    rcases lt_trichotomy h i with hlt | he | hgt
    · exact (unique h i hlt hi (hmirror ▸ hiw) hiw).elim
    · exact he
    · exact (unique i h hgt hh hiw (hmirror ▸ hiw)).elim
  have hn : N = 2*i+1 := by dsimp [h] at hcenter; omega
  have hprev : i-1+1 = i := by omega
  have hleft := weak (i-1) (by omega)
  change ⟪α (p (i-1)), α (p (i-1+1))⟫ ≤ _ at hleft
  rw [hprev] at hleft
  have hm4 := four_vertex_middle_angle (hunit (p (i-1))) (hunit (p i))
    (hunit (p (i+1))) (hunit (p (i+2))) hleft (weak (i+1) (by omega))
    (off _ _ (by omega) (by omega)) (off _ _ (by omega) (by omega))
    (off _ _ (by omega) (by omega)) (m := m i) (by omega) (hedge i hi).2
  have hi4 : m i = 4 := by omega
  have hother (k) (hk : k < N) (hki : k ≠ i) : m k = 3 := by
    by_contra he
    have hkm := (hedge k hk).1
    have hw := heavy k hk (by omega)
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · exact unique k i hlt hi hw hiw
    · exact unique i k hgt hk hiw hw
  let side := fun v => decide (v ∉ p '' Set.Iic i)
  have hs (k) (hk : k ≤ N) : side (p k) = decide (i < k) := by
    have he : p k ∈ p '' Set.Iic i ↔ k ≤ i := by
      constructor
      · rintro ⟨j, hj, eq⟩
        have hj' : j ≤ i := hj
        have hki := hp (show j ∈ Set.Iic N from by change j ≤ N; omega) hk eq
        omega
      · exact fun hki => ⟨k, hki, rfl⟩
    simp only [side, he, not_le]
  have hcut (k) (hk : k < N) : side (p k) ≠ side (p (k+1)) ↔ k = i := by
    rw [hs k (by omega), hs (k+1) (by omega)]
    by_cases h₁ : i < k <;> by_cases h₂ : i < k+1 <;> simp [h₁, h₂] <;> omega
  have pairs (v z) (hv : v ∈ p '' Set.Iic N) (hz : z ∈ p '' Set.Iic N) (hvz : v ≠ z) :
      ⟪α v, α z⟫ = 0 ∨ ∃ k < N, ⟪α v, α z⟫ = e k ∧
        (side v ≠ side z ↔ k = i) := by
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, rfl⟩ := hz
    change a ≤ N at ha
    change b ≤ N at hb
    by_cases hab : a+1 = b
    · subst b
      exact Or.inr ⟨a, by omega, rfl, hcut a (by omega)⟩
    by_cases hba : b+1 = a
    · subst a
      exact Or.inr ⟨b, by omega, real_inner_comm _ _,
        ne_comm.trans (hcut b (by omega))⟩
    · have hne : a ≠ b := fun h => hvz (congrArg p h)
      rcases lt_or_gt_of_ne hne with hab' | hba'
      · exact Or.inl (hfar _ _ (by omega) hb)
      · exact Or.inl ((real_inner_comm _ _).trans (hfar _ _ (by omega) ha))
  apply no_opposition_across_four hunit side (D := p '' Set.Iic N) (s := p 0) (t := p N)
      ?_ ?_ ⟨0, Nat.zero_le N, rfl⟩ ⟨N, Nat.le_refl N, rfl⟩ ?_ ?_ hg (by simpa using hrev 0 (Nat.zero_le N))
  · intro v hv z hz hne hsame
    rcases pairs v z hv hz hne with hzero | ⟨k, hk, he, hcut'⟩
    · exact Or.inl hzero
    · have hk3 := hother k hk (fun hki => (hcut'.mpr hki) hsame)
      right
      rw [he, show e k = _ from (hedge k hk).2, hk3]
      norm_num [Real.cos_pi_div_three]
  · intro v hv z hz hne
    rcases pairs v z hv hz (fun eq => hne (congrArg side eq)) with hzero | ⟨k, hk, he, hcut'⟩
    · exact Or.inl hzero
    · have hk4 : m k = 4 := (hcut'.mp hne) ▸ hi4
      right
      rw [he, show e k = _ from (hedge k hk).2, hk4]
      norm_num [Real.cos_pi_div_four, neg_div]
  · simp [hs 0 (Nat.zero_le N)]
  · simp [hs N le_rfl, hi]

/-- In the even dihedral case the m-th power of the complex coordinate of a
word image of the first simple root is one. The other simple root has power -1. -/
theorem one_edge_opposition_odd (hind : LinearIndependent ℝ α) (hunit : ∀ j, ‖α j‖ = 1)
    {i j : ι} (hne : i ≠ j) {m : ℕ} (hm : 2 ≤ m)
    (hangle : ⟪α i, α j⟫ = -Real.cos (Real.pi / m))
    {g : Module.End ℝ V} (hg : InW α {i, j} g) (hswap : g (α i) = -α j) :
    Odd m := by
  classical
  by_contra hodd
  have heven : Even m := Nat.not_odd_iff_even.mp hodd
  let θ := Real.pi / m
  let q := Complex.exp ((θ : ℂ) * Complex.I)
  have hsum : q + (starRingEnd ℂ) q = 2 * (Real.cos θ : ℂ) := by
    rw [Complex.add_conj]
    simp [q, Complex.exp_ofReal_mul_I_re]
  rw [Complex.ofReal_cos] at hsum
  have hprod : q * (starRingEnd ℂ) q = 1 := by
    rw [Complex.mul_conj']
    simp [q, Complex.norm_exp_ofReal_mul_I]
  have hpow : q ^ m = -1 := by
    unfold q
    rw [← Complex.exp_nat_mul]
    have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hmul : (m : ℂ) * ((θ : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      dsimp [θ]
      push_cast
      field_simp
    rw [hmul, Complex.exp_pi_mul_I]
  let z := fun u v : ℝ => (u : ℂ) - (v : ℂ) * q
  have hconj (u v : ℝ) (hz : (z u v)^m = 1) : ((starRingEnd ℂ) (z u v))^m = 1 := by
    rw [← map_pow, hz, map_one]
  have hiss : ⟪α i, α i⟫ = 1 := by simp [hunit]
  have hjss : ⟪α j, α j⟫ = 1 := by simp [hunit]
  have hji : ⟪α j, α i⟫ = -Real.cos θ := (real_inner_comm _ _).trans hangle
  have hg' {f : Module.End ℝ V} (hf : InW α {i, j} f) :
      ∃ u v : ℝ, f (α i) = u • α i + v • α j ∧ (z u v)^m = 1 := by
    obtain ⟨l, hl, rfl⟩ := hf
    induction l with
    | nil => exact ⟨1, 0, by simp, by simp [z]⟩
    | cons t l ih =>
      obtain ⟨u, v, hvec, hz⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      have ht := hl t (by simp)
      have ht' : t = i ∨ t = j := ht
      rcases ht' with h | h
      · subst t
        refine ⟨-u + 2 * Real.cos θ * v, v, ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, hvec]
          change _ - (2 * ⟪α i, u • α i + v • α j⟫ / ⟪α i, α i⟫) • α i = _
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hiss, hangle]
          change _ - (2 * (u * 1 + v * -Real.cos θ) / 1) • α i = _
          module
        · have he : z (-u + 2 * Real.cos θ * v) v = -(starRingEnd ℂ) (z u v) := by
            simp [z]
            linear_combination -(v : ℂ) * hsum
          rw [he, heven.neg_pow, hconj _ _ hz]
      · subst t
        refine ⟨u, -v + 2 * Real.cos θ * u, ?_, ?_⟩
        · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, hvec]
          change _ - (2 * ⟪α j, u • α i + v • α j⟫ / ⟪α j, α j⟫) • α j = _
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hjss, hji]
          module
        · have he : z u (-v + 2 * Real.cos θ * u) =
                -(q^2 * (starRingEnd ℂ) (z u v)) := by
            simp [z]
            linear_combination (u : ℂ) * q * hsum - ((u : ℂ) + (v : ℂ)*q) * hprod
          rw [he, heven.neg_pow, mul_pow, ← pow_mul, Nat.mul_comm 2 m, pow_mul,
            hpow, hconj _ _ hz]
          norm_num
  obtain ⟨u, v, hvec, hz⟩ := hg' hg
  let coeff := fun k => if k = i then u else v+1
  have hsum₀ : ∑ k ∈ ({i,j} : Finset ι), coeff k • α k = 0 := by
    simp [coeff, hne, hne.symm, add_smul]
    rw [hswap] at hvec
    calc
      u • α i + (v • α j + α j) = (u • α i + v • α j) + α j := (add_assoc _ _ _).symm
      _ = 0 := by rw [← hvec, neg_add_cancel]
  have hc := linearIndependent_iff'.mp hind _ coeff hsum₀
  have hu : u = 0 := by simpa [coeff] using hc i (by simp)
  have hv : v + 1 = 0 := by simpa [coeff, hne.symm] using hc j (by simp)
  have hv' : v = -1 := by linarith
  norm_num [z, hu, hv', hpow] at hz

/-- The vector pairing to one with all the simple roots has strictly positive
simple-root coordinates. This only uses positive definiteness and obtuse angles. -/
private theorem positive_dual_sum [Fintype ι] (hind : LinearIndependent ℝ α)
    (hoff : ∀ i j, i ≠ j → ⟪α i, α j⟫ ≤ 0) :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ i, ⟪α i, ∑ j, c j • α j⟫ = 1 := by
  classical
  let G := Matrix.gram ℝ α
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hind)
  let c := G⁻¹.mulVec (fun _ => (1 : ℝ))
  let z := ∑ j, c j • α j
  have hG : G.mulVec c = fun _ => (1 : ℝ) := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hinner (i) : ⟪α i, z⟫ = 1 := by
    simpa [z, inner_sum, real_inner_smul_right, G, Matrix.mulVec, dotProduct, mul_comm]
      using congrFun hG i
  let B := Finset.univ.filter fun i => c i < 0
  let v := ∑ i ∈ B, c i • α i
  let w := ∑ j ∈ Finset.univ \ B, c j • α j
  have hs : v + w = z := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ B)
  have hcross : 0 ≤ ⟪v,w⟫ := by
    change 0 ≤ ⟪∑ i ∈ B, c i • α i, w⟫
    rw [sum_inner]
    apply Finset.sum_nonneg
    intro i hi
    have hci : c i < 0 := (Finset.mem_filter.mp hi).2
    rw [real_inner_smul_left]
    apply mul_nonneg_of_nonpos_of_nonpos hci.le
    change ⟪α i, ∑ j ∈ Finset.univ \ B, c j • α j⟫ ≤ 0
    rw [inner_sum]
    apply Finset.sum_nonpos
    intro j hj
    have hjB := (Finset.mem_sdiff.mp hj).2
    have hcj : 0 ≤ c j := by simpa [B] using hjB
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos hcj (hoff i j (fun he => hjB (he ▸ hi)))
  have hnon (i) : 0 ≤ c i := by
    by_contra! hci
    have hmem : i ∈ B := by simp [B, hci]
    have hneg : (∑ j ∈ B, c j) < 0 := Finset.sum_neg
      (fun j hj => (Finset.mem_filter.mp hj).2) ⟨i,hmem⟩
    have he : ⟪v,z⟫ = ∑ j ∈ B, c j := by simp [v, sum_inner, real_inner_smul_left, hinner]
    rw [← hs, inner_add_right] at he
    linarith [real_inner_self_nonneg (x := v)]
  refine ⟨c, ?_, hinner⟩
  intro i
  by_contra! hnot
  have hci := le_antisymm hnot (hnon i)
  have hle : ⟪α i,z⟫ ≤ 0 := by
    simp only [z, inner_sum, real_inner_smul_right]
    apply Finset.sum_nonpos
    intro j _
    by_cases hij : i = j
    · subst j
      simp [hci]
    · exact mul_nonpos_of_nonneg_of_nonpos (hnon j) (hoff i j hij)
  linarith [hinner i]

private theorem unit_positive_sum_is_generator [Fintype ι] (hunit : ∀ i, ‖α i‖ = 1)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 1) {x : V}
    (hx : x = ∑ i, f i • α i) (hn : ‖x‖ = 1) : ∃ i, x = α i := by
  classical
  have hle i : ⟪α i, x⟫ ≤ 1 := by simpa [hunit, hn] using real_inner_le_norm (α i) x
  have hzero : (∑ i, f i * (1 - ⟪α i, x⟫)) = 0 := by
    have he := congrArg (fun y => ⟪y, x⟫) hx
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow] at he
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs, ← he, sub_self]
  obtain ⟨i, hi⟩ : ∃ i, 0 < f i := by
    by_contra! h
    have h₀ : ∀ i, f i = 0 := fun i => le_antisymm (h i) (hf i)
    simp [h₀] at hs
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hf j) (sub_nonneg.mpr (hle j)))).mp hzero i (Finset.mem_univ i)
  have hp : 1 - ⟪α i, x⟫ = 0 := (mul_eq_zero.mp hterm).resolve_left hi.ne'
  refine ⟨i, (sub_eq_zero.mp ?_).symm⟩
  apply norm_eq_zero.mp
  nlinarith [norm_sub_sq_real (α i) x, hunit i, hn, norm_nonneg (α i - x)]

theorem isometry_permutes_unit_generators [Fintype ι] (hind : LinearIndependent ℝ α)
    (hunit : ∀ i, ‖α i‖ = 1) (hoff : ∀ i j, i ≠ j → ⟪α i, α j⟫ ≤ 0)
    (T : Module.End ℝ V) (hT : ∀ x, ‖T x‖ = ‖x‖)
    (hcone : ∀ i, ∃ f : ι → ℝ, T (α i) = ∑ j, f j • α j ∧ ∀ j, 0 ≤ f j) :
    ∃ σ : Equiv.Perm ι, ∀ i, T (α i) = α (σ i) := by
  classical
  choose f he hf using hcone
  have hsum i : 1 ≤ ∑ j, f i j := by
    calc
      1 = ‖T (α i)‖ := by rw [hT, hunit]
      _ = ‖∑ j, f i j • α j‖ := congrArg norm (he i)
      _ ≤ ∑ j, ‖f i j • α j‖ := norm_sum_le _ _
      _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf _ _), hunit]
  obtain ⟨c, hc, hcz⟩ := positive_dual_sum hind hoff
  let z := ∑ i, c i • α i
  have hz (i) : ⟪α i,z⟫ = 1 := hcz i
  have hTi (i) : ⟪T (α i), z⟫ = ∑ j, f i j := by
    rw [he i, sum_inner]
    simp [real_inner_smul_left, hz]
  have h₁ : ⟪z,z⟫ = ∑ i, c i := by
    calc
      ⟪z,z⟫ = ⟪∑ i, c i • α i, z⟫ := rfl
      _ = _ := by rw [sum_inner]; simp [real_inner_smul_left, hz]
  have h₂ : ⟪T z,z⟫ = ∑ i, c i * ∑ j, f i j := by
    calc
      ⟪T z,z⟫ = ⟪T (∑ i, c i • α i), z⟫ := rfl
      _ = _ := by rw [map_sum, sum_inner]; simp [map_smul, real_inner_smul_left, hTi]
  have hall : ∀ i, (∑ j, f i j) = 1 := by
    have hb := real_inner_le_norm (T z) z
    rw [hT, ← sq, ← real_inner_self_eq_norm_sq, h₁, h₂] at hb
    have hp (i) : 0 ≤ c i * ((∑ j, f i j) - 1) := mul_nonneg (hc i).le (sub_nonneg.mpr (hsum i))
    have h₀ : (∑ i, c i * ((∑ j, f i j)-1)) = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg (fun i _ => hp i))
      simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, sub_nonpos] using hb
    intro i
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp h₀ i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (hc i).ne')
  choose σ hσ using fun i => unit_positive_sum_is_generator hunit (hf i) (hall i) (he i)
    ((hT (α i)).trans (hunit i))
  have hinj : Function.Injective σ := by
    intro i j heq
    apply hind.injective
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hT, map_sub, hσ i, hσ j, heq, sub_self, norm_zero]
  exact ⟨Equiv.ofBijective σ ⟨hinj, Finite.surjective_of_injective hinj⟩, hσ⟩

theorem longest_permutes_simples (hind : LinearIndependent ℝ α)
    (hunit : ∀ i, ‖α i‖ = 1) {D : Finset ι}
    (hoff : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ⟪α i, α j⟫ ≤ 0)
    {w : Module.End ℝ V} (hw : IsLongestIn α D w) :
    ∃ σ : Equiv.Perm D, ∀ i : D, w (α i) = -α (σ i) := by
  classical
  let β := fun i : D => α i
  have hβ : LinearIndependent ℝ β := hind.comp _ Subtype.val_injective
  have hp (i : D) : IsPosRootIn α D (α i) := by
    refine ⟨⟨1, word_one, i, i.2, rfl⟩, fun k => if k = i.val then 1 else 0, ?_, ?_⟩
    · simp [ite_smul, i.2]
    · intro k _
      by_cases hk : k = i.val <;> simp [hk]
  obtain ⟨σ,hσ⟩ := isometry_permutes_unit_generators hβ (fun i => hunit i)
    (fun i j hij => hoff _ i.2 _ j.2 (fun he => hij (Subtype.ext he))) (-w)
    (fun x => by simpa using word_norm hunit hw.1 x) (by
      intro i
      obtain ⟨f, he, hn⟩ := (hw.2 _ (hp i)).2
      refine ⟨fun j => f j, ?_, fun j => hn j j.2⟩
      change -w (α i) = ∑ j : D, f j • α j
      rw [Finset.sum_coe_sort D (fun j => f j • α j)]
      exact he)
  exact ⟨σ, fun i => neg_eq_iff_eq_neg.mp (hσ i)⟩

private theorem injective_unit_steps (N : ℕ) (F : ℕ → ℕ) (hr : ∀ k ≤ N, F k ≤ N)
    (hf : Set.InjOn F (Set.Iic N))
    (hs : ∀ k < N, F (k+1) = F k + 1 ∨ F k = F (k+1) + 1) :
    (∀ k ≤ N, F k = k) ∨ (∀ k ≤ N, F k = N-k) := by
  by_cases hn : N = 0
  · subst N
    exact Or.inl fun k hk => by have := hr k hk; omega
  have hsep (k) (hk : k+2 ≤ N) : F k ≠ F (k+2) := by
    intro he
    have := hf (show k ∈ Set.Iic N from by change k ≤ N; omega) hk he
    omega
  rcases hs 0 (by omega) with ha | ha
  · have hinc (k) (hk : k < N) : F (k+1) = F k + 1 := by
      induction k with
      | zero => exact ha
      | succ k ih =>
        have := ih (by omega)
        have hdiff : F k ≠ F (k + 1 + 1) := hsep k (by omega)
        rcases hs (k+1) hk with h | h <;> omega
    have hv (k) (hk : k ≤ N) : F k = F 0 + k := by
      induction k with
      | zero => omega
      | succ k ih => have := ih (by omega); have := hinc k (by omega); omega
    have := hv N le_rfl
    have := hr N le_rfl
    exact Or.inl fun k hk => by have := hv k hk; omega
  · have hdec (k) (hk : k < N) : F k = F (k+1) + 1 := by
      induction k with
      | zero => exact ha
      | succ k ih =>
        have := ih (by omega)
        have hdiff : F k ≠ F (k + 1 + 1) := hsep k (by omega)
        rcases hs (k+1) hk with h | h <;> omega
    have hv (k) (hk : k ≤ N) : F k + k = F 0 := by
      induction k with
      | zero => omega
      | succ k ih => have := ih (by omega); have := hdec k (by omega); omega
    have := hv N le_rfl
    have := hr 0 (Nat.zero_le _)
    exact Or.inr fun k hk => by have := hv k hk; omega

/-- C2, S1--S4 for an ordered path: its longest element acting nontrivially
after negation forces all labels three, or one edge of odd label. -/
theorem longest_path_labels (hind : LinearIndependent ℝ α) (hunit : ∀ j, ‖α j‖ = 1)
    {D : Finset ι} (p : ℕ → ι) (N : ℕ) (hp : Set.InjOn p (Set.Iic N))
    (hD : p '' Set.Iic N = (D : Set ι)) (m : ℕ → ℕ)
    (hedge : ∀ j < N, 3 ≤ m j ∧ ⟪α (p j), α (p (j+1))⟫ = -Real.cos (Real.pi / m j))
    (hfar : ∀ i j, i+1 < j → j ≤ N → ⟪α (p i), α (p j)⟫ = 0)
    {w : Module.End ℝ V} (hw : IsLongestIn α D w)
    (hn : ¬ ∀ v ∈ Submodule.span ℝ (α '' (D : Set ι)), w v = -v) :
    (∀ i < N, m i = 3) ∨ (N = 1 ∧ Odd (m 0)) := by
  classical
  have hwD : InW α (p '' Set.Iic N) w := hD ▸ hw.1
  have he (k) (hk : k < N) : ⟪α (p k), α (p (k+1))⟫ ≤ -(1/2 : ℝ) := by
    have h := cos_angle_mono (k := 3) (by decide) (hedge k hk).1
    norm_num [Real.cos_pi_div_three] at h
    rw [(hedge k hk).2]
    linarith
  have ho (i j : ℕ) (hij : i < j) (hj : j ≤ N) : ⟪α (p i), α (p j)⟫ ≤ 0 := by
    by_cases hh : i+1 = j
    · subst j
      exact (he i (by omega)).trans (by norm_num)
    · exact (hfar _ _ (by omega) hj).le
  obtain ⟨σ,hσ⟩ := longest_permutes_simples hind hunit (D := D) (by
    intro i hi j hj hnij
    obtain ⟨a, ha, rfl⟩ := (hD.symm ▸ hi : i ∈ p '' Set.Iic N)
    obtain ⟨b, hb, rfl⟩ := (hD.symm ▸ hj : j ∈ p '' Set.Iic N)
    have hab : a ≠ b := fun eq => hnij (congrArg p eq)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ho _ _ h hb
    · rw [real_inner_comm]
      exact ho _ _ h ha) hw
  have hmap (k : ℕ) : ∃ j ≤ N, k ≤ N → w (α (p k)) = -α (p j) := by
    by_cases hk : k ≤ N
    · have hi : p k ∈ D := by change p k ∈ (D : Set ι); rw [← hD]; exact ⟨k, hk, rfl⟩
      let t : D := σ ⟨p k,hi⟩
      have ht : t.val ∈ p '' Set.Iic N := hD ▸ t.2
      obtain ⟨j, hj, hjt⟩ := ht
      exact ⟨j, hj, fun _ => by rw [hjt]; exact hσ ⟨p k,hi⟩⟩
    · exact ⟨0, Nat.zero_le _, fun h => (hk h).elim⟩
  choose F hFN hF using hmap
  have hwinj : Function.Injective w := by
    obtain ⟨k, _, hkw, _⟩ := word_inverse hunit hw.1
    intro a b eq
    have h := congrArg k eq
    change (k*w) a = (k*w) b at h
    simpa [hkw] using h
  have hFinj : Set.InjOn F (Set.Iic N) := by
    intro a ha b hb eq
    apply hp ha hb
    apply hind.injective
    apply hwinj
    rw [hF a ha, hF b hb, eq]
  have hstep (k) (hk : k < N) : F (k+1) = F k + 1 ∨ F k = F (k+1) + 1 := by
    have hne : F k ≠ F (k+1) := fun eq => Nat.ne_of_lt (Nat.lt_succ_self _)
      (hFinj (show k ≤ N by omega) (show k+1 ≤ N by omega) eq)
    have hh := word_inner hunit hw.1 (α (p k)) (α (p (k+1)))
    rw [hF _ (by omega), hF _ (by omega), inner_neg_left, inner_neg_right, neg_neg] at hh
    have hneg := he k hk
    by_contra! hb
    rcases lt_or_gt_of_ne hne with h | h
    · have hz := hfar (F k) (F (k+1)) (by omega) (hFN _)
      linarith
    · have hz := (real_inner_comm _ _).trans (hfar (F (k+1)) (F k) (by omega) (hFN _))
      linarith
  rcases injective_unit_steps N F (fun k _ => hFN k) hFinj hstep with hid | hrev
  · exfalso
    apply hn
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨k, hk, rfl⟩ := (hD ▸ hi : i ∈ p '' Set.Iic N)
      rw [hF k hk, hid k hk]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, neg_add]
    | smul d x _ hx => rw [map_smul, hx, smul_neg]
  · have hrev' (k) (hk : k ≤ N) : w (α (p k)) = -α (p (N-k)) := by rw [hF _ hk, hrev k hk]
    by_cases htwo : 2 ≤ N
    · exact Or.inl (reversed_path_labels_three hind hunit p N htwo hp m hedge hfar hwD hrev')
    · rcases eq_or_ne N 0 with rfl | hN
      · exact Or.inl fun i hi => (Nat.not_lt_zero i hi).elim
      have hN₁ : N = 1 := by omega
      subst N
      have hset : p '' Set.Iic 1 = {p 0, p 1} := by
        ext i
        constructor
        · rintro ⟨k,hk,rfl⟩
          change k ≤ 1 at hk
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp
        · rintro (h | h)
          · exact ⟨0, by decide, h.symm⟩
          · exact ⟨1, by decide, h.symm⟩
      have hp01 : p 0 ≠ p 1 := fun hh => (by decide : (0 : ℕ) ≠ 1) (hp (by decide) (by decide) hh)
      refine Or.inr ⟨rfl, one_edge_opposition_odd hind hunit hp01 ?_ (hedge 0 (by decide)).2
        (hset ▸ hwD) (by simpa using hrev' 0 (by decide))⟩
      have := (hedge 0 (by decide)).1
      omega

theorem path_premise (hind : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hangle : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {D : Finset ι} (hD : D.Nonempty) (hpath : IsPathDiagram α D)
    {w : Module.End ℝ V} (hw : IsLongestIn α D w)
    (hn : ¬ ∀ v ∈ Submodule.span ℝ (α '' (D : Set ι)), w v = -v) :
    (∀ i ∈ D, ∀ j ∈ D, (diagram α).Adj i j → ⟪α i, α j⟫ = -(1/2 : ℝ)) ∨
    (D.card = 2 ∧ ∀ i ∈ D, ∀ j ∈ D, (diagram α).Adj i j →
      ∃ m : ℕ, 3 ≤ m ∧ Odd m ∧ ⟪α i, α j⟫ = -Real.cos (Real.pi / m)) := by
  classical
  obtain ⟨a, ha⟩ := hD
  obtain ⟨l, hl, hmem, had⟩ := hpath
  have hlen : 0 < l.length := List.length_pos_of_mem ((hmem _).mpr ha)
  let N := l.length - 1
  have hN : N+1 = l.length := by dsimp [N]; omega
  let p := fun k => if h : k < l.length then l.get ⟨k,h⟩ else a
  have hget (k) (hk : k < l.length) : p k = l.get ⟨k,hk⟩ := dif_pos hk
  have hp : Set.InjOn p (Set.Iic N) := by
    intro i hi j hj he
    change i ≤ N at hi
    change j ≤ N at hj
    rw [hget _ (by omega), hget _ (by omega)] at he
    exact congrArg Fin.val (hl.get_inj_iff.mp he)
  have hcover : p '' Set.Iic N = (D : Set ι) := by
    ext i
    constructor
    · rintro ⟨k,hk,rfl⟩
      change k ≤ N at hk
      rw [hget _ (by omega)]
      exact (hmem _).mp (List.get_mem ..)
    · intro hi
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((hmem _).mpr hi)
      exact ⟨k.val, (show k.val ≤ N by have := k.isLt; omega), (hget _ k.isLt).trans hk⟩
  have hadj (i j) (hij : i < j) (hj : j ≤ N) :
      (diagram α).Adj (p i) (p j) ↔ i+1 = j := by
    rw [hget i (by omega), hget j (by omega)]
    exact had _ _ hij
  have hlabel (k) : ∃ m : ℕ, k < N → 3 ≤ m ∧
      ⟪α (p k), α (p (k+1))⟫ = -Real.cos (Real.pi / m) := by
    by_cases hk : k < N
    · have he := (hadj k (k+1) (by omega) (by omega)).mpr rfl
      obtain ⟨m, hm, hm'⟩ := hangle _ _ he.1
      have heq : ⟪α (p k), α (p (k+1))⟫ = -Real.cos (Real.pi / m) := by simpa [hunit] using hm'
      refine ⟨m, fun _ => ⟨?_, heq⟩⟩
      by_contra! h
      have hm2 : m = 2 := by omega
      exact he.2 (by simpa [hm2, Real.cos_pi_div_two] using heq)
    · exact ⟨3, fun h => (hk h).elim⟩
  choose m hm using hlabel
  have hfar (i j) (hij : i+1 < j) (hj : j ≤ N) : ⟪α (p i), α (p j)⟫ = 0 := by
    by_contra h
    have hne : p i ≠ p j := fun eq => Nat.ne_of_lt (by omega : i < j)
      (hp (show i ≤ N by omega) hj eq)
    have := (hadj i j (by omega) hj).mp ⟨hne,h⟩
    omega
  have hedge (i j : ι) (hi : i ∈ D) (hj : j ∈ D) (hh : (diagram α).Adj i j) :
      ∃ k < N, ⟪α i, α j⟫ = -Real.cos (Real.pi / m k) := by
    obtain ⟨s,hs,rfl⟩ := (hcover.symm ▸ (hi : i ∈ (D : Set ι)) : i ∈ p '' Set.Iic N)
    obtain ⟨t,ht,rfl⟩ := (hcover.symm ▸ (hj : j ∈ (D : Set ι)) : j ∈ p '' Set.Iic N)
    change s ≤ N at hs
    change t ≤ N at ht
    have hne : s ≠ t := fun eq => hh.1 (congrArg p eq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he := (hadj s t hlt ht).mp hh
      exact ⟨s, by omega, he ▸ (hm s (by omega)).2⟩
    · have he := (hadj t s hgt hs).mp ((diagram α).adj_symm hh)
      refine ⟨t, by omega, (real_inner_comm _ _).trans ?_⟩
      exact he ▸ (hm t (by omega)).2
  rcases longest_path_labels hind hunit p N hp hcover m hm hfar hw hn with hthree | ⟨h1,hodd⟩
  · left
    intro i hi j hj hh
    obtain ⟨k,hk,he⟩ := hedge i j hi hj hh
    rw [he, hthree _ hk]
    norm_num [Real.cos_pi_div_three]
  · right
    have hlD : l.toFinset = D := Finset.ext fun j => (List.mem_toFinset).trans (hmem j)
    refine ⟨by rw [← hlD, List.toFinset_card_of_nodup hl]; omega, ?_⟩
    intro i hi j hj hh
    obtain ⟨k,hk,he⟩ := hedge i j hi hj hh
    have hk0 : k = 0 := by omega
    exact ⟨m 0, (hm 0 (by omega)).1, hodd, hk0 ▸ he⟩

end PathOpposition

private theorem exists_longest (F : DiagramData α) : ∃ w, IsLongestIn α F.D w := by
  obtain ⟨d,height⟩ := positive_root_halfspace F
  obtain ⟨g,hg,dom,_⟩ := dominant_pair F (-d) 0
  obtain ⟨k,hk,_,gk⟩ := word_inverse F.unit hg
  refine ⟨k,hk,?_⟩
  intro b hb
  apply (signed_image F hk hb).resolve_left
  intro root
  have pos := height _ root
  have ip := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) g).mp (word_norm F.unit hg) (k b) d
  have back : g (k b)=b := congrArg (fun f : Module.End ℝ V => f b) gk
  rw [back] at ip
  have n : 0 ≤ ⟪b,g (-d)⟫ := by
    obtain ⟨c,rep,nn⟩ := hb.2
    rw [rep,sum_inner]
    exact Finset.sum_nonneg fun i hi => by rw [real_inner_smul_left]; exact mul_nonneg (nn i hi) (dom i hi)
  rw [map_neg,inner_neg_right,ip] at n
  linarith

theorem elliptic_law_path [Fintype ι] (F : DiagramData α) {v : Module.End ℝ V}
    (hv : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v) (path : IsPathDiagram α F.D) :
    2 * (nMax α F.D (F.J : Set ι) v : ℤ) = fixDim α F.D (-v) + (F.J.card : ℤ) -
      F.K.card - correction F v := by
  by_cases central : HasNegOneIn α F.D
  · exact elliptic_law_central_path F hv ell path central
  obtain ⟨w,long⟩ := exists_longest F
  rcases PathOpposition.path_premise F.independent F.unit F.angle F.connected.1 path long
    (fun neg => central ⟨w,long.1,neg⟩) with unit|⟨rank,_⟩
  · apply elliptic_law_simply_laced_path F hv ell path
    intro i j h
    rw [unit i h.1 j h.2.1 h.2.2]; norm_num
  · exact elliptic_law_rank_le_two F hv ell (eq_bot_iff.mpr fun x hx => ell x hx.1 (sub_eq_zero.mp hx.2)) rank.le

theorem branchlaw_path [Fintype ι] (F : DiagramData α) (path : IsPathDiagram α F.D)
    {y : Module.End ℝ V} {r : ℕ} (hr : r ∈ values α F.D F.J y) :
    2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) + (F.J.card : ℤ) - F.K.card - correction F y := by
  classical
  obtain ⟨L,t,hn,hr⟩ := hr
  apply branchlaw_from_normal_factors F hn hr
  intro C comp w hw act
  let G := componentDiagram F hn.1 comp
  have sub : C ⊆ F.D := (comp_subset comp).trans hn.1
  apply elliptic_law_path G hw (normal_factor_elliptic F hn comp act)
  obtain ⟨tree,bound,uniq⟩ := finite_diagram_tree G
  apply (tree_path_or_triod C G.connected tree bound uniq).resolve_right
  rintro ⟨b,A,branch,_⟩
  have mem : b ∈ branchNodes α C := by rw [branch]; simp
  obtain ⟨hb,deg⟩ := Finset.mem_filter.mp mem
  have inc : neighborsIn α C b ⊆ neighborsIn α F.D b := Finset.filter_subset_filter _ sub
  have le := (Finset.card_le_card inc).trans (degree_le_two_of_path path b (sub hb))
  change (neighborsIn α C b).card=3 at deg
  omega

private def oddCorrectionComponent (F : DiagramData α) (v : Module.End ℝ V) : Prop :=
  ∃ C : Finset V, IsComp id (simpleRays (correctionRoots α F.D v)) (C : Set V) ∧ hasOddBranch id C

private theorem no_component_correction (F : DiagramData α) (v : Module.End ℝ V)
    (h : ¬ oddCorrectionComponent F v) : correction F v=0 := by
  classical
  rw [correction_as_test]
  apply if_neg
  rintro ⟨C,b,m,br,arms,_⟩
  exact h ⟨C,m,b,br,arms⟩

private theorem roots_of_central_product (F : DiagramData α) {z v : Module.End ℝ V}
    (act : ∀ x ∈ parSpan α F.D, z x = -x) (hv : InW α (F.D : Set ι) v) :
    correctionRoots α F.D (z*v) = correctionRoots α F.D v := by
  have pos : fixedWithin α F.D (z*v)=fixedWithin α F.D (-v) := by
    ext x
    change (_ ∧ z (v x)-x=0) ↔ (_ ∧ -(v x)-x=0)
    exact and_congr_right fun m => by rw [act _ (preserves_parSpan hv m)]
  have neg : fixedWithin α F.D (-(z*v))=fixedWithin α F.D v := by
    ext x
    change (_ ∧ -(z (v x))-x=0) ↔ (_ ∧ v x-x=0)
    exact and_congr_right fun m => by rw [act _ (preserves_parSpan hv m),neg_neg]
  unfold correctionRoots
  rw [pos,neg,sup_comm]

theorem elliptic_law_central_without_odd_component [Fintype ι] (F : DiagramData α)
    {v : Module.End ℝ V} (hv : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v)
    (central : HasNegOneIn α F.D) (none : ¬ oddCorrectionComponent F v) :
    2 * (nMax α F.D (F.J : Set ι) v : ℤ) = fixDim α F.D (-v) + (F.J.card : ℤ) -
      F.K.card - correction F v := by
  classical
  obtain ⟨z,hz,act⟩ := central
  have next : ¬ oddCorrectionComponent F (z*v) := by
    unfold oddCorrectionComponent
    rw [roots_of_central_product F act hv]
    exact none
  rw [central_elliptic_count F hz act hv ell,no_component_correction F v none,
    no_component_correction F (z*v) next,no_component_correction (swapDiagram F) (z*v) next,ite_self]

namespace OppositionCount.SpectralBalance

open L65C31 LSC31U

open scoped RealInnerProductSpace

open Classical

section ListHelpers

private lemma get_append_left {α_t : Type} :
    ∀ (l₁ l₂ : List α_t) (k : ℕ) (hk1 : k < l₁.length) (hk : k < (l₁ ++ l₂).length),
      (l₁ ++ l₂)[k]'hk = l₁[k]'hk1
  | [], _, _, hk1, _ => by simp at hk1
  | _ :: _, _, 0, _, _ => rfl
  | _ :: t, l₂, k + 1, hk1, hk =>
      get_append_left t l₂ k (by simp at hk1; omega) (by simp at hk ⊢; omega)

private lemma get_take_eq {α_t : Type} :
    ∀ (l : List α_t) (n k : ℕ) (hk : k < (l.take n).length) (hkl : k < l.length),
      (l.take n)[k]'hk = l[k]'hkl
  | [], _, _, hk, _ => by simp at hk
  | _ :: _, 0, _, hk, _ => by simp at hk
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: t, n + 1, k + 1, hk, hkl =>
      get_take_eq t n k (by simp at hk ⊢; exact hk) (by simp at hkl; omega)

private lemma getLast?_eq_last_elem {α_t : Type} :
    ∀ (l : List α_t) (hlen : 0 < l.length),
      l.getLast? = some (l[l.length - 1]'(by omega))
  | [], hlen => by simp at hlen
  | [a], _ => rfl
  | _ :: b :: t, _ => by
      have ih := getLast?_eq_last_elem (b :: t) (by simp)
      simpa using ih

private def MyChain {α_t : Type} (R : α_t → α_t → Prop) (l : List α_t) : Prop :=
  ∀ (k : ℕ) (hk : k + 1 < l.length), R (l[k]'(by omega)) (l[k + 1]'hk)

private lemma myChain_prefix {α_t : Type} {R : α_t → α_t → Prop} (l₁ l₂ : List α_t)
    (h : MyChain R (l₁ ++ l₂)) : MyChain R l₁ := by
  intro k hk
  have hk_tot : k + 1 < (l₁ ++ l₂).length := by rw [List.length_append]; omega
  have h1 := get_append_left l₁ l₂ k (by omega) (by omega)
  have h2 := get_append_left l₁ l₂ (k + 1) hk hk_tot
  rw [← h1, ← h2]
  exact h k hk_tot

private lemma myChain_reverse {α_t : Type} {R : α_t → α_t → Prop} (hsym : ∀ x y, R x y → R y x)
    (l : List α_t) (h : MyChain R l) : MyChain R l.reverse := by
  intro k hk
  simp only [List.length_reverse] at hk
  have g1 : l.reverse[k]'(by simp; omega) = l[l.length - 1 - k]'(by omega) := List.getElem_reverse (by simp; omega)
  have g2 : l.reverse[k + 1]'(by simp; omega) = l[l.length - 1 - (k + 1)]'(by omega) := List.getElem_reverse (by simp; omega)
  rw [g1, g2]
  have hstep := h (l.length - 1 - (k + 1)) (by omega)
  have hidx : l.length - 1 - (k + 1) + 1 = l.length - 1 - k := by omega
  apply hsym
  simpa [hidx] using hstep

private lemma nodup_getElem_inj {α_t : Type} {l : List α_t} (hnd : l.Nodup) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (heq : l[i]'hi = l[j]'hj) : i = j := by
  have h := (l.nodup_iff_injective_get.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
  exact congr_arg Fin.val h

end ListHelpers

section QuadAndTrees

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma inner_self_eq_one (α : ι → V) (hunit : ∀ i, ‖α i‖ = 1) (i : ι) :
    ⟪α i, α i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hunit i, one_pow]

private lemma inner_nonpos_of_ne (α : ι → V) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {i j : ι} (hij : i ≠ j) : ⟪α i, α j⟫ ≤ 0 := by
  obtain ⟨m, hm, hcos⟩ := hang i j hij
  rw [hcos, hunit i, hunit j, mul_one, neg_mul, one_mul, Left.neg_nonpos_iff]
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · have h0 : (0 : ℝ) ≤ Real.pi / m := div_nonneg Real.pi_pos.le (Nat.cast_nonneg m)
    linarith [Real.pi_pos]
  · have hm_pos : (0 : ℝ) < m := by positivity
    have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_div_iff₀ hm_pos two_pos]
    nlinarith [Real.pi_pos]

private lemma edge_cases_of_adj (α : ι → V) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {i j : ι} (hadj : (diagram α).Adj i j) :
    2 * ⟪α i, α j⟫ = -1 ∨ 2 * ⟪α i, α j⟫ ≤ -Real.sqrt 2 := by
  obtain ⟨hij, hne0⟩ := hadj
  obtain ⟨m, hm, hcos⟩ := hang i j hij
  rw [hunit i, hunit j, mul_one, neg_mul, one_mul] at hcos
  rcases eq_or_lt_of_le hm with rfl | hm2
  · exfalso; apply hne0
    rw [hcos]; simp [Real.cos_pi_div_two]
  · have hm3 : 3 ≤ m := Nat.succ_le_of_lt hm2
    rcases eq_or_lt_of_le hm3 with rfl | hm3_lt
    · left; rw [hcos]; push_cast; rw [Real.cos_pi_div_three]; ring
    · right
      have hm4 : 4 ≤ m := Nat.succ_le_of_lt hm3_lt
      have hm_pos : (0 : ℝ) < m := by positivity
      have h4m : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      have hle : Real.pi / m ≤ Real.pi / 4 := by
        rw [div_le_div_iff₀ hm_pos (by positivity)]
        nlinarith [Real.pi_pos]
      have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / m) := by
        apply Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le (Nat.cast_nonneg m))
          (by nlinarith [Real.pi_pos]) hle
      rw [Real.cos_pi_div_four] at hcos_le
      rw [hcos]
      linarith

private lemma two_inner_le_neg_one_of_adj (α : ι → V) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    {i j : ι} (hadj : (diagram α).Adj i j) :
    2 * ⟪α i, α j⟫ ≤ -1 := by
  rcases edge_cases_of_adj α hunit hang hadj with h1 | h2
  · linarith
  · have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith

private lemma quad_pos (α : ι → V) (hli : LinearIndependent ℝ α)
    (S : Finset ι) (x : ι → ℝ) (hne : ∃ i ∈ S, x i ≠ 0) :
    0 < ∑ i ∈ S, ∑ j ∈ S, x i * x j * (2 * ⟪α i, α j⟫) := by
  have heq : (∑ i ∈ S, ∑ j ∈ S, x i * x j * (2 * ⟪α i, α j⟫)) =
      2 * ⟪∑ i ∈ S, x i • α i, ∑ j ∈ S, x j • α j⟫ := by
    symm
    rw [sum_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [heq, real_inner_self_eq_norm_sq]
  have hv_ne : ∑ i ∈ S, x i • α i ≠ 0 := by
    intro h0
    obtain ⟨i₀, hi₀S, hxi₀⟩ := hne
    have hsum : ∑ i : ι, (if i ∈ S then x i else 0) • α i = 0 := by
      simpa [Finset.sum_ite_mem, Finset.univ_inter] using h0
    have hall := Fintype.linearIndependent_iff.mp hli (fun i => if i ∈ S then x i else 0) hsum i₀
    simp [hi₀S] at hall
    exact hxi₀ hall
  have hnorm : 0 < ‖∑ i ∈ S, x i • α i‖ := norm_pos_iff.mpr hv_ne
  positivity

private lemma quad_le_diag_add_edges (α : ι → V) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (S : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (E : Finset (ι × ι)) (hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2) :
    (∑ i ∈ S, ∑ j ∈ S, x i * x j * (2 * ⟪α i, α j⟫)) ≤
      (∑ i ∈ S, 2 * (x i) ^ 2) + ∑ p ∈ E, x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) := by
  rw [← Finset.sum_product']
  let diag : Finset (ι × ι) := S.image (fun i => (i, i))
  have hdiag_sub : diag ⊆ S ×ˢ S := by
    intro p hp; simp only [diag, Finset.mem_image] at hp
    obtain ⟨i, hi, rfl⟩ := hp; exact Finset.mem_product.mpr ⟨hi, hi⟩
  have hE_sub : E ⊆ S ×ˢ S := fun p hp => Finset.mem_product.mpr ⟨(hE p hp).1, (hE p hp).2.1⟩
  have hdisj : Disjoint diag E := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [diag, Finset.mem_image] at hp1
    obtain ⟨i, _, rfl⟩ := hp1
    exact (hE (i, i) hp2).2.2 rfl
  have hdiag_sum : ∑ p ∈ diag, x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) = ∑ i ∈ S, 2 * (x i) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).1)]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_self_eq_one α hunit i]; ring
  rw [← hdiag_sum, ← Finset.sum_union hdisj]
  have hsub_tot : diag ∪ E ⊆ S ×ˢ S := Finset.union_subset hdiag_sub hE_sub
  have hdisj_rem : Disjoint (diag ∪ E) ((S ×ˢ S) \ (diag ∪ E)) := Finset.disjoint_sdiff
  rw [← Finset.union_sdiff_of_subset hsub_tot, Finset.sum_union hdisj_rem]
  have hrem_nonpos : ∑ p ∈ (S ×ˢ S) \ (diag ∪ E), x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := by
      intro heq; apply hp.2; apply Finset.mem_union_left
      simp only [diag, Finset.mem_image]
      exact ⟨p.1, hp.1.1, Prod.ext rfl heq⟩
    have h1 := hx p.1 hp.1.1
    have h2 := hx p.2 hp.1.2
    have h3 := inner_nonpos_of_ne α hunit hang hne
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h1 h2) (by linarith)
  linarith

/-- No simple cycle of length ≥ 3 in `diagram α`. -/
private lemma no_cycle (α : ι → V) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (l : List ι) (hnodup : l.Nodup) (hlen : 3 ≤ l.length)
    (hchain : ∀ k : Fin l.length, (diagram α).Adj (l[k.val]'k.isLt) (l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)))) :
    False := by
  let S := l.toFinset
  let x : ι → ℝ := fun i => if i ∈ S then 1 else 0
  have h0_mem : l[0]'(by omega) ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hpos := quad_pos α hli S x ⟨l[0]'(by omega), h0_mem, by simp [x, h0_mem]⟩
  let f1 : Fin l.length → ι × ι := fun k => (l[k.val]'k.isLt, l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)))
  let f2 : Fin l.length → ι × ι := fun k => (l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)), l[k.val]'k.isLt)
  let E1 : Finset (ι × ι) := Finset.univ.image f1
  let E2 : Finset (ι × ι) := Finset.univ.image f2
  have hinj1 : Function.Injective f1 := fun a b hab =>
    Fin.ext (nodup_getElem_inj hnodup a.isLt b.isLt (Prod.ext_iff.mp hab).1)
  have hinj2 : Function.Injective f2 := fun a b hab =>
    Fin.ext (nodup_getElem_inj hnodup a.isLt b.isLt (Prod.ext_iff.mp hab).2)
  have hdisj12 : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [E1, E2, Finset.mem_image, Finset.mem_univ, true_and] at hp1 hp2
    obtain ⟨a, rfl⟩ := hp1
    obtain ⟨b, hb⟩ := hp2
    have ha_eq : b.val = (a.val + 1) % l.length :=
      nodup_getElem_inj hnodup b.isLt (Nat.mod_lt _ (by omega)) (Prod.ext_iff.mp hb).2
    have hb_eq : (b.val + 1) % l.length = a.val :=
      nodup_getElem_inj hnodup (Nat.mod_lt _ (by omega)) a.isLt (Prod.ext_iff.mp hb).1
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    by_cases h1 : a.val + 1 < l.length
    · rw [Nat.mod_eq_of_lt h1] at ha_eq
      by_cases h2 : b.val + 1 < l.length
      · rw [Nat.mod_eq_of_lt h2] at hb_eq; omega
      · have h2' : b.val + 1 = l.length := by omega
        rw [h2', Nat.mod_self] at hb_eq; omega
    · have h1' : a.val + 1 = l.length := by omega
      rw [h1', Nat.mod_self] at ha_eq
      rw [ha_eq, zero_add, Nat.mod_eq_of_lt (by omega)] at hb_eq
      omega
  let E := E1 ∪ E2
  have hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
      exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _), (hchain a).1⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp2
      exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _), (hchain a).1.symm⟩
  have hle := quad_le_diag_add_edges α hunit hang S x (fun i _ => by dsimp [x]; split_ifs <;> norm_num) E hE
  have hScard : S.card = l.length := List.toFinset_card_of_nodup hnodup
  have hdiag : (∑ i ∈ S, 2 * (x i) ^ 2) = 2 * (l.length : ℝ) := by
    have : (∑ i ∈ S, 2 * (x i) ^ 2) = ∑ _i ∈ S, (2 : ℝ) := by
      apply Finset.sum_congr rfl; intro i hi; simp [x, hi]
    rw [this, Finset.sum_const, hScard, nsmul_eq_mul]; ring
  have hE1_sum : ∑ p ∈ E1, x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) ≤ -(l.length : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj1 h)]
    calc ∑ a : Fin l.length, x (f1 a).1 * x (f1 a).2 * (2 * ⟪α (f1 a).1, α (f1 a).2⟫)
      _ ≤ ∑ _a : Fin l.length, (-1 : ℝ) := by
          apply Finset.sum_le_sum; intro a _
          have m1 : (f1 a).1 ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
          have m2 : (f1 a).2 ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
          have h1 : x (f1 a).1 = 1 := by simp [x, m1]
          have h2 : x (f1 a).2 = 1 := by simp [x, m2]
          rw [h1, h2, one_mul, one_mul]
          exact two_inner_le_neg_one_of_adj α hunit hang (hchain a)
      _ = -(l.length : ℝ) := by simp
  have hE2_sum : ∑ p ∈ E2, x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) ≤ -(l.length : ℝ) := by
    rw [Finset.sum_image (fun a _ b _ h => hinj2 h)]
    calc ∑ a : Fin l.length, x (f2 a).1 * x (f2 a).2 * (2 * ⟪α (f2 a).1, α (f2 a).2⟫)
      _ ≤ ∑ _a : Fin l.length, (-1 : ℝ) := by
          apply Finset.sum_le_sum; intro a _
          have m1 : (f2 a).1 ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
          have m2 : (f2 a).2 ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
          have h1 : x (f2 a).1 = 1 := by simp [x, m1]
          have h2 : x (f2 a).2 = 1 := by simp [x, m2]
          rw [h1, h2, one_mul, one_mul]
          exact two_inner_le_neg_one_of_adj α hunit hang (hchain a).symm
      _ = -(l.length : ℝ) := by simp
  rw [hdiag, Finset.sum_union hdisj12] at hle
  linarith

/-- Every vertex has degree at most 3 in `C'`. -/
private lemma degree_le_three (α : ι → V) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (C' : Finset ι) (v : ι) :
    (C'.filter (fun k => (diagram α).Adj v k)).card ≤ 3 := by
  by_contra hgt
  have hgt4 : 4 ≤ (C'.filter (fun k => (diagram α).Adj v k)).card := by omega
  obtain ⟨N4, hN4_sub, hN4_card⟩ := Finset.exists_subset_card_eq hgt4
  have hv_not_N4 : v ∉ N4 := by
    intro hmem
    exact ((Finset.mem_filter.mp (hN4_sub hmem)).2).ne rfl
  let S := insert v N4
  let x : ι → ℝ := fun i => if i = v then 2 else if i ∈ N4 then 1 else 0
  have hpos := quad_pos α hli S x ⟨v, Finset.mem_insert_self v N4, by simp [x]⟩
  let E1 := N4.image (fun u => (v, u))
  let E2 := N4.image (fun u => (u, v))
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨u1, hu1, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨u2, _, heq⟩ := Finset.mem_image.mp hp2
    have hv_eq : v = u1 := (Prod.ext_iff.mp heq).2
    exact hv_not_N4 (hv_eq ▸ hu1)
  let E := E1 ∪ E2
  have hE : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp1
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, (Finset.mem_filter.mp (hN4_sub hu)).2.1⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp2
      exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, (Finset.mem_filter.mp (hN4_sub hu)).2.1.symm⟩
  have hle := quad_le_diag_add_edges α hunit hang S x
    (fun i _ => by dsimp [x]; split_ifs <;> norm_num) E hE
  have hdiag : (∑ i ∈ S, 2 * (x i) ^ 2) = 16 := by
    rw [Finset.sum_insert hv_not_N4]
    have hvx : 2 * (x v) ^ 2 = 8 := by simp [x]; ring
    have hN4x : ∑ i ∈ N4, 2 * (x i) ^ 2 = 8 := by
      have : ∑ i ∈ N4, 2 * (x i) ^ 2 = ∑ _i ∈ N4, (2 : ℝ) := by
        apply Finset.sum_congr rfl; intro i hi
        have hne : i ≠ v := fun h => hv_not_N4 (h ▸ hi)
        simp [x, hne, hi]
      rw [this, Finset.sum_const, hN4_card]; norm_num
    linarith
  have hE1 : ∑ p ∈ E1, x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) ≤ -8 := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).2)]
    calc ∑ u ∈ N4, x v * x u * (2 * ⟪α v, α u⟫)
      _ ≤ ∑ _u ∈ N4, (-2 : ℝ) := by
          apply Finset.sum_le_sum; intro u hu
          have hne : u ≠ v := fun h => hv_not_N4 (h ▸ hu)
          have hxv : x v = 2 := by simp [x]
          have hxu : x u = 1 := by simp [x, hne, hu]
          have hadj := (Finset.mem_filter.mp (hN4_sub hu)).2
          have := two_inner_le_neg_one_of_adj α hunit hang hadj
          rw [hxv, hxu]; linarith
      _ = -8 := by rw [Finset.sum_const, hN4_card]; norm_num
  have hE2 : ∑ p ∈ E2, x p.1 * x p.2 * (2 * ⟪α p.1, α p.2⟫) ≤ -8 := by
    rw [Finset.sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).1)]
    calc ∑ u ∈ N4, x u * x v * (2 * ⟪α u, α v⟫)
      _ ≤ ∑ _u ∈ N4, (-2 : ℝ) := by
          apply Finset.sum_le_sum; intro u hu
          have hne : u ≠ v := fun h => hv_not_N4 (h ▸ hu)
          have hxv : x v = 2 := by simp [x]
          have hxu : x u = 1 := by simp [x, hne, hu]
          have hadj := ((Finset.mem_filter.mp (hN4_sub hu)).2).symm
          have := two_inner_le_neg_one_of_adj α hunit hang hadj
          rw [hxv, hxu]; linarith
      _ = -8 := by rw [Finset.sum_const, hN4_card]; norm_num
  rw [hdiag, Finset.sum_union hdisj] at hle
  linarith

private lemma exists_simple_path (α : ι → V) (S : Set ι) {u w : ι} (hu : u ∈ S)
    (hconn : Relation.ReflTransGen (AdjIn α S) u w) :
    ∃ p : List ι, 0 < p.length ∧ p.Nodup ∧ p.head? = some u ∧ p.getLast? = some w ∧
      (∀ x ∈ p, x ∈ S) ∧ MyChain (diagram α).Adj p := by
  induction hconn with
  | refl =>
    exact ⟨[u], by simp, List.nodup_singleton u, rfl, rfl,
      fun x hx => by simp at hx; subst hx; exact hu, fun k hk => by simp at hk⟩
  | @tail y z _ hyz ih =>
    obtain ⟨p, hp_pos, hp_nd, hp_hd, hp_lt, hp_mem, hp_ch⟩ := ih
    by_cases hz : z ∈ p
    · obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hz
      refine ⟨s ++ [z], by simp, ?_, ?_, by simp, ?_, ?_⟩
      · have hsub : (s ++ [z]).Sublist (s ++ z :: t) := by
          rw [show s ++ z :: t = (s ++ [z]) ++ t by simp]
          exact List.sublist_append_left (s ++ [z]) t
        exact hp_nd.sublist hsub
      · cases s with
        | nil => simpa using hp_hd
        | cons a s' => simpa using hp_hd
      · intro x hx
        apply hp_mem x
        rcases List.mem_append.mp hx with hxs | hxz
        · exact List.mem_append_left _ hxs
        · simp at hxz; subst hxz; exact List.mem_append_right _ List.mem_cons_self
      · rw [show s ++ z :: t = (s ++ [z]) ++ t by simp] at hp_ch
        exact myChain_prefix (s ++ [z]) t hp_ch
    · refine ⟨p ++ [z], by simp, ?_, ?_, by simp, ?_, ?_⟩
      · rw [List.nodup_append]
        exact ⟨hp_nd, List.nodup_singleton z, fun x hxp y hxz hxy => by
          simp at hxz; subst hxz; subst hxy; exact hz hxp⟩
      · cases p with
        | nil => simp at hp_pos
        | cons a p' => simpa using hp_hd
      · intro x hx
        rcases List.mem_append.mp hx with hxp | hxz
        · exact hp_mem x hxp
        · simp at hxz; subst hxz; exact hyz.2.1
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hk_lt : k + 1 < p.length
        · rw [get_append_left p [z] k (by omega) (by simp; omega),
              get_append_left p [z] (k + 1) hk_lt (by simp; omega)]
          exact hp_ch k hk_lt
        · have hk_eq : k + 1 = p.length := by omega
          have h1 : (p ++ [z])[k]'(by simp; omega) = y := by
            rw [get_append_left p [z] k (by omega) (by simp; omega)]
            have hlast := getLast?_eq_last_elem p hp_pos
            rw [hp_lt] at hlast
            have := Option.some.inj hlast.symm
            simpa [show p.length - 1 = k by omega] using this
          have h2 : (p ++ [z])[k + 1]'(by simp; omega) = z := by
            simpa [hk_eq] using get_append_singleton_last p z (by simp)
          rw [h1, h2]
          exact hyz.2.2

private lemma head_not_adj_far (α : ι → V) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (p : List ι) (hnd : p.Nodup) (hch : MyChain (diagram α).Adj p)
    (q : ℕ) (hq2 : 2 ≤ q) (hq_lt : q < p.length) :
    ¬ (diagram α).Adj (p[0]'(by omega)) (p[q]'hq_lt) := by
  intro hadj
  let l := p.take (q + 1)
  have hlen : l.length = q + 1 := List.length_take_of_le (by omega)
  apply no_cycle α hli hunit hang l hnd.take (by omega)
  intro k
  by_cases hklast : k.val < q
  · have hmod : (k.val + 1) % l.length = k.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 : l[k.val]'k.isLt = p[k.val]'(by omega) := get_take_eq p (q + 1) k.val k.isLt (by omega)
    have h2 : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = p[k.val + 1]'(by omega) := by
      have hk1_lt : k.val + 1 < l.length := by omega
      have hsub : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[k.val + 1]'hk1_lt := by
        simp only [hmod]
      rw [hsub]
      exact get_take_eq p (q + 1) (k.val + 1) hk1_lt (by omega)
    rw [h1, h2]
    exact hch k.val (by omega)
  · have hk_eq : k.val = q := by have := k.isLt; omega
    have hmod : (k.val + 1) % l.length = 0 := by rw [hk_eq, hlen, Nat.mod_self]
    have h1 : l[k.val]'k.isLt = p[q]'hq_lt := by
      rw [get_take_eq p (q + 1) k.val k.isLt (by omega)]
      simp only [hk_eq]
    have h2 : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) := by
      have h0_lt : 0 < l.length := by omega
      have hsub : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[0]'h0_lt := by
        simp only [hmod]
      rw [hsub]
      exact get_take_eq p (q + 1) 0 h0_lt (by omega)
    rw [h1, h2]
    exact hadj.symm

private lemma exists_two_off_path_nbrs (α : ι → V) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (C' : Finset ι) (p : List ι) (hnd : p.Nodup) (hlen : 2 ≤ p.length)
    (hch : MyChain (diagram α).Adj p)
    (hdeg : 3 ≤ (C'.filter (fun k => (diagram α).Adj (p[0]'(by omega)) k)).card) :
    ∃ n1 n2 : ι, n1 ≠ n2 ∧
      n1 ∈ C' ∧ n1 ∉ p.toFinset ∧ (diagram α).Adj (p[0]'(by omega)) n1 ∧
      n2 ∈ C' ∧ n2 ∉ p.toFinset ∧ (diagram α).Adj (p[0]'(by omega)) n2 := by
  let b := p[0]'(by omega)
  let p1 := p[1]'(by omega)
  let N := C'.filter (fun k => (diagram α).Adj b k)
  have hsub : N \ {p1} ⊆ C' \ p.toFinset := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
    obtain ⟨hxC', hadj⟩ := Finset.mem_filter.mp hx.1
    rw [Finset.mem_sdiff]
    refine ⟨hxC', ?_⟩
    intro hxp
    rw [List.mem_toFinset] at hxp
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hxp
    by_cases hq0 : q = 0
    · subst hq0; exact hadj.ne rfl
    · by_cases hq1 : q = 1
      · subst hq1; exact hx.2 rfl
      · exact head_not_adj_far α hli hunit hang p hnd hch q (by omega) hq hadj
  have hcard : 2 ≤ (N \ {p1}).card := by
    have h1 := Finset.le_card_sdiff {p1} N
    simp only [Finset.card_singleton] at h1
    have h2 : 3 ≤ N.card := hdeg
    omega
  obtain ⟨s2, hs2_sub, hs2_card⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨n1, n2, hn12, rfl⟩ := Finset.card_eq_two.mp hs2_card
  have hn1 := hs2_sub (Finset.mem_insert_self n1 {n2})
  have hn2 := hs2_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self n2))
  have hn1' := hsub hn1
  have hn2' := hsub hn2
  rw [Finset.mem_sdiff] at hn1 hn2 hn1' hn2'
  exact ⟨n1, n2, hn12, hn1'.1, hn1'.2, (Finset.mem_filter.mp hn1.1).2,
    hn2'.1, hn2'.2, (Finset.mem_filter.mp hn2.1).2⟩

/-- At most one vertex of degree ≥ 3 in any connected `C'`. -/
private lemma unique_branch_in (α : ι → V) (hli : LinearIndependent ℝ α) (hunit : ∀ i, ‖α i‖ = 1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (C' : Finset ι) (hconn : Connected α (C' : Set ι)) {b b' : ι}
    (hb : b ∈ C') (hb' : b' ∈ C')
    (hdegb : 3 ≤ (C'.filter (fun k => (diagram α).Adj b k)).card)
    (hdegb' : 3 ≤ (C'.filter (fun k => (diagram α).Adj b' k)).card) :
    b = b' := by
  by_contra hne
  obtain ⟨p, hp_pos, hnd, hhd, hlt, hmem, hch⟩ := exists_simple_path α (C' : Set ι) hb (hconn.2 b hb b' hb')
  have hlen : 2 ≤ p.length := by
    cases p with
    | nil => simp at hp_pos
    | cons x t =>
      cases t with
      | nil =>
        simp at hhd hlt; subst hhd; subst hlt; exact absurd rfl hne
      | cons y t' => simp
  have hp0 : p[0]'(by omega) = b := by
    cases p with
    | nil => simp at hp_pos
    | cons x t => simp at hhd ⊢; exact hhd
  have hplast : p[p.length - 1]'(by omega) = b' := by
    have hlast := getLast?_eq_last_elem p hp_pos
    rw [hlt] at hlast
    exact Option.some.inj hlast.symm
  have hdeg0 : 3 ≤ (C'.filter (fun k => (diagram α).Adj (p[0]'(by omega)) k)).card := by
    simpa [hp0] using hdegb
  obtain ⟨n1, n2, hn12, _, hn1p, hadjn1, _, hn2p, hadjn2⟩ :=
    exists_two_off_path_nbrs α hli hunit hang C' p hnd hlen hch hdeg0
  let pr := p.reverse
  have hnd_r : pr.Nodup := List.nodup_reverse.mpr hnd
  have hlen_r : 2 ≤ pr.length := by simp [pr, hlen]
  have hch_r : MyChain (diagram α).Adj pr := myChain_reverse (fun _ _ h => h.symm) p hch
  have hpr0 : pr[0]'(by omega) = b' := by
    have := List.getElem_reverse (l := p) (i := 0) (by simp; omega)
    simpa [pr, hplast] using this
  have hdegr0 : 3 ≤ (C'.filter (fun k => (diagram α).Adj (pr[0]'(by omega)) k)).card := by
    simpa [hpr0] using hdegb'
  obtain ⟨m1, m2, hm12, _, hm1pr, hadjm1, _, hm2pr, hadjm2⟩ :=
    exists_two_off_path_nbrs α hli hunit hang C' pr hnd_r hlen_r hch_r hdegr0
  rw [hp0] at hadjn1 hadjn2
  rw [hpr0] at hadjm1 hadjm2
  have hm1p : m1 ∉ p.toFinset := by simpa [pr] using hm1pr
  have hm2p : m2 ∉ p.toFinset := by simpa [pr] using hm2pr
  have hno_shared : ∀ z : ι, z ∉ p.toFinset → (diagram α).Adj b z → (diagram α).Adj b' z → False := by
    intro z hzp hbz hb'z
    let l := z :: p
    have hl_nd : l.Nodup := List.nodup_cons.mpr ⟨fun h => hzp (List.mem_toFinset.mpr h), hnd⟩
    have hl_len : 3 ≤ l.length := by simp [l]; omega
    apply no_cycle α hli hunit hang l hl_nd hl_len
    intro k
    by_cases hk0 : k.val = 0
    · have hmod : (k.val + 1) % l.length = 1 := by rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
      have h1 : l[k.val]'k.isLt = z := by simp [hk0, l]
      have h2 : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = b := by
        have hsub : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[1]'(by omega) := by
          simp only [hmod]
        rw [hsub]; simpa [l] using hp0
      rw [h1, h2]; exact hbz.symm
    · by_cases hklast : k.val < p.length
      · have hmod : (k.val + 1) % l.length = k.val + 1 := Nat.mod_eq_of_lt (by simp [l]; omega)
        obtain ⟨kv, hkv⟩ : ∃ kv, k.val = kv + 1 := ⟨k.val - 1, by omega⟩
        have h1 : l[k.val]'k.isLt = p[kv]'(by omega) := by simp [hkv, l]
        have h2 : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = p[kv + 1]'(by omega) := by
          have hsub : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[kv + 1 + 1]'(by simp [l]; omega) := by
            simp only [hmod]
            simp only [hkv]
          rw [hsub]; simp [l]
        rw [h1, h2]
        exact hch kv (by omega)
      · have hk_eq : k.val = p.length := by have := k.isLt; simp [l] at this; omega
        have hmod : (k.val + 1) % l.length = 0 := by simp [hk_eq, l]
        obtain ⟨kv, hkv⟩ : ∃ kv, p.length = kv + 1 := ⟨p.length - 1, by omega⟩
        have h1 : l[k.val]'k.isLt = b' := by
          have : l[k.val]'k.isLt = p[kv]'(by omega) := by simp [hk_eq, hkv, l]
          rw [this]; simpa [hkv] using hplast
        have h2 : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = z := by
          have hsub : l[(k.val + 1) % l.length]'(Nat.mod_lt _ (by omega)) = l[0]'(by omega) := by
            simp only [hmod]
          rw [hsub]; simp [l]
        rw [h1, h2]; exact hb'z
  have hnm11 : n1 ≠ m1 := fun h => hno_shared n1 hn1p hadjn1 (h ▸ hadjm1)
  have hnm12 : n1 ≠ m2 := fun h => hno_shared n1 hn1p hadjn1 (h ▸ hadjm2)
  have hnm21 : n2 ≠ m1 := fun h => hno_shared n2 hn2p hadjn2 (h ▸ hadjm1)
  have hnm22 : n2 ≠ m2 := fun h => hno_shared n2 hn2p hadjn2 (h ▸ hadjm2)
  let L4 : Finset ι := {n1, n2, m1, m2}
  have hdisj_pL : Disjoint p.toFinset L4 := by
    rw [Finset.disjoint_right]
    intro z hz
    simp only [L4, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hL4_card : L4.card = 4 := by
    simp [L4, hn12, hnm11, hnm12, hnm21, hnm22, hm12]
  let S := p.toFinset ∪ L4
  let x : ι → ℝ := fun i => if i ∈ p.toFinset then 2 else if i ∈ L4 then 1 else 0
  have hbp : b ∈ p.toFinset := by rw [← hp0]; exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hb'p : b' ∈ p.toFinset := by rw [← hplast]; exact List.mem_toFinset.mpr (List.getElem_mem _)
  have hpos := quad_pos α hli S x ⟨b, Finset.mem_union_left _ hbp, by dsimp only [x]; rw [if_pos hbp]; norm_num⟩
  set r := p.length - 1
  have hr_len : p.length = r + 1 := by omega
  let fp1 : Fin r → ι × ι := fun k => (p[k.val]'(by have := k.isLt; omega), p[k.val + 1]'(by have := k.isLt; omega))
  let fp2 : Fin r → ι × ι := fun k => (p[k.val + 1]'(by have := k.isLt; omega), p[k.val]'(by have := k.isLt; omega))
  let Ep1 := Finset.univ.image fp1
  let Ep2 := Finset.univ.image fp2
  have hinjp1 : Function.Injective fp1 := fun a c hac =>
    Fin.ext (nodup_getElem_inj hnd (by have := a.isLt; omega) (by have := c.isLt; omega) (Prod.ext_iff.mp hac).1)
  have hinjp2 : Function.Injective fp2 := fun a c hac =>
    Fin.ext (nodup_getElem_inj hnd (by have := a.isLt; omega) (by have := c.isLt; omega) (Prod.ext_iff.mp hac).2)
  have hdisj_Ep : Disjoint Ep1 Ep2 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he1
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp he2
    have ha := a.isLt; have hc_lt := c.isLt
    have h1 := nodup_getElem_inj hnd (by omega) (by omega) (Prod.ext_iff.mp hc).1
    have h2 := nodup_getElem_inj hnd (by omega) (by omega) (Prod.ext_iff.mp hc).2
    omega
  let El : Finset (ι × ι) := {(b, n1), (n1, b), (b, n2), (n2, b), (b', m1), (m1, b'), (b', m2), (m2, b')}
  have hdisj_EpEl : Disjoint (Ep1 ∪ Ep2) El := by
    rw [Finset.disjoint_left]; intro e hep hel
    have hep_in : e.1 ∈ p.toFinset ∧ e.2 ∈ p.toFinset := by
      rcases Finset.mem_union.mp hep with h1 | h2
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨List.mem_toFinset.mpr (List.getElem_mem _), List.mem_toFinset.mpr (List.getElem_mem _)⟩
    simp only [El, Finset.mem_insert, Finset.mem_singleton] at hel
    rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn1p hep_in.2
    · exact hn1p hep_in.1
    · exact hn2p hep_in.2
    · exact hn2p hep_in.1
    · exact hm1p hep_in.2
    · exact hm1p hep_in.1
    · exact hm2p hep_in.2
    · exact hm2p hep_in.1
  let E := (Ep1 ∪ Ep2) ∪ El
  have hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with hep | hel
    · rcases Finset.mem_union.mp hep with h1 | h2
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
        exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)),
               Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)),
               (hch a.val (by have := a.isLt; omega)).1⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)),
               Finset.mem_union_left _ (List.mem_toFinset.mpr (List.getElem_mem _)),
               (hch a.val (by have := a.isLt; omega)).1.symm⟩
    · simp only [El, Finset.mem_insert, Finset.mem_singleton] at hel
      rcases hel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨Finset.mem_union_left _ hbp, Finset.mem_union_right _ (by simp [L4]), hadjn1.1⟩
      · exact ⟨Finset.mem_union_right _ (by simp [L4]), Finset.mem_union_left _ hbp, hadjn1.1.symm⟩
      · exact ⟨Finset.mem_union_left _ hbp, Finset.mem_union_right _ (by simp [L4]), hadjn2.1⟩
      · exact ⟨Finset.mem_union_right _ (by simp [L4]), Finset.mem_union_left _ hbp, hadjn2.1.symm⟩
      · exact ⟨Finset.mem_union_left _ hb'p, Finset.mem_union_right _ (by simp [L4]), hadjm1.1⟩
      · exact ⟨Finset.mem_union_right _ (by simp [L4]), Finset.mem_union_left _ hb'p, hadjm1.1.symm⟩
      · exact ⟨Finset.mem_union_left _ hb'p, Finset.mem_union_right _ (by simp [L4]), hadjm2.1⟩
      · exact ⟨Finset.mem_union_right _ (by simp [L4]), Finset.mem_union_left _ hb'p, hadjm2.1.symm⟩
  have hle := quad_le_diag_add_edges α hunit hang S x
    (fun i _ => by dsimp [x]; split_ifs <;> norm_num) E hE
  have hdiag : (∑ i ∈ S, 2 * (x i) ^ 2) = 8 * (r : ℝ) + 16 := by
    rw [Finset.sum_union hdisj_pL]
    have hp_sum : ∑ i ∈ p.toFinset, 2 * (x i) ^ 2 = 8 * ((r : ℝ) + 1) := by
      have : ∑ i ∈ p.toFinset, 2 * (x i) ^ 2 = ∑ _i ∈ p.toFinset, (8 : ℝ) := by
        apply Finset.sum_congr rfl; intro i hi; dsimp only [x]; rw [if_pos hi]; ring
      rw [this, Finset.sum_const, List.toFinset_card_of_nodup hnd, hr_len, nsmul_eq_mul]
      push_cast; ring
    have hL_sum : ∑ i ∈ L4, 2 * (x i) ^ 2 = 8 := by
      have : ∑ i ∈ L4, 2 * (x i) ^ 2 = ∑ _i ∈ L4, (2 : ℝ) := by
        apply Finset.sum_congr rfl; intro i hi
        have hnotp : i ∉ p.toFinset := Finset.disjoint_right.mp hdisj_pL hi
        dsimp only [x]; rw [if_neg hnotp, if_pos hi]; ring
      rw [this, Finset.sum_const, hL4_card]; norm_num
    linarith
  have hEp1 : ∑ e ∈ Ep1, x e.1 * x e.2 * (2 * ⟪α e.1, α e.2⟫) ≤ -4 * (r : ℝ) := by
    rw [Finset.sum_image (fun a _ c _ h => hinjp1 h)]
    calc ∑ a : Fin r, x (fp1 a).1 * x (fp1 a).2 * (2 * ⟪α (fp1 a).1, α (fp1 a).2⟫)
      _ ≤ ∑ _a : Fin r, (-4 : ℝ) := by
          apply Finset.sum_le_sum; intro a _
          have m1 : (fp1 a).1 ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
          have m2 : (fp1 a).2 ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
          have h1 : x (fp1 a).1 = 2 := by dsimp only [x]; rw [if_pos m1]
          have h2 : x (fp1 a).2 = 2 := by dsimp only [x]; rw [if_pos m2]
          have hadj := hch a.val (by have := a.isLt; omega)
          have := two_inner_le_neg_one_of_adj α hunit hang hadj
          rw [h1, h2]; linarith
      _ = -4 * (r : ℝ) := by simp; ring
  have hEp2 : ∑ e ∈ Ep2, x e.1 * x e.2 * (2 * ⟪α e.1, α e.2⟫) ≤ -4 * (r : ℝ) := by
    rw [Finset.sum_image (fun a _ c _ h => hinjp2 h)]
    calc ∑ a : Fin r, x (fp2 a).1 * x (fp2 a).2 * (2 * ⟪α (fp2 a).1, α (fp2 a).2⟫)
      _ ≤ ∑ _a : Fin r, (-4 : ℝ) := by
          apply Finset.sum_le_sum; intro a _
          have m1 : (fp2 a).1 ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
          have m2 : (fp2 a).2 ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
          have h1 : x (fp2 a).1 = 2 := by dsimp only [x]; rw [if_pos m1]
          have h2 : x (fp2 a).2 = 2 := by dsimp only [x]; rw [if_pos m2]
          have hadj := (hch a.val (by have := a.isLt; omega)).symm
          have := two_inner_le_neg_one_of_adj α hunit hang hadj
          rw [h1, h2]; linarith
      _ = -4 * (r : ℝ) := by simp; ring
  have hEl : ∑ e ∈ El, x e.1 * x e.2 * (2 * ⟪α e.1, α e.2⟫) ≤ -16 := by
    have hxb : x b = 2 := by dsimp only [x]; rw [if_pos hbp]
    have hxb' : x b' = 2 := by dsimp only [x]; rw [if_pos hb'p]
    have hxn1 : x n1 = 1 := by dsimp only [x]; rw [if_neg hn1p, if_pos (by simp [L4])]
    have hxn2 : x n2 = 1 := by dsimp only [x]; rw [if_neg hn2p, if_pos (by simp [L4])]
    have hxm1 : x m1 = 1 := by dsimp only [x]; rw [if_neg hm1p, if_pos (by simp [L4])]
    have hxm2 : x m2 = 1 := by dsimp only [x]; rw [if_neg hm2p, if_pos (by simp [L4])]
    have hbn1_ne : b ≠ n1 := hadjn1.1
    have hbn2_ne : b ≠ n2 := hadjn2.1
    have hb'm1_ne : b' ≠ m1 := hadjm1.1
    have hb'm2_ne : b' ≠ m2 := hadjm2.1
    have hbm1 : b ≠ m1 := fun h => hm1p (h ▸ hbp)
    have hbm2 : b ≠ m2 := fun h => hm2p (h ▸ hbp)
    have hn1b' : n1 ≠ b' := fun h => hn1p (h ▸ hb'p)
    have hn2b' : n2 ≠ b' := fun h => hn2p (h ▸ hb'p)
    have hnodup_El : [(b, n1), (n1, b), (b, n2), (n2, b), (b', m1), (m1, b'), (b', m2), (m2, b')].Nodup := by
      simp [hne, hbn1_ne, hbn1_ne.symm, hbn2_ne, hbn2_ne.symm, hb'm1_ne, hb'm1_ne.symm,
            hb'm2_ne, hb'm2_ne.symm, hn12, hm12, hnm11, hnm12, hnm21, hnm22,
            hbm1, hbm1.symm, hbm2, hbm2.symm, hn1b', hn1b'.symm, hn2b', hn2b'.symm]
    have hEl_eq : El = [(b, n1), (n1, b), (b, n2), (n2, b), (b', m1), (m1, b'), (b', m2), (m2, b')].toFinset := by
      ext e; simp [El]
    rw [hEl_eq, List.sum_toFinset _ hnodup_El]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have i1 := two_inner_le_neg_one_of_adj α hunit hang hadjn1
    have i2 := two_inner_le_neg_one_of_adj α hunit hang hadjn1.symm
    have i3 := two_inner_le_neg_one_of_adj α hunit hang hadjn2
    have i4 := two_inner_le_neg_one_of_adj α hunit hang hadjn2.symm
    have i5 := two_inner_le_neg_one_of_adj α hunit hang hadjm1
    have i6 := two_inner_le_neg_one_of_adj α hunit hang hadjm1.symm
    have i7 := two_inner_le_neg_one_of_adj α hunit hang hadjm2
    have i8 := two_inner_le_neg_one_of_adj α hunit hang hadjm2.symm
    rw [hxb, hxb', hxn1, hxn2, hxm1, hxm2]
    linarith
  rw [hdiag, Finset.sum_union hdisj_EpEl, Finset.sum_union hdisj_Ep] at hle
  linarith

variable {α : ι → V}

private lemma edge_count_bound {C A B : Finset ι} (hC : Connected α (C : Set ι))
    (hcols : AreColourClasses α C A B) :
    C.card ≤ (∑ i ∈ A, (C.filter ((diagram α).Adj i)).card) + 1 := by
  classical
  let G := (diagram α).induce (C : Set ι)
  have hG : G.Connected := by
    obtain ⟨x, hx⟩ := hC.1
    apply G.connected_iff_exists_forall_reachable.mpr
    refine ⟨⟨x, hx⟩, ?_⟩
    rintro ⟨y, hy⟩
    have reach (z : ι) (hr : Relation.ReflTransGen (AdjIn α (C : Set ι)) x z) :
        ∀ hz : z ∈ C, G.Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
      induction hr with
      | refl => intro _; exact SimpleGraph.Reachable.refl _
      | tail _ hadj ih => intro _; exact (ih hadj.1).trans (SimpleGraph.Adj.reachable (G := G) hadj.2.2)
    exact reach y (hC.2 x hx y hy) hy
  let A' := A.subtype (· ∈ C)
  let B' := B.subtype (· ∈ C)
  have hbip : G.IsBipartiteWith (A' : Set C) (B' : Set C) := by
    constructor
    · apply Set.disjoint_left.mpr
      intro i hA hB
      exact Finset.disjoint_left.mp hcols.2.1 (Finset.mem_subtype.mp hA) (Finset.mem_subtype.mp hB)
    · intro i j hij
      have h (k : C) : (k : ι) ∈ A ∨ (k : ι) ∈ B := Finset.mem_union.mp (hcols.1 ▸ k.2)
      change _ ∧ _ ∨ _ ∧ _
      simp only [A', B', Finset.mem_coe, Finset.mem_subtype]
      rcases h i with hi | hi <;> rcases h j with hj | hj
      · exact (hcols.2.2.1 i hi j hj hij).elim
      · exact Or.inl ⟨hi,hj⟩
      · exact Or.inr ⟨hi,hj⟩
      · exact (hcols.2.2.2 i hi j hj hij).elim
  have hd (i : C) : G.degree i = (C.filter ((diagram α).Adj i)).card := by
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_map (s := G.neighborFinset i) (Function.Embedding.subtype (· ∈ C))]
    apply congrArg Finset.card
    ext x
    simp [G, SimpleGraph.mem_neighborFinset, and_comm]
  have hsub : A ⊆ C := hcols.1 ▸ Finset.subset_union_left
  have hmap : A'.map (Function.Embedding.subtype (· ∈ C)) = A := Finset.subtype_map_of_mem hsub
  have hbound := hG.card_vert_le_card_edgeSet_add_one
  change Nat.card C ≤ Nat.card G.edgeSet + 1 at hbound
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
    ← G.edgeFinset_card, ← SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip] at hbound
  simp_rw [hd] at hbound
  calc C.card ≤ (∑ i ∈ A', (C.filter ((diagram α).Adj i.val)).card) + 1 := hbound
    _ = _ := by
      conv_rhs => rw [← hmap, Finset.sum_map]
      rfl

end QuadAndTrees

open SimpleGraph in
private theorem diagram_acyclic {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype I] [DecidableEq I] (β : I → V) (hli : LinearIndependent ℝ β) (hn : ∀ i, ‖β i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪β i, β j⟫ = -(‖β i‖ * ‖β j‖) * Real.cos (Real.pi / m)) : (diagram β).IsAcyclic := by
  intro v w h
  let f := fun i : Fin w.length => w.getVert i.val
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (h.getVert_injOn' (by change i.val ≤ w.length-1; omega)
      (by change j.val ≤ w.length-1; omega) he)
  let l := List.ofFn f
  have hlen : l.length = w.length := by simp [l]
  apply no_cycle β hli hn ha l (List.nodup_ofFn.mpr hf) (hlen ▸ h.three_le_length)
  intro k
  have hk : k.val < w.length := hlen ▸ k.isLt
  have hget (i : ℕ) (hi : i < l.length) : l[i]'hi = w.getVert i := by simp [l,f]
  rw [hget,hget,show (k.val+1)%l.length = (k.val+1)%w.length from congrArg ((k.val+1)%·) hlen]
  by_cases hlt : k.val+1 < w.length
  · rw [Nat.mod_eq_of_lt hlt]; exact w.adj_getVert_succ hk
  · have he : k.val+1 = w.length := by omega
    have hh := w.adj_getVert_succ hk
    rw [he,w.getVert_length] at hh
    simpa [he] using hh

section Graph

open Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

open SimpleGraph in
private theorem fixed_reachable {G : SimpleGraph I} (htree : G.IsAcyclic) (p : Equiv.Perm I)
    (ha : ∀ i j, G.Adj (p i) (p j) ↔ G.Adj i j) (S : Finset I) (hS : ∀ i, p i ∈ S ↔ i ∈ S)
    {b z : I} (hb : p b = b) (hz : p z = z) (hbS : b ∈ S) (hzS : z ∈ S)
    (hc : (G.induce (S : Set I)).Reachable ⟨b,hbS⟩ ⟨z,hzS⟩) :
    Relation.ReflTransGen (fun i j => i ∈ S ∧ p i=i ∧ j ∈ S ∧ p j=j ∧ G.Adj i j) b z := by
  classical
  let H := G.induce (S : Set I)
  let b' : S := ⟨b,hbS⟩
  let z' : S := ⟨z,hzS⟩
  let f : H →g H := ⟨fun i => ⟨p i.val,(hS _).mpr i.property⟩,fun {i j} h => (ha _ _).mpr h⟩
  have hf : Function.Injective f := fun i j h => Subtype.ext (p.injective (congrArg Subtype.val h))
  have hfb : f b'=b' := Subtype.ext hb
  have hfz : f z'=z' := Subtype.ext hz
  obtain ⟨w⟩ := hc
  let u : H.Walk b' z' := w.toPath.val
  have hpath : u.IsPath := w.toPath.property
  let v : H.Walk b' z' := (u.map f).copy hfb hfz
  have hv : v.IsPath := by simpa [v] using hpath.map hf
  have he : v=u := congrArg Subtype.val ((htree.induce _).path_unique (⟨v,hv⟩ : H.Path b' z') ⟨u,hpath⟩)
  have hmap : u.support.map f = u.support := by
    simpa [v] using congrArg SimpleGraph.Walk.support he
  have hpt : ∀ j ∈ u.support, f j = j := by
    have haux (l : List S) (he : l.map f = l) : ∀ j ∈ l, f j = j := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.map_cons,List.cons.injEq] at he
        simpa only [List.forall_mem_cons] using And.intro he.1 (ih he.2)
    exact haux _ hmap
  have hwalk {a c : S} (u' : H.Walk a c) (hp : ∀ j ∈ u'.support, f j=j) :
      Relation.ReflTransGen (fun i j => i ∈ S ∧ p i=i ∧ j ∈ S ∧ p j=j ∧ G.Adj i j) a.val c.val := by
    induction u' with
    | nil => exact .refl
    | @cons a b c h w ih =>
      have htail (j) (hj : j ∈ w.support) := hp j (List.mem_cons_of_mem _ hj)
      apply Relation.ReflTransGen.head _ (ih htail)
      exact ⟨a.property,congrArg Subtype.val (hp a List.mem_cons_self),b.property,
        congrArg Subtype.val (htail b w.start_mem_support),h⟩
  exact hwalk u hpt

private theorem kernel_after_erase (H : Matrix I I ℝ) (S T : Finset I)
    (hsize : S.card < T.card)
    (hsupp : ∀ i, i ∉ S → ∀ j ∈ T, H i j = 0) :
    ∃ x : I → ℝ, x ≠ 0 ∧ H *ᵥ x = 0 ∧ ∀ j, j ∉ T → x j = 0 := by
  classical
  let M := H.submatrix (fun i : S => i.val) (fun j : T => j.val)
  have hdim : Module.finrank ℝ (S → ℝ) < Module.finrank ℝ (T → ℝ) := by simpa using hsize
  obtain ⟨y,hy,hyne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin M) hdim)
  let x (j : I) := if hj : j ∈ T then y ⟨j,hj⟩ else 0
  have hout (j : I) (hj : j ∉ T) : x j = 0 := dif_neg hj
  have hin (j : T) : x j = y j := dif_pos j.property
  refine ⟨x,?_,?_,hout⟩
  · intro hz
    apply hyne
    funext j
    exact (hin j).symm.trans (congrFun hz j.val)
  · ext i
    change ∑ j, H i j * x j = 0
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun j _ hj => by simp [hout j hj])]
    by_cases hi : i ∈ S
    · rw [← T.sum_coe_sort]
      simpa only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, M, Pi.zero_apply, hin]
        using congrFun (show M *ᵥ y = 0 from hy) ⟨i,hi⟩
    · exact Finset.sum_eq_zero (fun j hj => by simp [hsupp i hi j hj])

private theorem even_fixed_set [LinearOrder I] (p : Equiv.Perm I) (hp : Function.Involutive p)
    (S : Finset I) (hS : ∀ i, p i ∈ S ↔ i ∈ S) (he : Even S.card) :
    Even (S.filter (fun i => p i = i)).card := by
  classical
  let U := S.filter (fun i => i < p i)
  let L := S.filter (fun i => p i < i)
  let F := S.filter (fun i => p i = i)
  have hcard : U.card = L.card := by
    apply Finset.card_bij (fun i _ => p i)
    · intro i hi; obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨(hS i).mpr hi,by simpa [hp i] using hl⟩
    · exact fun _ _ _ _ h => p.injective h
    · intro i hi; obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
      exact ⟨p i,Finset.mem_filter.mpr ⟨(hS i).mpr hi,by simpa [hp i] using hl⟩,hp i⟩
  have hu : (F ∪ U) ∪ L = S := by ext i; simp [U,L,F]; grind
  have hd₁ : Disjoint F U := Finset.disjoint_left.mpr (fun i h₁ h₂ => by
    have h := (Finset.mem_filter.mp h₁).2
    have hh := (Finset.mem_filter.mp h₂).2
    change p i=i at h; change i<p i at hh; grind)
  have hd₂ : Disjoint (F ∪ U) L := Finset.disjoint_left.mpr (fun i h₁ h₂ => by
    have hh := (Finset.mem_filter.mp h₂).2
    change p i < i at hh
    rcases Finset.mem_union.mp h₁ with h | h <;> have := (Finset.mem_filter.mp h).2
    · exact hh.ne this
    · exact hh.asymm this)
  have hs := Finset.card_union_of_disjoint hd₂
  rw [hu,Finset.card_union_of_disjoint hd₁,hcard] at hs
  change Even F.card
  rw [Nat.even_iff] at he ⊢
  omega

private theorem propagate_from_star (G : SimpleGraph I) (N : I → Finset I)
    (hN : ∀ i j, j ∈ N i ↔ G.Adj i j) (b : I)
    (hc : ∀ j, Relation.ReflTransGen G.Adj b j)
    (hdeg : ∀ i, i ≠ b → (N i).card ≤ 2)
    (P : I → Prop) (hb : P b) (hstar : ∀ j ∈ N b, P j)
    (hstep : ∀ u i j, P u → P i → u ∈ N i → j ∈ N i → u ≠ j → N i = {u,j} → P j) :
    ∀ j, P j := by
  classical
  intro z
  suffices hall : P z ∧ ∀ j ∈ N z, P j from hall.1
  induction hc z with
  | refl => exact ⟨hb,hstar⟩
  | @tail u i _ hui ih =>
    have hi := ih.2 i ((hN u i).mpr hui)
    refine ⟨hi,?_⟩
    by_cases hib : i = b
    · simpa [hib] using hstar
    intro j hj
    by_cases huj : u = j
    · exact huj ▸ ih.1
    have hu := (hN i u).mpr hui.symm
    have hsub : {u,j} ⊆ N i := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hj)
    exact hstep u i j ih.1 hi hu hj huj (Finset.eq_of_subset_of_card_le hsub
      (by simpa [huj] using hdeg i hib)).symm

private theorem opposition_fixes_vertices (G : SimpleGraph I) (N : I → Finset I)
    (H : Matrix I I ℝ) (hN : ∀ i j, j ∈ N i ↔ G.Adj i j)
    (hentry : ∀ i j, H i j ≠ 0 ↔ G.Adj i j)
    (b : I) (hdeg : (N b).card = 3) (hother : ∀ i, i ≠ b → (N i).card ≤ 2)
    (hc : ∀ j, Relation.ReflTransGen G.Adj b j)
    (S T : Finset I) (hsize : S.card+2 ≤ T.card) (hbS : b ∉ T)
    (hnb : ∀ i ∈ N b, i ∈ T)
    (hside : ∀ i, i ∉ S → ∀ j ∈ T, H i j = 0)
    (p : Equiv.Perm I) (t : ℝ) (haut : ∀ i j, H (p i) (p j) = H i j)
    (hker : ∀ x, H *ᵥ x = 0 → ∀ i, x i = t * x (p i)) :
    ∀ i, p i = i := by
  classical
  have ha (i j : I) : G.Adj (p i) (p j) ↔ G.Adj i j := by
    rw [← hentry, ← hentry, haut]
  have hmap (i : I) : (N i).map p.toEmbedding = N (p i) := by
    ext j
    obtain ⟨k,rfl⟩ := p.surjective j
    simp [hN, ha]
  have hpb : p b = b := by
    by_contra h
    have hh := hother _ h
    rw [← hmap, Finset.card_map, hdeg] at hh
    omega
  have hfix (j : I) (hj : j ∈ N b) : p j = j := by
    by_contra hmove
    have hmoved : p j ∈ N b := (hN _ _).mpr (by simpa [hpb] using (ha b j).mpr ((hN _ _).mp hj))
    have hT := hnb j hj
    have hpair : S.card < (T.erase (p j)).card := by
      rw [Finset.card_erase_of_mem (hnb _ hmoved)]; omega
    obtain ⟨x,hx,hHx,hout⟩ := kernel_after_erase H S (T.erase (p j)) hpair
      (fun i hi k hk => hside i hi k (Finset.mem_of_mem_erase hk))
    have hz₂ : x (p j) = 0 := hout _ (Finset.notMem_erase _ _)
    have hz₁ : x j = 0 := by rw [hker x hHx j,hz₂,mul_zero]
    have hsum (i : I) : ∑ l ∈ N i, H i l * x l = 0 := by
      have hh := congrFun hHx i
      change ∑ l, H i l * x l = 0 at hh
      rw [Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => by
        have hz : H i l = 0 := by by_contra h; exact hl ((hN i l).mpr ((hentry i l).mp h))
        simp [hz])]
      exact hh
    have star (k : I) (hk : k ∈ N b) : x k = 0 := by
      by_cases hjk : j = k
      · exact hjk ▸ hz₁
      by_cases hpk : p j = k
      · exact hpk ▸ hz₂
      have hsub : {j,p j,k} ⊆ N b := Finset.insert_subset hj (Finset.insert_subset hmoved (Finset.singleton_subset_iff.mpr hk))
      have he := Finset.eq_of_subset_of_card_le hsub (by simp [hdeg,Ne.symm hmove,hjk,hpk])
      have h := hsum b
      rw [← he] at h
      simpa [Ne.symm hmove,hjk,hpk,hz₁,hz₂, (hentry b k).mpr ((hN _ _).mp hk)] using h
    apply hx
    funext i
    apply propagate_from_star G N hN b hc hother (fun z => x z = 0)
      (hout _ (fun h => hbS (Finset.mem_of_mem_erase h))) star (fun u c k hu _ _ hk hne he => ?_) i
    have h := hsum c
    rw [he] at h
    simpa [hne,hu,(hentry c k).mpr ((hN _ _).mp hk)] using h
  apply propagate_from_star G N hN b hc hother (fun i => p i = i) hpb hfix
  intro u i j hu hi _ hj hne he
  have hpj : p j ∈ N i := by
    apply (hN _ _).mpr
    simpa [hi] using (ha i j).mpr ((hN _ _).mp hj)
  rw [he,Finset.mem_insert,Finset.mem_singleton] at hpj
  exact hpj.resolve_left (fun h => hne (p.injective (hu.trans h.symm)))

end Graph

end OppositionCount.SpectralBalance

namespace OppositionCount.PerpendicularCount

namespace FLK

open Matrix

private abbrev Vec (n : ℕ) := Fin n → ℝ

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def form {n : ℕ} (B : Mat n) (x y : Vec n) : ℝ := x ⬝ᵥ (B *ᵥ y)

private def root {n : ℕ} (j : Fin n) : Vec n := Pi.single j 1

private def IsFinCox {n : ℕ} (B : Mat n) : Prop :=
  B.PosDef ∧ ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧ B i j = -Real.sqrt (B i i * B j j) * Real.cos (Real.pi / m) ∧
    (m % 2 = 1 → B i i = B j j)

private def IsFinIrr {n : ℕ} (B : Mat n) : Prop :=
  IsFinCox B ∧ 0 < n ∧ ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∃ i ∈ S, ∃ j ∉ S, B i j ≠ 0

private noncomputable def refl {n : ℕ} (B : Mat n) (r : Vec n) : Mat n :=
  1 - (2 / form B r r) • vecMulVec r (B *ᵥ r)

private noncomputable def sref {n : ℕ} (B : Mat n) (i : Fin n) : Mat n := refl B (root i)

private def InW {n : ℕ} (B : Mat n) (g : Mat n) : Prop := ∃ l : List (Fin n), g = (l.map (sref B)).prod

private def InWL {n : ℕ} (B : Mat n) (L : Finset (Fin n)) (g : Mat n) : Prop :=
  ∃ l : List (Fin n), (∀ i ∈ l, i ∈ L) ∧ g = (l.map (sref B)).prod

private def IsRoot {n : ℕ} (B : Mat n) (r : Vec n) : Prop := ∃ (g : Mat n) (i : Fin n), InW B g ∧ r = g *ᵥ root i

private def IsPosRoot {n : ℕ} (B : Mat n) (r : Vec n) : Prop := IsRoot B r ∧ ∀ i, 0 ≤ r i

private def VL {n : ℕ} (L : Finset (Fin n)) : Submodule ℝ (Vec n) := Submodule.span ℝ (root '' (L : Set (Fin n)))

private def Fix {n : ℕ} (g : Mat n) : Submodule ℝ (Vec n) := LinearMap.ker (Matrix.toLin' (g - 1))

private def Neg {n : ℕ} (g : Mat n) : Submodule ℝ (Vec n) := LinearMap.ker (Matrix.toLin' (g + 1))

private noncomputable def lT {n : ℕ} (g : Mat n) : ℕ := (1 - g).rank

private def IsBip {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) : Prop :=
  (∀ j, χ j = 0 ∨ χ j = 1) ∧ ∀ i j, i ≠ j → B i j ≠ 0 → χ i ≠ χ j

private noncomputable def colProdL {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) (e : ℤ) (L : Finset (Fin n)) : Mat n :=
  1 - ∑ j, if χ j = e ∧ j ∈ L then (2 / B j j) • vecMulVec (root j) (B *ᵥ root j) else 0

private noncomputable def colProd {n : ℕ} (B : Mat n) (χ : Fin n → ℤ) (e : ℤ) : Mat n := colProdL B χ e Finset.univ

end FLK

namespace FLKAux

open Matrix

variable {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}

private theorem mem_fix {g : FLK.Mat n} {x : FLK.Vec n} :
    x ∈ FLK.Fix g ↔ g *ᵥ x = x := by
  simp [FLK.Fix, Matrix.toLin'_apply, sub_eq_zero]

private theorem mem_neg {g : FLK.Mat n} {x : FLK.Vec n} :
    x ∈ FLK.Neg g ↔ g *ᵥ x = -x := by
  simp [FLK.Neg, Matrix.toLin'_apply, eq_neg_iff_add_eq_zero]

private def colourNodes (χ : Fin n → ℤ) (e : ℤ) := Finset.univ.filter fun i => χ i = e

private noncomputable def correction (B : FLK.Mat n) (i : Fin n) : FLK.Mat n :=
  (2 / B i i) • vecMulVec (FLK.root i) (B *ᵥ FLK.root i)

private theorem colour_sum :
    FLK.colProd B χ e = 1 - ∑ i ∈ colourNodes χ e, correction B i := by
  simp [FLK.colProd, FLK.colProdL, colourNodes, correction, Finset.sum_filter]

private theorem root_form (i : Fin n) (x : FLK.Vec n) :
    FLK.form B (FLK.root i) x = (B *ᵥ x) i := by
  simp [FLK.form, FLK.root, single_dotProduct]

private theorem sref_eq (i : Fin n) : FLK.sref B i = 1 - correction B i := by
  rw [FLK.sref, FLK.refl, root_form]
  simp [correction, FLK.root, Matrix.col_apply]

private theorem same_colour_orthogonal (hχ : FLK.IsBip B χ) {i j : Fin n}
    (hne : i ≠ j) (h : χ i = χ j) : B i j = 0 := by
  by_contra hn
  exact hχ.2 i j hne hn h

private theorem correction_mul {i j : Fin n} (h : B j i = 0) :
    correction B i * correction B j = 0 := by
  simp [correction, Matrix.vecMulVec_mul_vecMulVec, FLK.root, dotProduct_single, Matrix.col_apply, h]

private theorem colour_word (hχ : FLK.IsBip B χ) :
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

private theorem correction_act (hB : FLK.IsFinIrr B) (i : Fin n) (x : FLK.Vec n) :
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

private theorem colour_act (hB : FLK.IsFinIrr B) (x : FLK.Vec n) :
    FLK.colProd B χ e *ᵥ x =
      x - ∑ i ∈ colourNodes χ e, ((2 / B i i) * (B *ᵥ x) i) • FLK.root i := by
  simp only [colour_sum, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec,
    correction_act hB]

private theorem colour_act_at (hB : FLK.IsFinIrr B) (x : FLK.Vec n) (j : Fin n) :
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

private theorem colour_root (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem fix_iff_pairings (hB : FLK.IsFinIrr B) (x : FLK.Vec n) :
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

private theorem finrank_VL (S : Finset (Fin n)) : Module.finrank ℝ (FLK.VL S) = S.card := by
  have h : LinearIndependent ℝ (FLK.root (n := n)) := by
    have hh : (FLK.root (n := n)) = (Pi.basisFun ℝ (Fin n) : Fin n → FLK.Vec n) :=
      funext fun i => (Pi.basisFun_apply ℝ (Fin n) i).symm
    rw [hh]
    exact (Pi.basisFun ℝ (Fin n)).linearIndependent
  rw [FLK.VL, Set.image_eq_range]
  exact (Module.finrank_eq_card_basis (Module.Basis.span
    (h.comp (fun i : S => i.val) Subtype.val_injective))).trans (Fintype.card_coe S)

private theorem colour_neg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem colour_complementary (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem colour_square (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    FLK.colProd B χ e * FLK.colProd B χ e = 1 := by
  let c := FLK.colProd B χ e
  apply Matrix.mulVec_injective
  funext x
  have hx : x ∈ FLK.Fix c ⊔ FLK.Neg c := (colour_complementary hB hχ).sup_eq_top ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  change (c * c) *ᵥ (a + b) = _
  simp [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, mem_fix.mp ha, mem_neg.mp hb]

private theorem fix_neg (g : FLK.Mat n) : FLK.Fix (-g) = FLK.Neg g := by
  ext x
  rw [mem_fix, mem_neg, Matrix.neg_mulVec, neg_eq_iff_eq_neg]

private theorem rank_fix (g : FLK.Mat n) :
    FLK.lT g + Module.finrank ℝ (FLK.Fix g) = n := by
  have hh := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (1-g))
  have hker : LinearMap.ker (Matrix.toLin' (1-g)) = FLK.Fix g := by
    ext x
    simp [mem_fix, Matrix.toLin'_apply, sub_eq_zero, eq_comm]
  rw [hker] at hh
  change FLK.lT g + Module.finrank ℝ (FLK.Fix g) = Module.finrank ℝ (FLK.Vec n) at hh
  simpa using hh

private theorem group_product {a b : FLK.Mat n} (ha : FLK.InW B a) (hb : FLK.InW B b) :
    FLK.InW B (a*b) := by
  obtain ⟨l, rfl⟩ := ha
  obtain ⟨m, rfl⟩ := hb
  exact ⟨l++m, by simp⟩

private theorem col_in_group (hχ : FLK.IsBip B χ) : FLK.InW B (FLK.colProd B χ e) := by
  obtain ⟨l, _, hl⟩ := colour_word hχ (e := e)
  exact ⟨l, hl⟩

private theorem supported_mem_VL (S : Finset (Fin n)) (x : FLK.Vec n)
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

private theorem action_root {g : FLK.Mat n} {x : FLK.Vec n} (hg : FLK.InW B g) (hx : FLK.IsRoot B x) :
    FLK.IsRoot B (g *ᵥ x) := by
  obtain ⟨w, i, hw, rfl⟩ := hx
  exact ⟨g*w, i, group_product hg hw, Matrix.mulVec_mulVec _ _ _⟩

private theorem simple_flip (hB : FLK.IsFinIrr B) (i : Fin n) :
    FLK.sref B i *ᵥ FLK.root i = -FLK.root i := by
  rw [sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  have h : (B *ᵥ FLK.root i) i = B i i := congrFun (Matrix.mulVec_single_one B i) i
  rw [h, div_mul_cancel₀ _ hB.1.1.diag_pos.ne', two_smul]
  abel

private theorem neg_root (hB : FLK.IsFinIrr B) {x : FLK.Vec n} (hx : FLK.IsRoot B x) :
    FLK.IsRoot B (-x) := by
  obtain ⟨g, i, hg, rfl⟩ := hx
  refine ⟨g*(FLK.sref B i), i, group_product hg ⟨[i], by simp⟩, ?_⟩
  rw [← Matrix.mulVec_mulVec, simple_flip hB, Matrix.mulVec_neg]

private theorem fix_one_dim {a b g : FLK.Mat n} (hg : IsUnit g) (h : g*a = b*g) :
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

private theorem reflection_powers {a b : FLK.Mat n} (ha : a*a = 1) (hb : b*b = 1) (k : ℕ) :
    b*(a*b)^k = (b*a)^k*b ∧ (a*b)^k*(b*a)^k = 1 ∧ (b*a)^k*(a*b)^k = 1 := by
  have hab : (a*b)*(b*a) = 1 := by rw [mul_assoc, ← mul_assoc b, hb, one_mul, ha]
  have hba : (b*a)*(a*b) = 1 := by rw [mul_assoc, ← mul_assoc a, ha, one_mul, hb]
  have hc : Commute (a*b) (b*a) := hab.trans hba.symm
  refine ⟨?_, by rw [← hc.mul_pow, hab, one_pow], by rw [← hc.symm.mul_pow, hba, one_pow]⟩
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← mul_assoc b, ← mul_assoc, ← pow_succ]

private theorem simple_isRoot (i : Fin n) : FLK.IsRoot B (FLK.root i) :=
  ⟨1, i, ⟨[], rfl⟩, by simp⟩

private theorem simple_inW (i : Fin n) : FLK.InW B (FLK.sref B i) := ⟨[i], by simp⟩

private theorem root_colour_span (hB : FLK.IsFinIrr B) (_hχ : FLK.IsBip B χ)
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

private noncomputable def positiveRep (r : FLK.Vec n) : FLK.Vec n := by
  classical
  exact if ∀ i, 0 ≤ r i then r else -r

private theorem positiveRep_spec (hB : FLK.IsFinIrr B)
    (hsign : ∀ r : FLK.Vec n, FLK.IsRoot B r → r ≠ 0 ∧ ((∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0)))
    {r : FLK.Vec n} (hr : FLK.IsRoot B r) :
    FLK.IsPosRoot B (positiveRep r) ∧ (positiveRep r = r ∨ positiveRep r = -r) := by
  classical
  unfold positiveRep
  split_ifs with h
  · exact ⟨⟨hr,h⟩, Or.inl rfl⟩
  · have hn := ((hsign _ hr).2).resolve_left h
    exact ⟨⟨neg_root hB hr, fun i => neg_nonneg.mpr (hn i)⟩, Or.inr rfl⟩

private theorem conjugate_colour_count (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem group_pow {g : FLK.Mat n} (hg : FLK.InW B g) (k : ℕ) :
    FLK.InW B (g^k) := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih => rw [pow_succ]; exact group_product ih hg

private theorem simple_square (hB : FLK.IsFinIrr B) (i : Fin n) : FLK.sref B i * FLK.sref B i = 1 := by
  let s := FLK.sref B i
  apply Matrix.mulVec_injective
  funext x
  have h : s *ᵥ x = x - ((2 / B i i)*(B *ᵥ x) i) • FLK.root i := by
    rw [show s = 1-correction B i from sref_eq _, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  change (s*s) *ᵥ x = _
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_sub, Matrix.mulVec_smul, h, show s *ᵥ _ = _ from simple_flip hB i,
    smul_neg, Matrix.one_mulVec]
  abel

private theorem root_ne_zero (hB : FLK.IsFinIrr B) {x : FLK.Vec n} (hx : FLK.IsRoot B x) : x ≠ 0 := by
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

private theorem word_preserves_length (hB : FLK.IsFinIrr B) (l : List (Fin n)) (x : FLK.Vec n) :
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

private inductive Walk (B : FLK.Mat n) : ℕ → FLK.Mat n → Prop
  | nil : Walk B 0 1
  | snoc {k g} (w : Walk B k g) (i : Fin n) : Walk B (k+1) (g * FLK.sref B i)

private theorem walk_mul {k l : ℕ} {g h : FLK.Mat n} (p : Walk B k g) (q : Walk B l h) :
    Walk B (k+l) (g*h) := by
  induction q with
  | nil => simpa using p
  | snoc q i ih => simpa [mul_assoc, Nat.add_assoc] using ih.snoc i

private theorem walk_group {k : ℕ} {g : FLK.Mat n} (p : Walk B k g) : FLK.InW B g := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | snoc w i ih => exact group_product ih (simple_inW i)

private theorem group_walk {g : FLK.Mat n} (hg : FLK.InW B g) : ∃ k, Walk B k g := by
  obtain ⟨l,rfl⟩ := hg
  induction l with
  | nil => exact ⟨0, Walk.nil⟩
  | cons i l ih =>
    obtain ⟨k,h⟩ := ih
    have hi : Walk B 1 (FLK.sref B i) := by simpa using (Walk.nil (B := B)).snoc i
    exact ⟨1+k, walk_mul hi h⟩

private theorem walk_unit (hB : FLK.IsFinIrr B) {k : ℕ} {g : FLK.Mat n} (p : Walk B k g) : IsUnit g := by
  induction p with
  | nil => exact isUnit_one
  | snoc w i ih =>
    have hh := simple_square hB i
    exact ih.mul (show IsUnit (FLK.sref B i) from ⟨⟨_,_,hh,hh⟩,rfl⟩)

private theorem form_symm (hB : FLK.IsFinIrr B) (x y : FLK.Vec n) : FLK.form B x y = FLK.form B y x := by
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

private theorem form_plus (hB : FLK.IsFinIrr B) (x y : FLK.Vec n) :
    FLK.form B (x+y) (x+y) = FLK.form B x x + 2*FLK.form B x y + FLK.form B y y := by
  have hh := form_symm hB y x
  simp only [FLK.form, Matrix.mulVec_add, add_dotProduct, dotProduct_add] at *
  linarith

private theorem group_isometry (hB : FLK.IsFinIrr B) {g : FLK.Mat n} (hg : FLK.InW B g) (x y : FLK.Vec n) :
    FLK.form B (g *ᵥ x) (g *ᵥ y) = FLK.form B x y := by
  obtain ⟨l,rfl⟩ := hg
  have hh := word_preserves_length hB l (x+y)
  rw [Matrix.mulVec_add, form_plus hB, form_plus hB x y, word_preserves_length hB, word_preserves_length hB] at hh
  linarith

private theorem conjugate_simple (hB : FLK.IsFinIrr B) {g : FLK.Mat n} (hg : FLK.InW B g)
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

private noncomputable def rootLength (B : FLK.Mat n) (i : Fin n) : ℝ := Real.sqrt (B i i)

private noncomputable def unitRoot (B : FLK.Mat n) (i : Fin n) : FLK.Vec n := (rootLength B i)⁻¹ • FLK.root i

private theorem rootLength_pos (hB : FLK.IsFinIrr B) (i : Fin n) : 0 < rootLength B i :=
  Real.sqrt_pos_of_pos hB.1.1.diag_pos

private theorem from_unitRoot (hB : FLK.IsFinIrr B) (i : Fin n) :
    rootLength B i • unitRoot B i = FLK.root i := by
  simp [unitRoot, smul_smul, (rootLength_pos hB i).ne']

private theorem reflect_pair (hB : FLK.IsFinIrr B) (i j : Fin n) (φ : ℝ)
    (hij : B i j = -(rootLength B i * rootLength B j) * Real.cos φ) :
    FLK.sref B i *ᵥ unitRoot B j = unitRoot B j + (2*Real.cos φ) • unitRoot B i := by
  have hden : B i i = rootLength B i * rootLength B i := (Real.mul_self_sqrt hB.1.1.diag_pos.le).symm
  rw [unitRoot, Matrix.mulVec_smul, sref_eq, Matrix.sub_mulVec, Matrix.one_mulVec, correction_act hB]
  rw [show (B *ᵥ FLK.root j) i = B i j from congrFun (Matrix.mulVec_single_one B j) i, hij, hden]
  simp only [unitRoot, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp [(rootLength_pos hB i).ne', (rootLength_pos hB j).ne']

private theorem reflect_self (hB : FLK.IsFinIrr B) (i : Fin n) :
    FLK.sref B i *ᵥ unitRoot B i = -unitRoot B i := by simp [unitRoot, Matrix.mulVec_smul, simple_flip hB]

private noncomputable def stair (m r : ℕ) : ℝ := Real.sin ((r:ℝ)*(Real.pi/m)) / Real.sin (Real.pi/m)

private theorem angle_sin_pos {m : ℕ} (hm : 2 ≤ m) : 0 < Real.sin (Real.pi/m) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < m)).mpr
  have h : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h)]

private theorem stair_one {m : ℕ} (hm : 2 ≤ m) : stair m 1 = 1 := by
  simp [stair, (angle_sin_pos hm).ne']

private theorem stair_last {m : ℕ} (hm : 2 ≤ m) :
    stair m m = 0 ∧ stair m (m-1) = 1 := by
  have h : (m:ℝ)*(Real.pi/m) = Real.pi := by field_simp
  have he : ((m-1:ℕ):ℝ)*(Real.pi/m) = Real.pi - Real.pi/m := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, one_mul, h]
  simp [stair, h, he, Real.sin_pi_sub, (angle_sin_pos hm).ne']

private theorem stair_pos {m r : ℕ} (hm : 2 ≤ m) (h₁ : 0 < r) (h₂ : r < m) : 0 < stair m r := by
  apply div_pos _ (angle_sin_pos hm)
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have hφ : (0:ℝ) < Real.pi/m := by positivity
  have h := mul_lt_mul_of_pos_right ((Nat.cast_lt (α := ℝ)).mpr h₂) hφ
  rwa [show (m:ℝ)*(Real.pi/m) = Real.pi by field_simp] at h

private theorem stair_rec {m : ℕ} (hm : 2 ≤ m) (r : ℕ) :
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

private def GoodRoot (x : FLK.Vec n) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ j : Fin n, ∀ a : ℝ, 0 < a → x = a • FLK.root j → a = 1

private theorem good_simple (i : Fin n) : GoodRoot (FLK.root i) := by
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

private theorem good_pair {x y : FLK.Vec n} (hx : GoodRoot x) (hy : GoodRoot y) (hne : x ≠ y)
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

private def GoodOrShort (B : FLK.Mat n) (N : ℕ) (w : FLK.Mat n) (i : Fin n) : Prop :=
  GoodRoot (w *ᵥ FLK.root i) ∨ ∃ k < N, Walk B k (w * FLK.sref B i)

private theorem simple_walk (i : Fin n) : Walk B 1 (FLK.sref B i) := by
  simpa using (Walk.nil (B := B)).snoc i

private theorem alternating_descent (hB : FLK.IsFinIrr B) {N m : ℕ} (hm : 2 ≤ m) (i : Fin n)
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

private theorem good_or_shorten (hB : FLK.IsFinIrr B) (N : ℕ) :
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

private theorem good_signed_word (hB : FLK.IsFinIrr B) (N : ℕ) :
    ∀ w, Walk B N w → ∀ i, GoodRoot (w *ᵥ FLK.root i) ∨ GoodRoot (-(w *ᵥ FLK.root i)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro w hw i
    rcases good_or_shorten hB N w hw i with hg | ⟨k,hk,hw'⟩
    · exact Or.inl hg
    · have h := ih k hk _ hw' i
      rw [← Matrix.mulVec_mulVec, simple_flip hB i, Matrix.mulVec_neg, neg_neg] at h
      exact h.symm

private theorem good_signed_root (hB : FLK.IsFinIrr B) {r : FLK.Vec n} (hr : FLK.IsRoot B r) :
    GoodRoot r ∨ GoodRoot (-r) := by
  obtain ⟨g,i,hg,rfl⟩ := hr
  obtain ⟨k,hk⟩ := group_walk hg
  exact good_signed_word hB k g hk i

private theorem root_sign_coherence (hB : FLK.IsFinIrr B) (r : FLK.Vec n) (hr : FLK.IsRoot B r) :
    (∀ i, 0 ≤ r i) ∨ (∀ i, r i ≤ 0) := by
  rcases good_signed_root hB hr with h | h
  · exact Or.inl h.1
  · exact Or.inr fun i => neg_nonneg.mp (h.1 i)

private theorem simple_ray_reduced (hB : FLK.IsFinIrr B) (i : Fin n) (a : ℝ) (ha : 0 < a)
    (hr : FLK.IsRoot B (a • FLK.root i)) : a = 1 := by
  rcases good_signed_root hB hr with h | h
  · exact h.2 i a ha rfl
  · have hh := h.1 i
    simp [FLK.root] at hh
    linarith

private theorem offdiag_nonpos (hB : FLK.IsFinIrr B) {i j : Fin n} (hi : i ≠ j) : B i j ≤ 0 := by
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

private noncomputable def adjacency (B : FLK.Mat n) (χ : Fin n → ℤ) := FLK.colProd B χ 0 + FLK.colProd B χ 1

private theorem adjacency_colours (he : e = 0 ∨ e = 1) :
    adjacency B χ = FLK.colProd B χ e + FLK.colProd B χ (1-e) := by
  rcases he with rfl | rfl <;> simp [adjacency, add_comm]

private theorem adjacency_act (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (x : FLK.Vec n) (i : Fin n) :
    (adjacency B χ *ᵥ x) i = 2*x i - (2/B i i)*(B *ᵥ x) i := by
  rw [adjacency, Matrix.add_mulVec, Pi.add_apply, colour_act_at hB, colour_act_at hB]
  rcases hχ.1 i with h | h <;> simp [h] <;> ring

private theorem adjacency_entries (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i j : Fin n) :
    adjacency B χ i j = if i=j then 0 else -(2/B i i)*B i j := by
  have h := adjacency_act hB hχ (FLK.root j) i
  by_cases he : i=j
  · subst j
    simpa [FLK.root, Matrix.col_apply, (hB.1.1.diag_pos (i := i)).ne'] using h
  · simpa [FLK.root, Matrix.col_apply, Pi.single_eq_of_ne he, he] using h

private theorem adjacency_nonneg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i j : Fin n) :
    0 ≤ adjacency B χ i j := by
  rw [adjacency_entries hB hχ]
  split
  · rfl
  · exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (div_nonneg (by norm_num) hB.1.1.diag_pos.le))
      (offdiag_nonpos hB (by assumption))

private theorem positive_weight (hB : FLK.IsFinIrr B) :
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

private theorem concave_sequence_impossible (y t : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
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

private noncomputable def chain (H : FLK.Mat n) : ℕ → FLK.Mat n
  | 0 => 1
  | 1 => H
  | k+2 => H*chain H (k+1) - chain H k

private theorem chain_commute (H : FLK.Mat n) : ∀ k, Commute (chain H k) H
  | 0 => Commute.one_left _
  | 1 => Commute.refl _
  | k+2 => ((Commute.refl H).mul_left (chain_commute H (k+1))).sub_left (chain_commute H k)

private def tone (a : ℤ) (k : ℕ) := if k%2=0 then a else 1-a

private theorem tone_succ (a : ℤ) (k : ℕ) : tone a (k+1) = 1-tone a k := by
  unfold tone; split <;> split <;> omega

private theorem tone_other (a : ℤ) (k : ℕ) : tone (1-a) k = 1-tone a k := by
  unfold tone; split <;> omega

private theorem tone_binary {a : ℤ} (h : a=0 ∨ a=1) (k : ℕ) : tone a k=0 ∨ tone a k=1 := by
  unfold tone; split <;> omega

private def Supported (χ : Fin n → ℤ) (a : ℤ) (v : FLK.Vec n) : Prop := ∀ j, χ j ≠ a → v j=0

private theorem chain_support (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i : Fin n) :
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

private noncomputable def alt (B : FLK.Mat n) (χ : Fin n → ℤ) (a : ℤ) : ℕ → FLK.Mat n
  | 0 => 1
  | k+1 => FLK.colProd B χ (tone a k) * alt B χ a k

private theorem alt_inW (hχ : FLK.IsBip B χ) (a : ℤ) : ∀ k, FLK.InW B (alt B χ a k)
  | 0 => ⟨[],rfl⟩
  | k+1 => group_product (col_in_group hχ) (alt_inW hχ a k)

private theorem supported_actions (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {a : ℤ} (ha : a=0 ∨ a=1)
    {x : FLK.Vec n} (hx : Supported χ a x) :
    FLK.colProd B χ a *ᵥ x = -x ∧ FLK.colProd B χ (1-a) *ᵥ x = adjacency B χ *ᵥ x + x := by
  have h : x ∈ FLK.Neg (FLK.colProd B χ a) := by
    rw [colour_neg hB hχ]
    apply supported_mem_VL
    simpa [colourNodes,Supported] using hx
  refine ⟨mem_neg.mp h, ?_⟩
  rw [adjacency_colours ha, Matrix.add_mulVec, mem_neg.mp h]
  abel

private theorem alternating_columns (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (i : Fin n) :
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

private theorem chain_next_nonneg (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (k : ℕ)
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

private theorem zero_column_propagates (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

private theorem some_chain_zero (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem alt_peel (a : ℤ) : ∀ k, alt B χ a (k+1) = alt B χ (1-a) k * FLK.colProd B χ a
  | 0 => by simp [alt,tone]
  | k+1 => by
    change FLK.colProd B χ (tone a (k+1)) * alt B χ a (k+1) =
      (FLK.colProd B χ (tone (1-a) k) * alt B χ (1-a) k) * FLK.colProd B χ a
    rw [alt_peel a k,tone_succ,tone_other,mul_assoc]

private theorem alt_even (a : ℤ) : ∀ s, alt B χ a (2*s) = (FLK.colProd B χ (1-a)*FLK.colProd B χ a)^s
  | 0 => by simp [alt]
  | s+1 => by
    rw [show 2*(s+1) = 2*s+1+1 by omega, alt, alt, alt_even a s,
      show tone a (2*s+1)=1-a by simp [tone], show tone a (2*s)=a by simp [tone], pow_succ']
    simp only [mul_assoc]

private theorem alternating_endpoint (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {k : ℕ}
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

private theorem nonnegative_group_element (hB : FLK.IsFinIrr B) {M : FLK.Mat n}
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

private theorem chain_scalar_on_kernel (H : FLK.Mat n) :
    ∀ k, ∃ t : ℝ, ∀ x : FLK.Vec n, H *ᵥ x = 0 → chain H k *ᵥ x = t • x
  | 0 => ⟨1, by simp [chain]⟩
  | 1 => ⟨0, by simp [chain]⟩
  | k+2 => by
    obtain ⟨a,ha⟩ := chain_scalar_on_kernel H k
    obtain ⟨b,hb⟩ := chain_scalar_on_kernel H (k+1)
    exact ⟨-a, fun x hx => by
      rw [chain, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hb x hx, ha x hx,
        Matrix.mulVec_smul, hx, smul_zero, zero_sub, neg_smul]⟩

private theorem endpoint_perm (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
    ∃ (p : Equiv.Perm (Fin n)) (t : ℝ) (K : FLK.Mat n), FLK.InW B (-K) ∧
      (∀ i, K *ᵥ FLK.root i = FLK.root (p i)) ∧
      (∀ i j, adjacency B χ (p i) (p j) = adjacency B χ i j) ∧
      (∀ x : FLK.Vec n, adjacency B χ *ᵥ x = 0 → ∀ i, x i = t * x (p i)) ∧
      ∃ k : ℕ, K*K=1 ∧ Function.Involutive p ∧ (∀ x i, (K *ᵥ x) (p i) = x i) ∧
        (∀ i, χ (p i) = tone (χ i) k) ∧ (∀ a : ℤ, a=0 ∨ a=1 → alt B χ a (k+2) = -K) := by
  classical
  let H := adjacency B χ
  obtain ⟨k,hpos,hz⟩ := some_chain_zero hB hχ
  let K := chain H k
  have hg : FLK.InW B (-K) := alternating_endpoint hB hχ hz (a := 0) (Or.inl rfl) ▸ alt_inW hχ 0 (k+2)
  have hsq : K*K = 1 := by
    apply nonnegative_group_element hB
    · simpa using group_product hg hg
    · intro i j
      rw [Matrix.mul_apply]
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (hpos i a) (hpos a j))
  have hdiag (i : Fin n) : ∃ j, 0 < K i j * K j i := by
    by_contra! hn
    have he := congrArg (fun M : FLK.Mat n => M i i) hsq
    have hle := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hn j)
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at he
    linarith
  choose f hf using hdiag
  have hcol (i : Fin n) : K *ᵥ FLK.root i = FLK.root (f i) := by
    have hp : 0 < K i (f i) := pos_of_mul_pos_left (hf i) (hpos _ _)
    have hq : 0 < K (f i) i := pos_of_mul_pos_right (hf i) (hpos _ _)
    have hsingle : K *ᵥ FLK.root i = K (f i) i • FLK.root (f i) := by
      ext l
      by_cases he : l = f i
      · simp [FLK.root,he,Matrix.col_apply]
      have hle := Finset.single_le_sum (f := fun a => K l a * K a (f i))
        (fun a _ => mul_nonneg (hpos _ _) (hpos _ _)) (Finset.mem_univ i)
      have hzero : (K*K) l (f i) = 0 := by rw [hsq, Matrix.one_apply_ne he]
      have hentry : K l i = 0 := by
        rw [Matrix.mul_apply] at hzero
        rw [hzero] at hle
        exact le_antisymm (le_of_not_gt (fun h => (not_lt_of_ge hle) (mul_pos h hp))) (hpos _ _)
      simp [FLK.root, Matrix.col_apply, he, hentry]
    have hr := neg_root hB (action_root hg (simple_isRoot (B := B) i))
    have hr' : FLK.IsRoot B (K (f i) i • FLK.root (f i)) := by
      rwa [Matrix.neg_mulVec, neg_neg, hsingle] at hr
    rwa [hsingle, simple_ray_reduced hB _ _ hq hr', one_smul]
  have hinvol (i : Fin n) : f (f i) = i := by
    have he : FLK.root (f (f i)) = FLK.root i := by
      rw [← hcol, ← hcol, Matrix.mulVec_mulVec, hsq, Matrix.one_mulVec]
    by_contra h
    have := congrFun he i
    simp [FLK.root, Ne.symm h] at this
  let p : Equiv.Perm (Fin n) := ⟨f,f,hinvol,hinvol⟩
  have hcoord (i j : Fin n) : K (p i) j = if i = j then 1 else 0 := by
    have hh := congrFun (hcol j) (p i)
    simp only [FLK.root, Matrix.mulVec_single_one, Matrix.col_apply] at hh
    simpa [Pi.single_apply, p.injective.eq_iff, show f j = p j from rfl, eq_comm] using hh
  have hrow (x : FLK.Vec n) (i : Fin n) : (K *ᵥ x) (p i) = x i := by
    simp [Matrix.mulVec, dotProduct, hcoord, Finset.sum_ite_eq]
  have hcomm := (chain_commute H k).eq
  obtain ⟨t, ht⟩ := chain_scalar_on_kernel H k
  refine ⟨p,t,K,hg,hcol,?_,fun x hx i => ?_,k,hsq,hinvol,hrow,?_,fun a ha => alternating_endpoint hB hχ hz ha⟩
  · intro i j
    have he := congrArg (fun M : FLK.Mat n => (M *ᵥ FLK.root j) (p i)) hcomm
    simp only [← Matrix.mulVec_mulVec] at he
    change (K *ᵥ (H *ᵥ FLK.root j)) (p i) = (H *ᵥ (K *ᵥ FLK.root j)) (p i) at he
    rw [hrow, hcol] at he
    change H (p i) (f j) = H i j
    simpa only [FLK.root, Matrix.mulVec_single_one, Matrix.col_apply] using he.symm
  · exact (hrow x i).symm.trans (congrFun (ht x hx) (p i))
  · intro i
    by_contra hn
    have hh := chain_support hB hχ i k (p i) hn
    have hz' := congrFun (hcol i) (p i)
    change K (p i) i = 0 at hh
    simp only [FLK.root,Matrix.mulVec_single_one,Matrix.col_apply] at hz'
    rw [hh,show f i = p i from rfl,Pi.single_eq_same] at hz'
    norm_num at hz'

private theorem finite_group (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) :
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

private theorem parabolic_mono {L J : Finset (Fin n)} {g : FLK.Mat n}
    (h : L ⊆ J) (hg : FLK.InWL B L g) : FLK.InWL B J g := by
  obtain ⟨l,hl,he⟩ := hg
  exact ⟨l,fun i hi => h (hl i hi),he⟩

private theorem parabolic_group {L : Finset (Fin n)} {g : FLK.Mat n}
    (hg : FLK.InWL B L g) : FLK.InW B g := by obtain ⟨l,_,h⟩ := hg; exact ⟨l,h⟩

private theorem parabolic_product {L : Finset (Fin n)} {g h : FLK.Mat n}
    (hg : FLK.InWL B L g) (hh : FLK.InWL B L h) : FLK.InWL B L (g*h) := by
  obtain ⟨l,hl,rfl⟩ := hg
  obtain ⟨k,hk,rfl⟩ := hh
  exact ⟨l++k,fun i hi => (List.mem_append.mp hi).elim (hl i) (hk i),by simp⟩

private theorem parabolic_simple {L : Finset (Fin n)} {i : Fin n} (hi : i ∈ L) :
    FLK.InWL B L (FLK.sref B i) := ⟨[i],by simpa using hi,by simp⟩

private theorem parabolic_outside (hB : FLK.IsFinIrr B) {L : Finset (Fin n)} {g : FLK.Mat n}
    (hg : FLK.InWL B L g) (x : FLK.Vec n) (i : Fin n) (hi : i ∉ L) : (g *ᵥ x) i = x i := by
  obtain ⟨l,hl,rfl⟩ := hg
  induction l with
  | nil => simp
  | cons j l ih =>
    have hij : i ≠ j := fun he => hi (he ▸ hl j List.mem_cons_self)
    simp only [List.map_cons,List.prod_cons, ← Matrix.mulVec_mulVec,sref_eq,Matrix.sub_mulVec,
      Matrix.one_mulVec, correction_act hB, Pi.sub_apply,Pi.smul_apply,FLK.root,
      Pi.single_eq_of_ne hij, smul_zero,sub_zero]
    exact ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))

private theorem dominant_conjugator (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (L : Finset (Fin n)) (x : FLK.Vec n) :
    ∃ q, FLK.InWL B L q ∧ ∀ i ∈ L, 0 ≤ (B *ᵥ (q *ᵥ x)) i := by
  classical
  have hg : Set.Finite {g : FLK.Mat n | FLK.InWL B L g} :=
    (finite_group hB hχ).subset (fun _ h => parabolic_group h)
  let W := hg.toFinset
  have hmem (g : FLK.Mat n) : g ∈ W ↔ FLK.InWL B L g := hg.mem_toFinset
  have hne : W.Nonempty := ⟨1,(hmem _).mpr ⟨[],by simp,by simp⟩⟩
  obtain ⟨q,hq,hm⟩ := W.exists_max_image (fun g => ∑ j, (g *ᵥ x) j) hne
  refine ⟨q,(hmem _).mp hq,fun i hi => ?_⟩
  have hh := hm (FLK.sref B i * q) ((hmem _).mpr (parabolic_product (parabolic_simple hi) ((hmem _).mp hq)))
  rw [← Matrix.mulVec_mulVec,sref_eq,Matrix.sub_mulVec,Matrix.one_mulVec,correction_act hB] at hh
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.smul_apply,FLK.root, smul_eq_mul] at hh
  simp only [← Finset.mul_sum, Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    mul_one, sub_le_self_iff] at hh
  exact nonneg_of_mul_nonneg_right hh (div_pos (by norm_num) hB.1.1.diag_pos)

private theorem parabolic_chamber_stabilizer (hB : FLK.IsFinIrr B) {L : Finset (Fin n)}
    {w : FLK.Mat n} (hw : FLK.InWL B L w) {x : FLK.Vec n}
    (hx : ∀ i ∈ L, 0 ≤ (B *ᵥ x) i) (hwx : ∀ i ∈ L, 0 ≤ (B *ᵥ (w *ᵥ x)) i) :
    w *ᵥ x = x ∧ FLK.InWL B (L.filter (fun i => (B *ᵥ x) i = 0)) w := by
  classical
  have walk (l : ℕ) (g : FLK.Mat n) (h : Walk B l g)
      (hmin : ∀ m, Walk B m g → l ≤ m) (hg : FLK.InWL B L g)
      (hy : ∀ i ∈ L, 0 ≤ (B *ᵥ (g *ᵥ x)) i) :
      g *ᵥ x = x ∧ FLK.InWL B (L.filter (fun i => (B *ᵥ x) i = 0)) g := by
    induction h with
    | nil => exact ⟨Matrix.one_mulVec _,⟨[],by simp,by simp⟩⟩
    | @snoc l u h i ih =>
      rcases good_or_shorten hB l u h i with hgood | ⟨m,hm,hw'⟩
      · let r := u *ᵥ FLK.root i
        have he : (u * FLK.sref B i) *ᵥ FLK.root i = -r := by
          rw [← Matrix.mulVec_mulVec,simple_flip hB,Matrix.mulVec_neg]
        have hi : i ∈ L := by
          by_contra ho
          have hh := parabolic_outside hB hg (FLK.root i) i ho
          rw [he] at hh
          have hp := hgood.1 i
          change 0 ≤ r i at hp
          simp [FLK.root] at hh
          linarith
        have hu : FLK.InWL B L u := by
          simpa only [mul_assoc,simple_square hB,mul_one] using parabolic_product hg (parabolic_simple hi)
        let y := (u * FLK.sref B i) *ᵥ x
        have hp : 0 ≤ FLK.form B r y := by
          change 0 ≤ ∑ j, r j * (B *ᵥ y) j
          apply Finset.sum_nonneg
          intro j _
          by_cases hj : j ∈ L
          · exact mul_nonneg (hgood.1 j) (hy j hj)
          have hr := parabolic_outside hB hu (FLK.root i) j hj
          change r j = _ at hr
          have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
          rw [hr,show FLK.root i j = 0 from Pi.single_eq_of_ne hji 1, zero_mul]
        have heq : FLK.form B r y = -(B *ᵥ x) i := by
          change FLK.form B (u *ᵥ FLK.root i) ((u * FLK.sref B i) *ᵥ x) = _
          rw [← Matrix.mulVec_mulVec,group_isometry hB (walk_group h)]
          have hh := group_isometry hB (simple_inW (B := B) i) (FLK.root i) x
          rw [simple_flip hB, FLK.form,FLK.form,neg_dotProduct] at hh
          change -FLK.form B (FLK.root i) (FLK.sref B i *ᵥ x) = FLK.form B (FLK.root i) x at hh
          rw [root_form, root_form] at hh
          rw [root_form]
          linarith
        have hz : (B *ᵥ x) i = 0 := le_antisymm (neg_nonneg.mp (heq ▸ hp)) (hx i hi)
        have hfix : FLK.sref B i *ᵥ x = x := by
          rw [sref_eq,Matrix.sub_mulVec,Matrix.one_mulVec,correction_act hB,hz,mul_zero,zero_smul,sub_zero]
        have hy' : (u * FLK.sref B i) *ᵥ x = u *ᵥ x := by rw [← Matrix.mulVec_mulVec,hfix]
        have hm' (m) (hm : Walk B m u) : l ≤ m := by have := hmin _ (hm.snoc i); omega
        obtain ⟨hux,hs⟩ := ih hm' hu (fun j hj => hy' ▸ hy j hj)
        exact ⟨hy'.trans hux,parabolic_product hs (parabolic_simple (Finset.mem_filter.mpr ⟨hi,hz⟩))⟩
      · have := hmin _ hw'; omega
  have ho := group_walk (parabolic_group hw)
  exact walk (Nat.find ho) w (Nat.find_spec ho) (fun _ hm => Nat.find_min' ho hm) hw hwx

private theorem parabolic_inverse (hB : FLK.IsFinIrr B) {L : Finset (Fin n)} {g : FLK.Mat n}
    (hg : FLK.InWL B L g) : ∃ q, FLK.InWL B L q ∧ q*g = 1 ∧ g*q = 1 := by
  obtain ⟨l,hl,rfl⟩ := hg
  induction l with
  | nil => exact ⟨1,⟨[],by simp,by simp⟩,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨q,hq,h₁,h₂⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
    let s := FLK.sref B i
    have hss : s*s=1 := simple_square hB i
    have hs := parabolic_simple (B := B) (hl i List.mem_cons_self)
    refine ⟨q*s,parabolic_product hq hs,?_,?_⟩
    · change (q*s)*(s*(l.map (FLK.sref B)).prod) = 1
      rw [mul_assoc, ← mul_assoc s, hss, one_mul,h₁]
    · change (s*(l.map (FLK.sref B)).prod)*(q*s) = 1
      rw [mul_assoc, ← mul_assoc _ q s,h₂,one_mul,hss]

private theorem elliptic_parabolic_representative (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (L : Finset (Fin n)) (w : FLK.Mat n) (hw : FLK.InWL B L w) :
    ∃ (J : Finset (Fin n)) (q g : FLK.Mat n), J ⊆ L ∧ FLK.InWL B L q ∧
      FLK.InWL B J g ∧ g*q = q*w ∧
      ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → g *ᵥ x = x → x = 0 := by
  classical
  induction L using Finset.strongInductionOn generalizing w with
  | _ L ih =>
    by_cases hell : ∀ x : FLK.Vec n, (∀ i ∉ L, x i = 0) → w *ᵥ x = x → x = 0
    · exact ⟨L,1,w,Finset.Subset.rfl,⟨[],by simp,by simp⟩,hw,by simp,hell⟩
    push Not at hell
    obtain ⟨x,hx,hfix,hne⟩ := hell
    obtain ⟨q,hq,hdom⟩ := dominant_conjugator hB hχ L x
    obtain ⟨qi,hqi,hleft,hright⟩ := parabolic_inverse hB hq
    let y := q *ᵥ x
    let g := q*w*qi
    have hg : FLK.InWL B L g := parabolic_product (parabolic_product hq hw) hqi
    have hgq : g*q = q*w := by simp [g,mul_assoc,hleft]
    have hy : g *ᵥ y = y := by
      rw [show y = q *ᵥ x from rfl, Matrix.mulVec_mulVec,hgq,← Matrix.mulVec_mulVec,hfix]
    have hyne : y ≠ 0 := by
      intro h
      have hh := congrArg (fun z => qi *ᵥ z) h
      change qi *ᵥ (q *ᵥ x) = qi *ᵥ (0 : FLK.Vec n) at hh
      rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
      exact hne hh
    let L' := L.filter (fun i => (B *ᵥ y) i = 0)
    have hg' : FLK.InWL B L' g :=
      (parabolic_chamber_stabilizer hB hg (x := y) hdom (fun i hi => by rw [hy]; exact hdom i hi)).2
    have hlt : L' ⊂ L := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun he => ?_⟩
      have hpos := hB.1.1.dotProduct_mulVec_pos hyne
      have hzero : star y ⬝ᵥ (B *ᵥ y) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i ∈ L
        · have hi' : i ∈ L' := he.symm ▸ hi
          rw [(Finset.mem_filter.mp hi').2,mul_zero]
        · have h : y i = 0 := (parabolic_outside hB hq x i hi).trans (hx i hi)
          simp [h]
      exact hpos.ne' hzero
    obtain ⟨J,p,t,hJ,hp,ht,hpt,hell'⟩ := ih L' hlt g hg'
    have hp' : FLK.InWL B L p := parabolic_mono hlt.le hp
    exact ⟨J,p*q,t,Finset.Subset.trans hJ hlt.le,parabolic_product hp' hq,ht,by
      rw [← mul_assoc,hpt,mul_assoc,hgq,mul_assoc],hell'⟩

private theorem conjugated_root_filter (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (T P Q : FLK.Mat n) (d : ℤ) (hP : FLK.InW B P) (hQ : FLK.InW B Q)
    (hpq : P*Q = 1) (hqp : Q*P = 1) (hT : T = -(P * FLK.colProd B χ d * Q))
    (R : FLK.Vec n → Prop) [DecidablePred R] (hR : ∀ x, R (-x) ↔ R x) :
    {r : FLK.Vec n | FLK.IsPosRoot B r ∧ T *ᵥ r = r ∧ R r}.ncard =
      ((colourNodes χ d).filter (fun i => R (P *ᵥ FLK.root i))).card := by
  classical
  let f := FLK.colProd B χ d
  let im (i : Fin n) := P *ᵥ FLK.root i
  have hsign (r : FLK.Vec n) (hr : FLK.IsRoot B r) :=
    And.intro (root_ne_zero hB hr) (root_sign_coherence hB r hr)
  have him (i : Fin n) : Q *ᵥ im i = FLK.root i := by simp [im, Matrix.mulVec_mulVec, hqp]
  have himroot (i : Fin n) : FLK.IsRoot B (im i) := action_root hP (simple_isRoot i)
  have hinv (r : FLK.Vec n) : P *ᵥ (Q *ᵥ r) = r := by rw [Matrix.mulVec_mulVec,hpq,Matrix.one_mulVec]
  have he : Q*(-T) = f*Q := by rw [hT,neg_neg,← mul_assoc,← mul_assoc,hqp,one_mul]
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun i _ => positiveRep (im i))
  · intro i hi
    obtain ⟨hi,hri⟩ := Finset.mem_filter.mp hi
    obtain ⟨hpos,hs⟩ := positiveRep_spec hB hsign (himroot i)
    have hc := colour_root hB hχ (Finset.mem_filter.mp hi).2
    have hfix : T *ᵥ im i = im i := by
      rw [hT,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,him,← Matrix.mulVec_mulVec,hc,Matrix.mulVec_neg,neg_neg]
    refine ⟨hpos,?_⟩
    rcases hs with h | h
    · rw [h]; exact ⟨hfix,hri⟩
    · rw [h,Matrix.mulVec_neg,hfix]
      exact ⟨rfl,(hR _).mpr hri⟩
  · intro i j _ _ hij
    by_contra hne
    have hh := congrArg (fun v : FLK.Vec n => (Q *ᵥ v) i) hij
    rcases (positiveRep_spec hB hsign (himroot i)).2 with hi | hi <;>
      rcases (positiveRep_spec hB hsign (himroot j)).2 with hj | hj <;>
      simp [hi,hj,him,Matrix.mulVec_neg,FLK.root,Pi.single_eq_of_ne hne] at hh
  · rintro r ⟨hpos,hfix,hr⟩
    have hmem : Q *ᵥ r ∈ FLK.Neg f := by
      rw [mem_neg,Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,hfix,Matrix.mulVec_neg]
    obtain ⟨i,hi,his⟩ := root_colour_span hB hχ hsign (simple_ray_reduced hB) (action_root hQ hpos.1) hmem
    have hsigns : r = im i ∨ r = -im i := by
      rcases his with hh | hh
      · exact Or.inl ((hinv r).symm.trans (congrArg (P *ᵥ ·) hh))
      · exact Or.inr ((hinv r).symm.trans ((congrArg (P *ᵥ ·) hh).trans (Matrix.mulVec_neg _ _)))
    rcases hsigns with rfl | rfl
    · exact ⟨i,Finset.mem_filter.mpr ⟨hi,hr⟩,by simp [positiveRep,hpos.2]⟩
    · have hn : ¬ ∀ k, 0 ≤ im i k := by
        intro hp
        apply (hsign _ (himroot i)).1
        ext k
        exact le_antisymm (neg_nonneg.mp (hpos.2 k)) (hp k)
      exact ⟨i,Finset.mem_filter.mpr ⟨hi,(hR _).mp hr⟩,by simp [positiveRep,hn]⟩

private theorem central_half_power (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (hneg : FLK.InW B (-1)) : ∃ s : ℕ, ∀ a : ℤ, a = 0 ∨ a = 1 →
      (FLK.colProd B χ (1-a) * FLK.colProd B χ a)^s = -1 := by
  obtain ⟨k,hp,hz⟩ := some_chain_zero hB hχ
  have halt := alternating_endpoint hB hχ hz (a := 0) (Or.inl rfl)
  have hg := group_product hneg (alt_inW hχ 0 (k+2))
  rw [halt,neg_mul_neg,one_mul] at hg
  have hM := nonnegative_group_element hB hg hp
  have hk : k % 2 = 0 := by
    by_contra h
    let i : Fin n := ⟨0,hB.2.1⟩
    have hi := hχ.1 i
    have hh := chain_support hB hχ i k i (by simp [tone,h]; omega)
    rw [hM] at hh
    simp at hh
  let s := (k+2)/2
  have hs : k+2 = 2*s := by dsimp [s]; omega
  refine ⟨s,fun a ha => ?_⟩
  have hh := alternating_endpoint hB hχ hz ha
  rwa [hs,alt_even,hM] at hh

private theorem signed_root_on_fixed_colour (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (K : FLK.Mat n) (p : Equiv.Perm (Fin n)) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i))
    (hcoord : ∀ x i, (K *ᵥ x) (p i) = x i) (d : ℤ) {x : FLK.Vec n}
    (hx : FLK.IsRoot B x) (ht : (FLK.colProd B χ d * K) *ᵥ x = -x) :
    ∃ i ∈ colourNodes χ d, p i=i ∧ (x=FLK.root i ∨ x= -FLK.root i) := by
  classical
  let f := FLK.colProd B χ d
  have he : f *ᵥ (K *ᵥ x) = -x := by simpa only [Matrix.mulVec_mulVec] using ht
  have hzero (j : Fin n) (hj : χ j ≠ d) : (K *ᵥ x) j = 0 := by
    obtain ⟨i,rfl⟩ := p.surjective j
    have hh := congrFun he (p i)
    rw [show f = FLK.colProd B χ d from rfl,colour_act_at hB,ite_eq_right hj,sub_zero,hcoord] at hh
    change x i = -x (p i) at hh
    rw [hcoord]
    rcases root_sign_coherence hB x hx with h | h <;> linarith [h i,h (p i)]
  have hKx : K *ᵥ x ∈ FLK.Neg f := by
    rw [show f = FLK.colProd B χ d from rfl,colour_neg hB hχ]
    exact supported_mem_VL _ _ (fun j hj => hzero j (by simpa [colourNodes] using hj))
  have hxe : K *ᵥ x = x := neg_injective ((mem_neg.mp hKx).symm.trans he)
  have hfx : x ∈ FLK.Neg f := hxe ▸ hKx
  obtain ⟨i,hi,hsi⟩ := root_colour_span hB hχ
    (fun r hr => ⟨root_ne_zero hB hr,root_sign_coherence hB r hr⟩)
    (simple_ray_reduced hB) hx hfx
  refine ⟨i,hi,?_,hsi⟩
  have hroot : FLK.root (p i) = FLK.root i := by
    rcases hsi with rfl | rfl
    · exact (hcol i).symm.trans hxe
    · simpa only [Matrix.mulVec_neg,hcol,neg_inj] using hxe
  by_contra h
  have hh := congrFun hroot i
  simp [FLK.root,Ne.symm h] at hh

private theorem twisted_root_filter (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (K : FLK.Mat n) (p : Equiv.Perm (Fin n)) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i))
    (hcoord : ∀ x i, (K *ᵥ x) (p i) = x i)
    (T P Q : FLK.Mat n) (d : ℤ) (hP : FLK.InW B P) (hQ : FLK.InW B Q)
    (hpq : P*Q = 1) (hqp : Q*P = 1) (hT : T = -(P * (FLK.colProd B χ d * K) * Q))
    (R : FLK.Vec n → Prop) [DecidablePred R] (hR : ∀ x, R (-x) ↔ R x) :
    {r : FLK.Vec n | FLK.IsPosRoot B r ∧ T *ᵥ r = r ∧ R r}.ncard =
      (((colourNodes χ d).filter (fun i => p i=i)).filter (fun i => R (P *ᵥ FLK.root i))).card := by
  classical
  let f := FLK.colProd B χ d * K
  let im (i : Fin n) := P *ᵥ FLK.root i
  have hsign (r : FLK.Vec n) (hr : FLK.IsRoot B r) :=
    And.intro (root_ne_zero hB hr) (root_sign_coherence hB r hr)
  have him (i : Fin n) : Q *ᵥ im i = FLK.root i := by simp [im,Matrix.mulVec_mulVec,hqp]
  have himroot (i : Fin n) : FLK.IsRoot B (im i) := action_root hP (simple_isRoot i)
  have hinv (r : FLK.Vec n) : P *ᵥ (Q *ᵥ r) = r := by rw [Matrix.mulVec_mulVec,hpq,Matrix.one_mulVec]
  have he : Q*(-T) = f*Q := by rw [hT,neg_neg,← mul_assoc,← mul_assoc,hqp,one_mul]
  rw [← Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun i _ => positiveRep (im i))
  · intro i hi
    obtain ⟨hi,hri⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hpos,hs⟩ := positiveRep_spec hB hsign (himroot i)
    have hc : f *ᵥ FLK.root i = -FLK.root i := by
      rw [show f = _ * K from rfl,← Matrix.mulVec_mulVec,hcol,hpi,colour_root hB hχ (Finset.mem_filter.mp hi).2]
    have hfix : T *ᵥ im i = im i := by
      rw [hT,Matrix.neg_mulVec,← Matrix.mulVec_mulVec,him,← Matrix.mulVec_mulVec,hc,Matrix.mulVec_neg,neg_neg]
    refine ⟨hpos,?_⟩
    rcases hs with h | h
    · rw [h]; exact ⟨hfix,hri⟩
    · rw [h,Matrix.mulVec_neg,hfix]; exact ⟨rfl,(hR _).mpr hri⟩
  · intro i j _ _ hij
    by_contra hne
    have hh := congrArg (fun v : FLK.Vec n => (Q *ᵥ v) i) hij
    rcases (positiveRep_spec hB hsign (himroot i)).2 with hi | hi <;>
      rcases (positiveRep_spec hB hsign (himroot j)).2 with hj | hj <;>
      simp [hi,hj,him,Matrix.mulVec_neg,FLK.root,Pi.single_eq_of_ne hne] at hh
  · rintro r ⟨hpos,hfix,hr⟩
    have hmem : f *ᵥ (Q *ᵥ r) = -(Q *ᵥ r) := by
      rw [Matrix.mulVec_mulVec,← he,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,hfix,Matrix.mulVec_neg]
    obtain ⟨i,hi,hpi,his⟩ := signed_root_on_fixed_colour hB hχ K p hcol hcoord d (action_root hQ hpos.1) hmem
    have hsigns : r = im i ∨ r = -im i := by
      rcases his with hh | hh
      · exact Or.inl ((hinv r).symm.trans (congrArg (P *ᵥ ·) hh))
      · exact Or.inr ((hinv r).symm.trans ((congrArg (P *ᵥ ·) hh).trans (Matrix.mulVec_neg _ _)))
    have hfi : i ∈ (colourNodes χ d).filter (fun j => p j=j) := Finset.mem_filter.mpr ⟨hi,hpi⟩
    rcases hsigns with rfl | rfl
    · exact ⟨i,Finset.mem_filter.mpr ⟨hfi,hr⟩,by simp [positiveRep,hpos.2]⟩
    · have hn : ¬ ∀ k, 0 ≤ im i k := by
        intro hp; apply (hsign _ (himroot i)).1
        ext k; exact le_antisymm (neg_nonneg.mp (hpos.2 k)) (hp k)
      exact ⟨i,Finset.mem_filter.mpr ⟨hfi,(hR _).mp hr⟩,by simp [positiveRep,hn]⟩

private theorem perpendicular_colour_count (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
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

end FLKAux

open L65C31

open scoped RealInnerProductSpace

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {α : ι → V}

open Matrix

private theorem gram_pair {n : ℕ} (β : Fin n → V) (i : Fin n) (x : FLK.Vec n) :
    ((Matrix.gram ℝ β) *ᵥ x) i = ⟪β i, Fintype.linearCombination ℝ β x⟫ := by
  simp [Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, inner_sum,
    real_inner_smul_right, mul_comm]

private theorem word_coordinates {n : ℕ} (β : Fin n → V)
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

private theorem lift_word {n : ℕ} {C : Finset ι} (e : Fin n ≃ ↥C)
    (l : List ι) (hl : ∀ i ∈ l, i ∈ C) :
    ∃ k : List (Fin n), k.map (fun j => (e j).val) = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons i l ih =>
    obtain ⟨k, hk⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    exact ⟨e.symm ⟨i, hl i List.mem_cons_self⟩ :: k, by simp [hk]⟩

private theorem connected_gram {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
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

private theorem reindex_sum {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C) (c : ι → ℝ) :
    Fintype.linearCombination ℝ (fun j => α (e j)) (fun j => c (e j)) =
      ∑ i ∈ C, c i • α i := by
  rw [Fintype.linearCombination_apply]
  exact (e.sum_comp (fun i : C => c i • α i)).trans (C.sum_coe_sort (fun i => c i • α i))

private theorem positive_coordinates {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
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

private theorem negation_coordinates {C : Finset ι} {n : ℕ} (e : Fin n ≃ ↥C)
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

private theorem component_root_count [DecidableEq ι] {C X : Finset ι}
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

open Classical in
private theorem fixed_degree_bound {n : ℕ} (β : Fin n → V)
    (hli : LinearIndependent ℝ β) (hn : ∀ i, ‖β i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪β i, β j⟫ = -(‖β i‖ * ‖β j‖) * Real.cos (Real.pi / m))
    (hB : FLK.IsFinIrr (Matrix.gram ℝ β)) (p : Equiv.Perm (Fin n))
    (haut : ∀ i j, (diagram β).Adj (p i) (p j) ↔ (diagram β).Adj i j) (hmove : ∃ i, p i≠i)
    (b : Fin n) (hb : p b=b) :
    ((Finset.univ.filter ((diagram β).Adj b)).filter (fun j => p j=j)).card ≤ 2 := by
  classical
  let G := diagram β
  let N := fun i => Finset.univ.filter (G.Adj i)
  have hN (i j) : j ∈ N i ↔ G.Adj i j := by simp [N]
  have reach (i j : Fin n) : Relation.ReflTransGen G.Adj i j := by
    let R := Finset.univ.filter (Relation.ReflTransGen G.Adj i)
    have hi : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
    by_contra h
    have hne : R ≠ Finset.univ := by
      intro he
      exact h ((Finset.mem_filter.mp (show j ∈ R from he ▸ Finset.mem_univ j)).2)
    obtain ⟨u,hu,v,hv,huv⟩ := hB.2.2 R ⟨i,hi⟩ hne
    exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.tail
      (show G.Adj u v from ⟨fun he => hv (he ▸ hu),huv⟩)⟩)
  have hc : Connected β ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    refine ⟨⟨b,Finset.mem_univ _⟩,fun i _ j _ => ?_⟩
    induction reach i j with
    | refl => exact .refl
    | tail _ hij ih => exact (ih (Finset.mem_univ _)).tail ⟨Finset.mem_univ _,Finset.mem_univ _,hij⟩
  by_contra! h
  let F := (N b).filter (fun j => p j=j)
  have hsub : F ⊆ N b := Finset.filter_subset _ _
  have hb3 : 3 ≤ (N b).card := le_trans h (Finset.card_le_card hsub)
  have heq : F=N b := Finset.eq_of_subset_of_card_le hsub
    (le_trans (SpectralBalance.degree_le_three β hli hn ha _ _) h)
  have hother (i) (hi : i≠b) : (N i).card ≤ 2 := by
    by_contra! hlarge
    exact hi (SpectralBalance.unique_branch_in β hli hn ha _ hc (Finset.mem_univ _)
      (Finset.mem_univ _) hlarge hb3)
  have hstar (j) (hj : j ∈ N b) : p j=j := (Finset.mem_filter.mp (show j ∈ F from heq ▸ hj)).2
  obtain ⟨z,hz⟩ := hmove
  apply hz
  apply SpectralBalance.propagate_from_star G N hN b (reach b) hother (fun i => p i=i) hb hstar _ z
  intro u i j hu hi _ hj hne he
  have hpj : p j ∈ N i := (hN _ _).mpr (by simpa [hi] using (haut i j).mpr ((hN _ _).mp hj))
  rw [he,Finset.mem_insert,Finset.mem_singleton] at hpj
  exact hpj.resolve_left (fun h => hne (p.injective (hu.trans h.symm)))

private theorem matrix_neg_of_colour_gap {n : ℕ} (β : Fin n → V)
    (hli : LinearIndependent ℝ β) (hn : ∀ i, ‖β i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪β i, β j⟫ = -(‖β i‖ * ‖β j‖) * Real.cos (Real.pi / m))
    (hB : FLK.IsFinIrr (Matrix.gram ℝ β)) (χ : Fin n → ℤ)
    (hχ : FLK.IsBip (Matrix.gram ℝ β) χ)
    (hsize : (FLKAux.colourNodes χ 0).card + 2 ≤ (FLKAux.colourNodes χ 1).card) :
    FLK.InW (Matrix.gram ℝ β) (-1) := by
  classical
  let B := Matrix.gram ℝ β
  let G := diagram β
  let H := FLKAux.adjacency B χ
  let N := fun i => Finset.univ.filter (G.Adj i)
  let S := FLKAux.colourNodes χ 0
  let T := FLKAux.colourNodes χ 1
  have hN (i j) : j ∈ N i ↔ G.Adj i j := by simp [N]
  have hed (i j) : H i j ≠ 0 ↔ G.Adj i j := by
    rw [show H = FLKAux.adjacency B χ from rfl, FLKAux.adjacency_entries hB hχ]
    by_cases he : i=j
    · subst j; simp
    · change _ ↔ i ≠ j ∧ B i j ≠ 0
      simp [he,B,hli.ne_zero i]
  have reach (i j : Fin n) : Relation.ReflTransGen G.Adj i j := by
    let R := Finset.univ.filter (Relation.ReflTransGen G.Adj i)
    have hi : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl⟩
    by_contra h
    have hne : R ≠ Finset.univ := by
      intro he
      exact h ((Finset.mem_filter.mp (show j ∈ R from he ▸ Finset.mem_univ j)).2)
    obtain ⟨u,hu,v,hv,huv⟩ := hB.2.2 R ⟨i,hi⟩ hne
    apply hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.tail
      (show G.Adj u v from ⟨fun he => hv (he ▸ hu),huv⟩)⟩
  have hc : Connected β ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    refine ⟨⟨⟨0,hB.2.1⟩,Finset.mem_univ _⟩,fun i _ j _ => ?_⟩
    induction reach i j with
    | refl => exact .refl
    | tail _ hij ih => exact (ih (Finset.mem_univ _)).tail ⟨Finset.mem_univ _,Finset.mem_univ _,hij⟩
  have hs (i) : i ∈ S ↔ χ i = 0 := by simp [S,FLKAux.colourNodes]
  have ht (i) : i ∈ T ↔ χ i = 1 := by simp [T,FLKAux.colourNodes]
  have hu : S ∪ T = Finset.univ := by
    ext i
    simp only [Finset.mem_union,hs,ht,Finset.mem_univ,true_iff,iff_true]
    exact hχ.1 i
  have hd : Disjoint S T := Finset.disjoint_left.mpr (fun i h1 h2 => by
    have := (hs _).mp h1; have := (ht _).mp h2; omega)
  have hcχ {i j : Fin n} (hij : G.Adj i j) := hχ.2 i j hij.1 hij.2
  have hcols : LSC31U.AreColourClasses β Finset.univ S T := ⟨hu,hd,
    fun i hi j hj hij => hcχ hij (((hs i).mp hi).trans ((hs j).mp hj).symm),
    fun i hi j hj hij => hcχ hij (((ht i).mp hi).trans ((ht j).mp hj).symm)⟩
  have hcard := Finset.card_union_of_disjoint hd
  rw [hu] at hcard
  have hgap : S.card+2 ≤ T.card := hsize
  obtain ⟨b,hb,hdeg⟩ : ∃ b ∈ S, 3 ≤ (N b).card := by
    by_contra! h
    have hh := SpectralBalance.edge_count_bound hc hcols
    have hsum : (∑ i ∈ S, (N i).card) ≤ S.card * 2 := by
      calc _ ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum (fun i hi => by have := h i hi; omega)
           _ = _ := by simp
    change Finset.univ.card ≤ (∑ i ∈ S, (N i).card) + 1 at hh
    omega
  have hdeg3 : (N b).card = 3 := le_antisymm (SpectralBalance.degree_le_three β hli hn ha _ _) hdeg
  have hother (i) (hi : i ≠ b) : (N i).card ≤ 2 := by
    by_contra! h
    exact hi (SpectralBalance.unique_branch_in β hli hn ha _ hc (Finset.mem_univ _)
      (Finset.mem_univ _) h hdeg)
  obtain ⟨p,t,K,hK,hcol,hperm,hker,_⟩ := FLKAux.endpoint_perm hB hχ
  have hfix := SpectralBalance.opposition_fixes_vertices G N H hN hed b hdeg3 hother (reach b)
    S T hgap (Finset.disjoint_left.mp hd hb)
    (fun j hj => (ht j).mpr ((hχ.1 j).resolve_left (fun h => hcχ ((hN _ _).mp hj) (((hs _).mp hb).trans h.symm))))
    (fun i hi j hj => by
      have hit := (hχ.1 i).resolve_left (fun h => hi ((hs _).mpr h))
      by_contra h
      exact hcχ ((hed _ _).mp h) (hit.trans ((ht _).mp hj).symm))
    p t hperm hker
  have he : K = 1 := Matrix.ext_of_mulVec_single (fun i => by
    change K *ᵥ FLK.root i = (1 : FLK.Mat n) *ᵥ FLK.root i
    rw [hcol,hfix,Matrix.one_mulVec])
  rwa [he] at hK

private theorem reindexed_colouring [DecidableEq ι] {n : ℕ} {C X Y : Finset ι}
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

private theorem finite_positive_roots [DecidableEq ι] {C X Y : Finset ι}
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

private theorem coordinates_of_word {n : ℕ} {D : Finset ι}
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

private theorem word_of_coordinates {n : ℕ} {D : Finset ι}
    (e : Fin n ≃ ↥D) (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun i => α (e i))))
    {M : FLK.Mat n} (hM : FLK.InW (Matrix.gram ℝ (fun i => α (e i))) M) :
    ∃ g, InW α (D : Set ι) g ∧
      ∀ x, Fintype.linearCombination ℝ (fun i => α (e i)) (M *ᵥ x) =
        g (Fintype.linearCombination ℝ (fun i => α (e i)) x) := by
  obtain ⟨l,rfl⟩ := hM
  refine ⟨_,⟨l.map (fun i => (e i).val),?_,rfl⟩,?_⟩
  · intro j hj; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj; exact (e i).property
  · intro x; simpa only [List.map_map,Function.comp_def] using word_coordinates (fun i => α (e i)) hB l x

open Classical in
private noncomputable def colourPart {n : ℕ} (S : Finset (Fin n)) (x : FLK.Vec n) : FLK.Vec n :=
  fun i => if i ∈ S then x i else 0

private theorem part_coordinates [DecidableEq ι] {n : ℕ} {D : Finset ι} (e : Fin n ≃ ↥D)
    (hli : LinearIndependent ℝ α) (S : Finset ι) (x : FLK.Vec n) (z : V) :
    IsPartOn α D (S : Set ι) (Fintype.linearCombination ℝ (fun i => α (e i)) x) z ↔
      z = Fintype.linearCombination ℝ (fun i => α (e i))
        (colourPart (Finset.univ.filter (fun i => (e i).val ∈ S)) x) := by
  classical
  let F := Fintype.linearCombination ℝ (fun i : Fin n => α (e i))
  have hF : Function.Injective F := (hli.comp (fun i : Fin n => (e i).val)
    (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
  have hsum (c : ι → ℝ) :
      F (colourPart (Finset.univ.filter (fun i => (e i).val ∈ S)) (fun i => c (e i))) =
        ∑ i ∈ D with i ∈ (S : Set ι), c i • α i := by
    have hh := reindex_sum (α := α) e (fun i => if i ∈ S then c i else 0)
    have hmask : colourPart (Finset.univ.filter (fun i => (e i).val ∈ S)) (fun i => c (e i)) =
        (fun i => if (e i).val ∈ S then c (e i) else 0) := by
      ext i; by_cases hi : (e i).val ∈ S <;> simp [colourPart,hi]
    rw [hmask]
    simpa [F,Finset.sum_filter,ite_smul,zero_smul] using hh
  constructor
  · rintro ⟨c,hc,hz⟩
    have hx : x = fun i => c (e i) := hF (hc.trans (reindex_sum e c).symm)
    rw [hx]
    apply hz.trans
    convert (hsum c).symm using 1 <;> congr 2 <;> ext j <;> simp
  · intro hz
    let c (j : ι) := if h : j ∈ D then x (e.symm ⟨j,h⟩) else 0
    have he : (fun i : Fin n => c (e i)) = x := by ext i; simp [c,(e i).property]
    refine ⟨c,?_,?_⟩
    · simpa only [he] using reindex_sum (α := α) e c
    · have h := hsum c; rw [he] at h
      apply hz.trans
      convert h using 1 <;> congr 2 <;> ext j <;> simp

private noncomputable def transportedCard {n : ℕ} (B : FLK.Mat n) (S : Finset (Fin n))
    (M Q : FLK.Mat n) : ℕ :=
  Set.ncard {x : FLK.Vec n | FLK.IsPosRoot B x ∧ (∀ i ∉ S, (B *ᵥ x) i = 0) ∧
    M *ᵥ (Q *ᵥ colourPart S x) = -(Q *ᵥ colourPart S x)}

private noncomputable def dualWeight {n : ℕ} (B : FLK.Mat n) (i : Fin n) : FLK.Vec n :=
  B⁻¹ *ᵥ FLK.root i

open FLKAux in
private theorem opposition_pairing {n : ℕ} {B K : FLK.Mat n}
    (hB : FLK.IsFinIrr B) (p : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K))
    (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i)) (x : FLK.Vec n) (i : Fin n) :
    (B *ᵥ (K *ᵥ x)) (p i) = (B *ᵥ x) i := by
  have hh := group_isometry hB hK (FLK.root i) x
  simp only [Matrix.neg_mulVec,hcol] at hh
  simpa only [FLK.form,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,
    FLK.root,single_dotProduct,one_mul] using hh

open FLKAux in
private theorem opposition_transport {n : ℕ} {B K : FLK.Mat n}
    (hB : FLK.IsFinIrr B) (p : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K))
    (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i)) (hKK : K*K=1)
    (hcoord : ∀ x i, (K *ᵥ x) (p i) = x i)
    {S T : Finset (Fin n)} (hST : ∀ i, p i ∈ T ↔ i ∈ S) (M Q : FLK.Mat n) :
    transportedCard B S M Q = transportedCard B T M (Q*(-K)) := by
  classical
  have hact (x : FLK.Vec n) : K *ᵥ (K *ᵥ x) = x := by rw [Matrix.mulVec_mulVec,hKK,Matrix.one_mulVec]
  have hpos {x : FLK.Vec n} (hx : FLK.IsPosRoot B x) : FLK.IsPosRoot B (K *ᵥ x) := by
    refine ⟨?_,?_⟩
    · simpa only [Matrix.neg_mulVec,neg_neg] using neg_root hB (action_root hK hx.1)
    · intro j; obtain ⟨i,rfl⟩ := p.surjective j
      rw [hcoord]; exact hx.2 i
  have hpart (x : FLK.Vec n) : colourPart T (K *ᵥ x) = K *ᵥ colourPart S x := by
    ext j
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [hcoord]
    simp [colourPart,hST,hcoord]
  let A (Z : Finset (Fin n)) (P : FLK.Mat n) := {x : FLK.Vec n | FLK.IsPosRoot B x ∧
    (∀ i ∉ Z, (B *ᵥ x) i = 0) ∧ M *ᵥ (P *ᵥ colourPart Z x) = -(P *ᵥ colourPart Z x)}
  have he (x : FLK.Vec n) : x ∈ A S Q ↔ K *ᵥ x ∈ A T (Q*(-K)) := by
    have h := opposition_pairing hB p hK hcol x
    have ht : (Q*(-K)) *ᵥ colourPart T (K *ᵥ x) = -(Q *ᵥ colourPart S x) := by
      rw [hpart,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,hact,Matrix.mulVec_neg]
    constructor
    · rintro ⟨hx,hor,hm⟩
      refine ⟨hpos hx,?_,?_⟩
      · intro j hj; obtain ⟨i,rfl⟩ := p.surjective j
        exact (h i).trans (hor i (fun hh => hj ((hST i).mpr hh)))
      · rw [ht,Matrix.mulVec_neg,hm]
    · rintro ⟨hx,hor,hm⟩
      refine ⟨hact x ▸ hpos hx,fun i hi => (h i).symm.trans (hor (p i) (fun hh => hi ((hST i).mp hh))),?_⟩
      rw [ht,Matrix.mulVec_neg,neg_neg] at hm
      simpa only [neg_neg] using congrArg Neg.neg hm
  change (A S Q).ncard = (A T (Q*(-K))).ncard
  apply Set.ncard_congr (fun x _ => K *ᵥ x)
  · exact fun x hx => (he x).mp hx
  · intro x y _ _ h
    simpa only [hact] using congrArg (fun z => K *ᵥ z) h
  · intro y hy
    exact ⟨K *ᵥ y,(he _).mpr ((hact y).symm ▸ hy),hact y⟩

open FLKAux in
private theorem permutes_simple_reflections {n : ℕ} {B K : FLK.Mat n}
    (hB : FLK.IsFinIrr B) (p : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K))
    (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i)) (i : Fin n) :
    K * FLK.sref B i = FLK.sref B (p i) * K := by
  have hh : (-K * FLK.sref B i) *ᵥ FLK.root i = FLK.root (p i) := by
    rw [← Matrix.mulVec_mulVec,simple_flip hB,Matrix.neg_mulVec,Matrix.mulVec_neg,neg_neg,hcol]
  have he := conjugate_simple hB (group_product hK (simple_inW i)) hh
  apply_fun (fun g => -(g * FLK.sref B i)) at he
  simpa only [neg_mul,mul_neg,neg_neg,mul_assoc,simple_square hB,mul_one] using he

open FLKAux in
private theorem twisted_parabolic_normal_form {n : ℕ} {B K : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (p : Equiv.Perm (Fin n))
    (hK : FLK.InW B (-K)) (hKK : K*K=1) (hinv : Function.Involutive p)
    (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i))
    (L : Finset (Fin n)) (hL : ∀ i, p i ∈ L ↔ i ∈ L) (w : FLK.Mat n) (hw : FLK.InWL B L w) :
    ∃ (J : Finset (Fin n)) (q g : FLK.Mat n), J ⊆ L ∧ (∀ i, p i ∈ J ↔ i ∈ J) ∧ FLK.InWL B L q ∧
      FLK.InWL B J g ∧ (K*g)*q = q*(K*w) ∧
      ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x = x → x = 0 := by
  classical
  have htw (S : Finset (Fin n)) (hS : ∀ i, p i ∈ S ↔ i ∈ S) {q : FLK.Mat n} (hq : FLK.InWL B S q) :
      FLK.InWL B S (K*q*K) := by
    obtain ⟨l,hl,rfl⟩ := hq
    induction l with
    | nil => simp [hKK]; exact ⟨[],by simp,by simp⟩
    | cons i l ih =>
      have hsi := parabolic_simple (B := B) ((hS i).mpr (hl i List.mem_cons_self))
      have hsl := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
      rw [List.map_cons,List.prod_cons,← mul_assoc K,permutes_simple_reflections hB p hK hcol]
      simpa only [mul_assoc] using parabolic_product hsi hsl
  induction L using Finset.strongInductionOn generalizing w with
  | _ L ih =>
    by_cases hell : ∀ x : FLK.Vec n, (∀ i ∉ L, x i = 0) → (K*w) *ᵥ x = x → x = 0
    · exact ⟨L,1,w,Finset.Subset.rfl,hL,⟨[],by simp,by simp⟩,hw,by simp,hell⟩
    push Not at hell
    obtain ⟨x,hx,hfix,hne⟩ := hell
    obtain ⟨q,hq,hdom⟩ := dominant_conjugator hB hχ L x
    obtain ⟨qi,hqi,hleft,hright⟩ := parabolic_inverse hB hq
    let y := q *ᵥ x
    let g := (K*q*K)*w*qi
    have hg : FLK.InWL B L g := parabolic_product (parabolic_product (htw L hL hq) hw) hqi
    have hgq : (K*g)*q = q*(K*w) := by
      simp only [g,mul_assoc,hleft,mul_one]
      rw [← mul_assoc K K,hKK,one_mul]
    have hy : (K*g) *ᵥ y = y := by
      rw [show y = q *ᵥ x from rfl, Matrix.mulVec_mulVec,hgq,← Matrix.mulVec_mulVec,hfix]
    have hgy : g *ᵥ y = K *ᵥ y := by
      have hh := congrArg (fun z => K *ᵥ z) hy
      rwa [Matrix.mulVec_mulVec,← mul_assoc,hKK,one_mul] at hh
    have hyne : y ≠ 0 := by
      intro h
      have hh := congrArg (fun z => qi *ᵥ z) h
      change qi *ᵥ (q *ᵥ x) = qi *ᵥ (0 : FLK.Vec n) at hh
      rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
      exact hne hh
    let L' := L.filter (fun i => (B *ᵥ y) i = 0)
    obtain ⟨hgy',hg'⟩ := parabolic_chamber_stabilizer hB hg (x := y) hdom (by
      intro i hi
      obtain ⟨j,rfl⟩ := p.surjective i
      rw [hgy,opposition_pairing hB p hK hcol]
      exact hdom j ((hL j).mp hi))
    have hKy := hgy.symm.trans hgy'
    have hstab' (i) : p i ∈ L' ↔ i ∈ L' := by
      have hh := opposition_pairing hB p hK hcol y i
      rw [hKy] at hh
      simp [L',hL,hh]
    have hlt : L' ⊂ L := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun he => ?_⟩
      have hpos := hB.1.1.dotProduct_mulVec_pos hyne
      have hzero : star y ⬝ᵥ (B *ᵥ y) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        by_cases hi : i ∈ L
        · rw [(Finset.mem_filter.mp (show i ∈ L' from he.symm ▸ hi)).2,mul_zero]
        · have h : y i = 0 := (parabolic_outside hB hq x i hi).trans (hx i hi)
          simp [h]
      exact hpos.ne' hzero
    obtain ⟨J,r,t,hJ,hstab,hr,ht,hpt,hell'⟩ := ih L' hlt hstab' g hg'
    exact ⟨J,r*q,t,Finset.Subset.trans hJ hlt.le,hstab,parabolic_product (parabolic_mono hlt.le hr) hq,ht,by
      rw [← mul_assoc,hpt,mul_assoc,hgq,mul_assoc],hell'⟩

private theorem gram_dualWeight {n : ℕ} {B : FLK.Mat n} (hB : FLK.IsFinIrr B) (i : Fin n) :
    B *ᵥ dualWeight B i = FLK.root i := by
  rw [dualWeight,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).mp hB.1.1.isUnit),Matrix.one_mulVec]

open FLKAux in
private theorem fixes_dual_weights_iff {n : ℕ} {B : FLK.Mat n} (hB : FLK.IsFinIrr B)
    {J : Finset (Fin n)} {g : FLK.Mat n} (hg : FLK.InW B g) :
    (∀ i ∈ J, g *ᵥ dualWeight B i = dualWeight B i) ↔ FLK.InWL B Jᶜ g := by
  classical
  constructor
  · intro hf
    let x := ∑ i ∈ J, dualWeight B i
    have hpair (i : Fin n) : (B *ᵥ x) i = if i ∈ J then 1 else 0 := by
      simp [x,Matrix.mulVec_sum,gram_dualWeight hB,Finset.sum_apply,FLK.root,Pi.single_apply]
    have hfix : g *ᵥ x = x := by
      rw [show x = ∑ i ∈ J, dualWeight B i from rfl,Matrix.mulVec_sum]
      exact Finset.sum_congr rfl hf
    obtain ⟨l,rfl⟩ := hg
    have hg' : FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod := ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩
    have hdom (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : 0 ≤ (B *ᵥ x) i := by
      rw [hpair]; split_ifs <;> norm_num
    have hh := (parabolic_chamber_stabilizer hB hg' (x := x) hdom (fun i hi => by rw [hfix]; exact hdom i hi)).2
    apply parabolic_mono _ hh
    intro i hi
    have hz := (Finset.mem_filter.mp hi).2
    rw [hpair] at hz
    by_contra h
    have : i ∈ J := by simpa using h
    simp [this] at hz
  · rintro ⟨l,hl,rfl⟩ i hi
    clear hg
    induction l with
    | nil => simp
    | cons j l ih =>
      have hji : j ≠ i := fun he => Finset.mem_compl.mp (hl j List.mem_cons_self) (he ▸ hi)
      rw [List.map_cons,List.prod_cons,← Matrix.mulVec_mulVec,ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)),
        sref_eq,Matrix.sub_mulVec,Matrix.one_mulVec,correction_act hB,gram_dualWeight hB]
      simp [FLK.root,Pi.single_eq_of_ne hji]

open FLKAux in
private theorem even_parabolic_block {n : ℕ} {B : FLK.Mat n} (hB : FLK.IsFinIrr B)
    {J K : Finset (Fin n)} (hK : K ⊆ J) {g : FLK.Mat n} (hg : FLK.InWL B J g)
    (hcross : ∀ i ∈ J, i ∉ K → ∀ j ∈ K, B i j = 0)
    (hfix : ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → g *ᵥ x = x → x = 0)
    (hneg : ∀ x : FLK.Vec n, g *ᵥ x = -x → x = 0) : Even K.card := by
  classical
  have hout {x : FLK.Vec n} (hx : x ∈ FLK.VL K) (i : Fin n) (hi : i ∉ K) : x i = 0 := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,hj,rfl⟩ := hz
      have hij : i ≠ j := fun he => hi (he.symm ▸ hj)
      exact Pi.single_eq_of_ne hij 1
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul r x _ hx => simp [hx]
  have hinv {x : FLK.Vec n} (hx : x ∈ FLK.VL K) : g *ᵥ x ∈ FLK.VL K := by
    obtain ⟨l,hl,rfl⟩ := hg
    clear hfix hneg
    induction l with
    | nil => simpa using hx
    | cons i l ih =>
      have hi := hl i List.mem_cons_self
      let y := (l.map (FLK.sref B)).prod *ᵥ x
      have hy : y ∈ FLK.VL K := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      change (FLK.sref B i * (l.map (FLK.sref B)).prod) *ᵥ x ∈ _
      rw [← Matrix.mulVec_mulVec,sref_eq,Matrix.sub_mulVec,Matrix.one_mulVec,correction_act hB]
      apply Submodule.sub_mem _ hy
      by_cases hik : i ∈ K
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hik,rfl⟩)
      have hz : (B *ᵥ y) i = 0 := by
        change ∑ j, B i j * y j = 0
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ K
        · rw [hcross i hi hik j hj,zero_mul]
        · rw [hout hy j hj,mul_zero]
      change ((2/B i i)*(B *ᵥ y) i) • FLK.root i ∈ FLK.VL K
      simp [hz]
  let f : Module.End ℝ (FLK.VL K) := (Matrix.toLin' g).restrict (fun x hx => hinv hx)
  by_contra he
  have hodd : Odd f.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree,finrank_VL]
    exact Nat.not_even_iff_odd.mp he
  obtain ⟨r,hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  obtain ⟨x,hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f r).mpr hr).exists_hasEigenvector
  have hact : g *ᵥ x.val = r • x.val := congrArg Subtype.val hx.apply_eq_smul
  have hne : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have hp := hB.1.1.dotProduct_mulVec_pos hne
  have hlen := group_isometry hB (parabolic_group hg) x.val x.val
  rw [hact] at hlen
  simp only [FLK.form,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hlen
  simp only [star_trivial] at hp
  have hr : r=1 ∨ r= -1 := by
    apply (sq_eq_one_iff).mp
    apply mul_right_cancel₀ hp.ne'
    nlinarith only [hlen]
  rcases hr with rfl | rfl
  · exact hne (hfix _ (fun i hi => hout x.property i (fun h => hi (hK h))) (by simpa using hact))
  · exact hne (hneg _ (by simpa using hact))

open FLKAux in
private theorem even_twisted_block {n : ℕ} {B : FLK.Mat n} (hB : FLK.IsFinIrr B)
    {E : FLK.Mat n} (p : Equiv.Perm (Fin n)) (hE : FLK.InW B (-E))
    (hcol : ∀ i, E *ᵥ FLK.root i = FLK.root (p i)) {J K : Finset (Fin n)} (hK : K ⊆ J) {g : FLK.Mat n} (hg : FLK.InWL B J g)
    (hst : ∀ i, p i ∈ K ↔ i ∈ K)
    (hcross : ∀ i ∈ J, i ∉ K → ∀ j ∈ K, B i j = 0)
    (hfix : ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (E*g) *ᵥ x = x → x = 0)
    (hneg : ∀ x : FLK.Vec n, (E*g) *ᵥ x = -x → x = 0) : Even K.card := by
  classical
  have hout {x : FLK.Vec n} (hx : x ∈ FLK.VL K) (i : Fin n) (hi : i ∉ K) : x i = 0 := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j,hj,rfl⟩ := hz
      have hij : i ≠ j := fun he => hi (he.symm ▸ hj)
      exact Pi.single_eq_of_ne hij 1
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul r x _ hx => simp [hx]
  have hinv {x : FLK.Vec n} (hx : x ∈ FLK.VL K) : g *ᵥ x ∈ FLK.VL K := by
    obtain ⟨l,hl,rfl⟩ := hg
    clear hfix hneg
    induction l with
    | nil => simpa using hx
    | cons i l ih =>
      have hi := hl i List.mem_cons_self
      let y := (l.map (FLK.sref B)).prod *ᵥ x
      have hy : y ∈ FLK.VL K := ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
      change (FLK.sref B i * (l.map (FLK.sref B)).prod) *ᵥ x ∈ _
      rw [← Matrix.mulVec_mulVec,sref_eq,Matrix.sub_mulVec,Matrix.one_mulVec,correction_act hB]
      apply Submodule.sub_mem _ hy
      by_cases hik : i ∈ K
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hik,rfl⟩)
      have hz : (B *ᵥ y) i = 0 := by
        change ∑ j, B i j * y j = 0
        apply Finset.sum_eq_zero
        intro j _
        by_cases hj : j ∈ K
        · rw [hcross i hi hik j hj,zero_mul]
        · rw [hout hy j hj,mul_zero]
      change ((2/B i i)*(B *ᵥ y) i) • FLK.root i ∈ FLK.VL K
      simp [hz]
  have hinv' {x : FLK.Vec n} (hx : x ∈ FLK.VL K) : E *ᵥ x ∈ FLK.VL K := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,hi,rfl⟩ := hz
      rw [hcol]
      exact Submodule.subset_span ⟨p i,(hst i).mpr hi,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx
  let f : Module.End ℝ (FLK.VL K) := (Matrix.toLin' (E*g)).restrict (fun x hx => by
    change (E*g) *ᵥ x ∈ _
    rw [← Matrix.mulVec_mulVec]
    exact hinv' (hinv hx))
  by_contra he
  have hodd : Odd f.charpoly.natDegree := by
    rw [LinearMap.charpoly_natDegree,finrank_VL]
    exact Nat.not_even_iff_odd.mp he
  obtain ⟨r,hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hodd
  obtain ⟨x,hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f r).mpr hr).exists_hasEigenvector
  have hact : (E*g) *ᵥ x.val = r • x.val := congrArg Subtype.val hx.apply_eq_smul
  have hne : x.val ≠ 0 := fun h => hx.2 (Subtype.ext h)
  have hp := hB.1.1.dotProduct_mulVec_pos hne
  have hlen := group_isometry hB (group_product hE (parabolic_group hg)) x.val x.val
  rw [neg_mul,Matrix.neg_mulVec,hact] at hlen
  simp only [FLK.form,Matrix.mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hlen
  simp only [star_trivial] at hp
  have hr : r=1 ∨ r= -1 := by
    apply (sq_eq_one_iff).mp
    apply mul_right_cancel₀ hp.ne'
    nlinarith only [hlen]
  rcases hr with rfl | rfl
  · exact hne (hfix _ (fun i hi => hout x.property i (fun h => hi (hK h))) (by simpa using hact))
  · exact hne (hneg _ (by simpa using hact))

open FLKAux in
private theorem twisted_support_balance {n : ℕ} (β : Fin n → V)
    (hli : LinearIndependent ℝ β) (hn : ∀ i, ‖β i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪β i, β j⟫ = -(‖β i‖ * ‖β j‖) * Real.cos (Real.pi / m))
    (hB : FLK.IsFinIrr (Matrix.gram ℝ β)) {χ : Fin n → ℤ} (hχ : FLK.IsBip (Matrix.gram ℝ β) χ)
    (p : Equiv.Perm (Fin n)) (hp : Function.Involutive p)
    (haut : ∀ i j, (diagram β).Adj (p i) (p j) ↔ (diagram β).Adj i j) (hmove : ∃ i, p i≠i)
    {E : FLK.Mat n} (hE : FLK.InW (Matrix.gram ℝ β) (-E)) (hcol : ∀ i, E *ᵥ FLK.root i=FLK.root (p i))
    (J : Finset (Fin n)) (hstab : ∀ i, p i ∈ J ↔ i ∈ J) (g : FLK.Mat n) (hg : FLK.InWL (Matrix.gram ℝ β) J g)
    (hpos : ∀ x : FLK.Vec n, (∀ i ∉ J, x i=0) → (E*g) *ᵥ x=x → x=0)
    (hneg : ∀ x : FLK.Vec n, (E*g) *ᵥ x= -x → x=0) :
    (((colourNodes χ 0).filter (fun i => p i=i)) ∩ J).card =
      (((colourNodes χ 1).filter (fun i => p i=i)) ∩ J).card := by
  classical
  let G := diagram β
  let X := (colourNodes χ 0).filter (fun i => p i=i)
  let Y := (colourNodes χ 1).filter (fun i => p i=i)
  have htree := SpectralBalance.diagram_acyclic β hli hn ha
  have hdeg := fixed_degree_bound β hli hn ha hB p haut hmove
  have hbal (H : Finset (Fin n)) (hHJ : H ⊆ J) (hH : ∀ i, p i ∈ H ↔ i ∈ H)
      (hiso : ∀ i ∈ J, ∀ j ∈ H, G.Adj j i → i ∈ H) : (X ∩ H).card = (Y ∩ H).card := by
    induction H using Finset.strongInductionOn with
    | _ H ih =>
      by_cases hex : ∃ b ∈ H, p b=b
      · obtain ⟨b,hb,hpb⟩ := hex
        let R := AdjIn β (H : Set (Fin n))
        let C := H.filter (Relation.ReflTransGen R b)
        have hmem (i) : i ∈ C ↔ i ∈ H ∧ Relation.ReflTransGen R b i := Finset.mem_filter
        have hbC := (hmem b).mpr ⟨hb,.refl⟩
        have hCH : C ⊆ H := Finset.filter_subset _ _
        have hCJ : C ⊆ J := hCH.trans hHJ
        have hstep {i j} (hi : i ∈ C) (hj : j ∈ H) (hij : G.Adj i j) : j ∈ C :=
          (hmem j).mpr ⟨hj,((hmem i).mp hi).2.tail ⟨hCH hi,hj,hij⟩⟩
        have hstable (i) : p i ∈ C ↔ i ∈ C := by
          have hf (j) (hj : j ∈ C) : p j ∈ C := by
            refine (hmem _).mpr ⟨(hH _).mpr (hCH hj),?_⟩
            have hh := ((hmem _).mp hj).2
            have hr : Relation.ReflTransGen R (p b) (p j) := by
              induction hh with
              | refl => exact .refl
              | tail hr h ih =>
                apply (ih ((hmem _).mpr ⟨h.1,hr⟩)).tail
                exact ⟨(hH _).mpr h.1,(hH _).mpr h.2.1,(haut _ _).mpr h.2.2⟩
            simpa only [hpb] using hr
          exact ⟨fun h => by simpa only [hp i] using hf (p i) h,hf i⟩
        have hclosed (i) (hi : i ∈ J) (j) (hj : j ∈ C) (hji : G.Adj j i) : i ∈ C :=
          hstep hj (hiso i hi j (hCH hj) hji) hji
        have heven := even_twisted_block hB p hE hcol hCJ hg hstable (fun i hi hni j hj => by
          by_contra h
          have hij : G.Adj i j := ⟨fun he => hni (he ▸ hj),h⟩
          exact hni (hclosed i hi j hj hij.symm)) hpos hneg
        let F := C.filter (fun i => p i=i)
        have heF : Even F.card := SpectralBalance.even_fixed_set p hp C hstable heven
        have hwalk (j) (hj : j ∈ C) : (G.induce (C : Set (Fin n))).Reachable ⟨b,hbC⟩ ⟨j,hj⟩ := by
          have aux (z) (hr : Relation.ReflTransGen R b z) :
              ∀ hz : z ∈ C, (G.induce (C : Set (Fin n))).Reachable ⟨b,hbC⟩ ⟨z,hz⟩ := by
            induction hr with
            | refl => intro _; exact .refl _
            | @tail u v hr h ih =>
              intro _
              have hu := (hmem u).mpr ⟨h.1,hr⟩
              exact (ih hu).trans (SimpleGraph.Adj.reachable (G := G.induce (C : Set (Fin n))) h.2.2)
          exact aux j ((hmem _).mp hj).2 hj
        have hconn : Connected β (F : Set (Fin n)) := by
          refine ⟨⟨b,Finset.mem_filter.mpr ⟨hbC,hpb⟩⟩,fun i hi j hj => ?_⟩
          obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
          obtain ⟨hj,hpj⟩ := Finset.mem_filter.mp hj
          have hh := SpectralBalance.fixed_reachable htree p haut C hstable hpi hpj hi hj ((hwalk i hi).symm.trans (hwalk j hj))
          induction hh with
          | refl => exact .refl
          | tail _ h ih => exact (ih (Finset.mem_filter.mpr ⟨h.1,h.2.1⟩) h.1 h.2.1).tail ⟨Finset.mem_filter.mpr ⟨h.1,h.2.1⟩,
                Finset.mem_filter.mpr ⟨h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩
        have hcols : LSC31U.AreColourClasses β F (X ∩ C) (Y ∩ C) := by
          refine ⟨?_,?_,?_,?_⟩
          · ext i; have := hχ.1 i
            simp only [F,X,Y,colourNodes,Finset.mem_union,Finset.mem_inter,Finset.mem_filter,
              Finset.mem_univ,true_and]; tauto
          · apply Finset.disjoint_left.mpr; intro i h₁ h₂
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h₁).1).1).2
            have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp h₂).1).1).2
            omega
          all_goals
            intro i hi j hj hij
            apply hχ.2 i j hij.1 hij.2
            exact ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1).2).trans
              ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).1).2).symm
        have hdegF (i) (hi : i ∈ F) : (F.filter (G.Adj i)).card ≤ 2 := by
          apply le_trans (Finset.card_le_card _) (hdeg i (Finset.mem_filter.mp hi).2)
          intro j hj
          obtain ⟨hj,had⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,had⟩,(Finset.mem_filter.mp hj).2⟩
        have hbound {S T : Finset (Fin n)} (hc : LSC31U.AreColourClasses β F S T) : F.card ≤ 2*S.card+1 := by
          have hh := SpectralBalance.edge_count_bound hconn hc
          change F.card ≤ (∑ i ∈ S, (F.filter (G.Adj i)).card) + 1 at hh
          have hsum : (∑ i ∈ S, (F.filter (G.Adj i)).card) ≤ S.card*2 := by
            calc _ ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum (fun i hi => hdegF i (hc.1 ▸ Finset.mem_union_left _ hi))
                 _ = _ := by simp
          omega
        have h₁ := hbound hcols
        have h₂ := hbound (S := Y ∩ C) (T := X ∩ C)
          ⟨(Finset.union_comm _ _).trans hcols.1,hcols.2.1.symm,hcols.2.2.2,hcols.2.2.1⟩
        have hsize := Finset.card_union_of_disjoint hcols.2.1
        rw [hcols.1] at hsize
        obtain ⟨k,hk⟩ := heF
        have heq : (X ∩ C).card=(Y ∩ C).card := by omega
        have hlt : H \ C ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun he =>
          (Finset.mem_sdiff.mp (show b ∈ H \ C from (congrArg (b ∈ ·) he).mpr hb)).2 hbC⟩
        have heq' := ih _ hlt (Finset.sdiff_subset.trans hHJ) (fun i => by simp [hH,hstable])
          (fun i hi j hj hji => by
            obtain ⟨hjH,hjC⟩ := Finset.mem_sdiff.mp hj
            exact Finset.mem_sdiff.mpr ⟨hiso i hi j hjH hji,fun hiC => hjC (hstep hiC hjH hji.symm)⟩)
        have hadd (S : Finset (Fin n)) : (S ∩ H).card = (S ∩ (H \ C)).card + (S ∩ C).card := by
          have he : (S ∩ (H \ C)) ∪ (S ∩ C) = S ∩ H := by ext i; simp; grind
          rw [← he,Finset.card_union_of_disjoint]
          exact Finset.disjoint_left.mpr (fun i h₁ h₂ => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h₁).2).2
            (Finset.mem_inter.mp h₂).2)
        rw [hadd X,hadd Y,heq,heq']
      · have hempty (e : ℤ) : ((colourNodes χ e).filter (fun i => p i=i)) ∩ H = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro i hi; obtain ⟨hf,hi⟩ := Finset.mem_inter.mp hi
          exact hex ⟨i,hi,(Finset.mem_filter.mp hf).2⟩
        rw [show X ∩ H = ∅ from hempty 0,show Y ∩ H = ∅ from hempty 1]
  exact hbal J Finset.Subset.rfl hstab (fun _ hi _ _ _ => hi)

private theorem count_on_even_runs {I : Type} [DecidableEq I] (J : Finset I) (χ : I → ℤ)
    (hχ : ∀ i, χ i=0 ∨ χ i=1) (l : List I)
    (halt : l.IsChain (fun i j => χ i ≠ χ j))
    (heven : Even (l.countP (fun i => decide (i ∈ J))))
    (hgap : ∀ a i b, l = a ++ i :: b → i ∉ J → Even (a.countP (fun j => decide (j ∈ J)))) :
    l.countP (fun i => decide (i ∈ J ∧ χ i=0)) = l.countP (fun i => decide (i ∈ J ∧ χ i=1)) := by
  match l with
  | [] => rfl
  | i :: l =>
    by_cases hi : i ∈ J
    · cases l with
      | nil => simp [hi] at heven
      | cons j t =>
        have hj : j ∈ J := by
          by_contra h
          have hh := hgap [i] j t rfl h
          simp [hi] at hh
        have hn := (List.isChain_cons_cons.mp halt).1
        have ht := count_on_even_runs J χ hχ t halt.tail.tail (by
          simp only [List.countP_cons,hi,hj,decide_true,Bool.true_eq,↓reduceIte] at heven
          rw [Nat.even_iff] at heven ⊢; omega) (by
          intro a k b he hk
          have hh := hgap (i::j::a) k b (by simp [he]) hk
          simp only [List.countP_cons,hi,hj,decide_true,Bool.true_eq,↓reduceIte] at hh
          rw [Nat.even_iff] at hh ⊢; omega)
        rcases hχ i with h | h <;> rcases hχ j with h' | h' <;>
          simp_all [List.countP_cons,add_comm,add_left_comm]
    · have ht := count_on_even_runs J χ hχ l halt.tail (by simpa [hi] using heven) (by
        intro a k b he hk
        simpa [hi] using hgap (i::a) k b (by simp [he]) hk)
      simpa [hi] using ht
termination_by l.length

open FLKAux in
private theorem no_two_heavy_path_edges {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i = 1)
    (hpath : ∀ i j : Fin n, i.val+1=j.val → 1 ≤ adjacency B χ i j)
    {a b c d : Fin n} (hab : a.val+1=b.val) (hcd : c.val+1=d.val) (hac : a.val<c.val)
    (hleft : Real.sqrt 2 ≤ adjacency B χ a b) (hright : Real.sqrt 2 ≤ adjacency B χ c d) : False := by
  classical
  let H := adjacency B χ
  let u := Real.sqrt 2
  have hu : 0 < u := Real.sqrt_pos.mpr (by norm_num)
  have huu : u*u = 2 := Real.mul_self_sqrt (by norm_num)
  have hs (i j : Fin n) : H i j = H j i := by
    by_cases h : i=j
    · rw [h]
    simp only [H,adjacency_entries hB hχ,hd,h,Ne.symm h,↓reduceIte]
    rw [show B i j = B j i from hB.1.1.isHermitian.apply j i]
  let x (i : Fin n) : ℝ := if i = a ∨ i = d then 1 else if a.val < i.val ∧ i.val < d.val then u else 0
  have hnn (i) : 0 ≤ x i := by dsimp [x]; split_ifs <;> positivity
  have hxa : x a=1 := by simp [x]
  have hxd : x d=1 := by simp [x]
  have hmid (i : Fin n) (h1 : a.val < i.val) (h2 : i.val < d.val) : x i = u := by
    change (if i=a ∨ i=d then 1 else if a.val < i.val ∧ i.val < d.val then u else 0) = u
    rw [if_neg (not_or.mpr ⟨Fin.ne_of_val_ne h1.ne',Fin.ne_of_val_ne h2.ne⟩),if_pos ⟨h1,h2⟩]
  have hxb := hmid b (by omega) (by omega)
  have hxc := hmid c (by omega) (by omega)
  have hh (i : Fin n) : 2*x i ≤ (H *ᵥ x) i := by
    have hnn' (j : Fin n) : 0 ≤ H i j * x j := mul_nonneg (adjacency_nonneg hB hχ _ _) (hnn j)
    have hsingle (j : Fin n) : H i j*x j ≤ (H *ᵥ x) i :=
      Finset.single_le_sum (s := Finset.univ) (fun j _ => hnn' j) (Finset.mem_univ _)
    by_cases hia : i=a
    · subst i; have hh := hsingle b; rw [hxb] at hh; rw [hxa]
      exact (by nlinarith only [huu,mul_le_mul_of_nonneg_right hleft hu.le] : 2*1 ≤ H a b*u) |>.trans hh
    by_cases hid : i=d
    · subst i; have hh := hsingle c; rw [hxc,hs d c] at hh; rw [hxd]
      exact (by nlinarith only [huu,mul_le_mul_of_nonneg_right hright hu.le] : 2*1 ≤ H c d*u) |>.trans hh
    by_cases hm : a.val < i.val ∧ i.val < d.val
    · have hi₀ := i.isLt
      let l : Fin n := ⟨i.val-1,by omega⟩
      let r : Fin n := ⟨i.val+1,by omega⟩
      have hli : l.val+1=i.val := by dsimp [l]; omega
      have hir : i.val+1=r.val := rfl
      have hrl : l ≠ r := Fin.ne_of_val_ne (by omega)
      have hl : u ≤ H i l*x l := by
        rw [hs i l]
        by_cases he : l=a
        · have hi : i=b := Fin.ext (by rw [he] at hli; omega)
          simpa [he,hi,hxa] using hleft
        · have hv : a.val < l.val := by have h := fun h' : l.val=a.val => he (Fin.ext h'); omega
          rw [hmid l hv (by omega)]
          simpa using mul_le_mul_of_nonneg_right (hpath l i hli) hu.le
      have hr : u ≤ H i r*x r := by
        by_cases he : r=d
        · have hi : i=c := Fin.ext (by rw [he] at hir; omega)
          simpa [he,hi,hxd] using hright
        · have hv : r.val < d.val := by have h := fun h' : r.val=d.val => he (Fin.ext h'); omega
          rw [hmid r (by omega) hv]
          simpa using mul_le_mul_of_nonneg_right (hpath i r hir) hu.le
      have hadd := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => H i j*x j)
        (Finset.subset_univ ({l,r} : Finset (Fin n))) (fun j _ _ => hnn' j)
      simp only [Finset.sum_pair hrl] at hadd
      change 2*x i ≤ ∑ j, H i j*x j
      rw [hmid i hm.1 hm.2]
      linarith
    · have hx : x i=0 := by
        change (if i=a ∨ i=d then 1 else if a.val < i.val ∧ i.val < d.val then u else 0) = 0
        rw [if_neg (not_or.mpr ⟨hia,hid⟩),if_neg hm]
      rw [hx,mul_zero]
      exact Finset.sum_nonneg (s := Finset.univ) (fun j _ => hnn' j)
  have hne : x ≠ 0 := fun he => by have h := congrFun he a; rw [hxa] at h; norm_num at h
  have hp := hB.1.1.dotProduct_mulVec_pos hne
  have hbad : x ⬝ᵥ (B *ᵥ x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    have hz := hh i
    rw [show H = adjacency B χ from rfl,adjacency_act hB hχ,hd] at hz
    exact mul_nonpos_of_nonneg_of_nonpos (hnn i) (by linarith)
  exact (not_lt_of_ge hbad) (by simpa using hp)

private theorem fixed_path_edge {n : ℕ} (p : Equiv.Perm (Fin n))
    (hstep : ∀ i j : Fin n, i.val+1=j.val → (p i).val+1=(p j).val ∨ (p j).val+1=(p i).val)
    {a b : Fin n} (hab : a.val+1=b.val) (ha : p a = a) (hb : p b = b) (i : Fin n) : p i = i := by
  by_cases he : i=a
  · simpa [he] using ha
  by_cases he' : i=b
  · simpa [he'] using hb
  have hi₁ := fun h : i.val=a.val => he (Fin.ext h)
  have hi₂ := fun h : i.val=b.val => he' (Fin.ext h)
  by_cases hlt : i.val < a.val
  · have hbn := b.isLt
    let j : Fin n := ⟨i.val+1,by omega⟩
    let k : Fin n := ⟨i.val+2,by omega⟩
    have hj : j.val=i.val+1 := rfl
    have hk : k.val=i.val+2 := rfl
    have hpj := fixed_path_edge p hstep hab ha hb j
    have hpk := fixed_path_edge p hstep hab ha hb k
    have hh := hstep i j (by omega)
    rw [hpj] at hh
    have hne : (p i).val ≠ k.val := fun h =>
      (Fin.ne_of_val_ne (by omega : i.val ≠ k.val)) (p.injective ((Fin.ext h).trans hpk.symm))
    apply Fin.ext
    omega
  · have hin := i.isLt
    let j : Fin n := ⟨i.val-1,by omega⟩
    let k : Fin n := ⟨i.val-2,by omega⟩
    have hj : j.val=i.val-1 := rfl
    have hk : k.val=i.val-2 := rfl
    have hpj := fixed_path_edge p hstep hab ha hb j
    have hpk := fixed_path_edge p hstep hab ha hb k
    have hh := hstep j i (by omega)
    rw [hpj] at hh
    have hne : (p i).val ≠ k.val := fun h =>
      (Fin.ne_of_val_ne (by omega : i.val ≠ k.val)) (p.injective ((Fin.ext h).trans hpk.symm))
    apply Fin.ext
    omega
termination_by a.val-i.val + (i.val-b.val)
decreasing_by all_goals simp_wf; all_goals omega

open FLKAux in
private theorem path_simple_of_colour_preserving_opposition {n : ℕ} (β : Fin n → V) {χ : Fin n → ℤ}
    (hn : ∀ i, ‖β i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪β i, β j⟫ = -(‖β i‖ * ‖β j‖) * Real.cos (Real.pi / m))
    (hB : FLK.IsFinIrr (Matrix.gram ℝ β)) (hχ : FLK.IsBip (Matrix.gram ℝ β) χ)
    (hpath : ∀ i j : Fin n, i.val<j.val → (⟪β i,β j⟫ ≠ 0 ↔ i.val+1=j.val))
    (p : Equiv.Perm (Fin n)) (hkeep : ∀ i, χ (p i) = χ i) (hmove : ∃ i, p i ≠ i)
    (hgraph : ∀ i j, adjacency (Matrix.gram ℝ β) χ (p i) (p j) = adjacency (Matrix.gram ℝ β) χ i j)
    (i j : Fin n) (hij : (diagram β).Adj i j) : 2 * ⟪β i,β j⟫ = -1 := by
  classical
  let B := Matrix.gram ℝ β
  let H := adjacency B χ
  have hd (i : Fin n) : B i i=1 := by
    change ⟪β i,β i⟫=1; rw [real_inner_self_eq_norm_sq,hn]; norm_num
  have hh (i j : Fin n) (hne : i ≠ j) : H i j = -(2 * ⟪β i,β j⟫) := by
    change adjacency B χ i j = _
    rw [adjacency_entries (B := B) hB hχ,if_neg hne,hd,div_one,neg_mul]
    rfl
  have hs (i j : Fin n) : H i j = H j i := by
    by_cases h : i=j
    · rw [h]
    rw [hh i j h,hh j i (Ne.symm h),real_inner_comm]
  have ha' (a b : Fin n) (hab : a.val+1=b.val) : (diagram β).Adj a b :=
    ⟨Fin.ne_of_val_ne (by omega),(hpath a b (by omega)).mpr hab⟩
  have hreg (a b : Fin n) (hab : a.val+1=b.val) : 1 ≤ H a b := by
    have ht := SpectralBalance.two_inner_le_neg_one_of_adj β hn ha (ha' a b hab)
    rw [hh a b (ha' a b hab).1]; linarith
  have hstep (a b : Fin n) (hab : a.val+1=b.val) : (p a).val+1=(p b).val ∨ (p b).val+1=(p a).val := by
    have hne := p.injective.ne (ha' a b hab).1
    have he := hgraph a b
    change H (p a) (p b) = H a b at he
    have hpos := hreg a b hab
    rw [hh _ _ hne] at he
    have h : ⟪β (p a),β (p b)⟫ ≠ 0 := by intro hz; rw [hz] at he; linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · exact Or.inl ((hpath _ _ hl).mp h)
    · exact Or.inr ((hpath _ _ hl).mp (by rwa [real_inner_comm]))
  have uniq {a b c d : Fin n} (hab : a.val+1=b.val) (hcd : c.val+1=d.val)
      (h₁ : Real.sqrt 2 ≤ H a b) (h₂ : Real.sqrt 2 ≤ H c d) : a = c := by
    rcases lt_trichotomy a.val c.val with hl | he | hg
    · exact (no_two_heavy_path_edges hB hχ hd hreg hab hcd hl h₁ h₂).elim
    · exact Fin.ext he
    · exact (no_two_heavy_path_edges hB hχ hd hreg hcd hab hg h₂ h₁).elim
  have normal (a b : Fin n) (hab : a.val+1=b.val) : 2*⟪β a,β b⟫ = -1 := by
    apply (SpectralBalance.edge_cases_of_adj β hn ha (ha' a b hab)).resolve_right
    intro h
    have h₁ : Real.sqrt 2 ≤ H a b := by rw [hh a b (ha' a b hab).1]; linarith
    have h₂ : Real.sqrt 2 ≤ H (p a) (p b) := le_trans h₁ (hgraph a b).symm.le
    rcases hstep a b hab with hl | hr
    · have hpa := uniq hl hab h₂ h₁
      have hpb : p b = b := Fin.ext (by rw [hpa] at hl; omega)
      obtain ⟨u,hu⟩ := hmove
      exact hu (fixed_path_edge p hstep hab hpa hpb u)
    · rw [hs] at h₂
      have hpb := uniq hr hab h₂ h₁
      exact hχ.2 a b (ha' a b hab).1 (ha' a b hab).2 (hpb ▸ hkeep b)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij.1) with hl | hl
  · exact normal i j ((hpath i j hl).mp hij.2)
  · rw [real_inner_comm]
    exact normal j i ((hpath j i hl).mp hij.symm.2)

open FLKAux in
private theorem balanced_path_support {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ)
    (hpath : ∀ i j : Fin n, i.val < j.val → (B i j ≠ 0 ↔ i.val+1 = j.val))
    (J : Finset (Fin n)) (g : FLK.Mat n) (hg : FLK.InWL B J g)
    (hfix : ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → g *ᵥ x = x → x = 0)
    (hneg : ∀ x : FLK.Vec n, g *ᵥ x = -x → x = 0) :
    ((colourNodes χ 0) ∩ J).card = ((colourNodes χ 1) ∩ J).card := by
  classical
  let l := List.finRange n
  have hm (i : Fin n) : i ∈ l := List.mem_finRange i
  have hnd : l.Nodup := List.nodup_finRange n
  have hchain : l.IsChain (fun i j => χ i ≠ χ j) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have h₁ : (l[k]'(by omega)).val = k := by simp [l]
    have h₂ : (l[k+1]'hk).val = k+1 := by simp [l]
    exact hχ.2 _ _ (Fin.ne_of_val_ne (by omega)) ((hpath _ _ (by omega)).mpr (by omega))
  have hcount (a : List (Fin n)) (h : a.Nodup) :
      a.countP (fun i => decide (i ∈ J)) = (a.toFinset ∩ J).card := by
    simpa only [Finset.filter_mem_eq_inter] using (h.card_eq_countP (P := fun i => i ∈ J)).symm
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hm i))
  have hev : Even J.card := even_parabolic_block hB (K := J) Finset.Subset.rfl hg
    (fun _ hi h => (h hi).elim) hfix hneg
  have he := count_on_even_runs J χ hχ.1 l hchain (by rwa [hcount l hnd,huniv,Finset.univ_inter]) (by
    intro a i b hsplit hi
    have hs := congrArg (List.map Fin.val) hsplit
    have halk : a.length = i.val := by
      have hh : a.length < l.length := by simp [hsplit]
      have hz : l[a.length]'hh = i := by simp [hsplit]
      simpa [l] using congrArg Fin.val hz
    have hp (j : Fin n) : j ∈ a ↔ j.val < i.val := by
      constructor
      · intro hj
        obtain ⟨u,hu⟩ := List.mem_iff_get.mp hj
        have hh : l[u.val]'(by simp [hsplit]; omega) = a.get u := by simp [hsplit,List.get_eq_getElem]
        have hval := congrArg Fin.val (hh.trans hu)
        simp [l] at hval
        omega
      · intro hj
        have hh : j.val < a.length := by omega
        have heq : l[j.val]'(by simp [l]) = a[j.val]'hh := by simp [hsplit,hh]
        have hz : j = a[j.val]'hh := by simpa [l] using heq
        exact hz ▸ List.getElem_mem _
    have hna : a.Nodup := by rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).1
    rw [hcount a hna]
    apply even_parabolic_block hB (fun _ h => (Finset.mem_inter.mp h).2) hg _ hfix hneg
    intro u hu hun v hv
    obtain ⟨hv',hvJ⟩ := Finset.mem_inter.mp hv
    have hlt := (hp v).mp (List.mem_toFinset.mp hv')
    have hgt : i.val < u.val := by
      by_contra! h
      rcases lt_or_eq_of_le h with hh | hh
      · exact hun (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hp u).mpr hh),hu⟩)
      · exact hi ((Fin.ext hh) ▸ hu)
    by_contra hn
    have hsym : B v u ≠ 0 := by rwa [show B v u = B u v from hB.1.1.isHermitian.apply u v]
    have := (hpath v u (by omega)).mp hsym
    omega)
  rw [← hnd.card_eq_countP (P := fun i => i ∈ J ∧ χ i=0),
      ← hnd.card_eq_countP (P := fun i => i ∈ J ∧ χ i=1),huniv] at he
  convert he using 1 <;> apply congrArg Finset.card <;> ext j <;> simp [colourNodes,and_comm]

open FLKAux in
private theorem dual_weight_transfer {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {M Q : FLK.Mat n}
    (hneg : FLK.InW B (-1)) (hM : FLK.InW B M) (hQ : FLK.InW B Q)
    (hell : ∀ x : FLK.Vec n, M *ᵥ x = x → x = 0) (S T : Finset (Fin n))
    (hbal : ∀ J : Finset (Fin n), ∀ g : FLK.Mat n, FLK.InWL B J g →
      (∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → g *ᵥ x = x → x = 0) →
      (∀ x : FLK.Vec n, g *ᵥ x = -x → x = 0) → (S ∩ J).card = (T ∩ J).card) :
    ∃ P, FLK.InW B P ∧
      (S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card + T.card ≤
      (T.filter (fun i => M *ᵥ (P *ᵥ dualWeight B i) = -(P *ᵥ dualWeight B i))).card + S.card := by
  classical
  let A := S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))
  have exists_inv (R : FLK.Mat n) (hR : FLK.InW B R) : ∃ Ri, FLK.InW B Ri ∧ Ri*R=1 ∧ R*Ri=1 := by
    obtain ⟨l,rfl⟩ := hR
    obtain ⟨Ri,hi,h₁,h₂⟩ := parabolic_inverse hB
      (show FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod from ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩)
    exact ⟨Ri,parabolic_group hi,h₁,h₂⟩
  obtain ⟨Qi,hQi,hl,hr⟩ := exists_inv Q hQ
  let w := Qi * (-M) * Q
  have hw : FLK.InW B w := group_product (group_product hQi (by simpa using group_product hneg hM)) hQ
  have hsup : FLK.InWL B Aᶜ w := by
    apply (fixes_dual_weights_iff hB hw).mp
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i) at h
    simp only [w,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,h,neg_neg]
    rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
  obtain ⟨J,p,g,hJ,hp,hg,hcon,hpos⟩ := elliptic_parabolic_representative hB hχ _ w hsup
  obtain ⟨pi',hpi,hp₁,hp₂⟩ := exists_inv p (parabolic_group hp)
  let P := Q * pi'
  have hinv : (p*Qi)*P = 1 := by simp only [P, mul_assoc, ← mul_assoc Qi, hl, one_mul, hp₂]
  have hrel : (-M)*P = P*g := by
    have hgw : pi' * g = w * pi' := by
      calc pi' * g = pi' * (g*p) * pi' := by rw [mul_assoc, mul_assoc g, hp₂, mul_one]
           _ = w*pi' := by rw [hcon,← mul_assoc,hp₁,one_mul]
    change (-M)*(Q*pi') = (Q*pi')*g
    rw [mul_assoc, hgw, ← mul_assoc Q w]
    simp [w,← mul_assoc,hr]
  have htransport (z : FLK.Vec n) : -(M *ᵥ (P *ᵥ z)) = P *ᵥ (g *ᵥ z) := by
    simpa only [← Matrix.mulVec_mulVec,Matrix.neg_mulVec] using congrArg (fun U : FLK.Mat n => U *ᵥ z) hrel
  have hno (x : FLK.Vec n) (hx : g *ᵥ x = -x) : x = 0 := by
    have hh := htransport x
    rw [hx, Matrix.mulVec_neg,neg_inj] at hh
    have hz := congrArg (fun z => (p*Qi) *ᵥ z) (hell _ hh)
    rwa [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at hz
  have heq := hbal J g hg hpos hno
  refine ⟨P,group_product hQ hpi,?_⟩
  have hAS : A ⊆ S \ J := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1,fun hj => Finset.mem_compl.mp (hJ hj) hi⟩
  have hcount := Finset.card_le_card hAS
  have hfix := (fixes_dual_weights_iff (J := Jᶜ) hB (parabolic_group hg)).mpr (by simpa using hg)
  have hT : T \ J ⊆ T.filter (fun i => M *ᵥ (P *ᵥ dualWeight B i) = -(P *ᵥ dualWeight B i)) := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
    have hh := htransport (dualWeight B i)
    rw [hfix i (Finset.mem_compl.mpr hj)] at hh
    exact Finset.mem_filter.mpr ⟨hi,by simpa only [neg_neg] using congrArg Neg.neg hh⟩
  have hcount' := Finset.card_le_card hT
  have hs := Finset.card_sdiff_add_card_inter S J
  have ht := Finset.card_sdiff_add_card_inter T J
  change A.card + T.card ≤ _
  omega

open FLKAux in
private theorem twisted_fixed_rank {n : ℕ} {B K g : FLK.Mat n}
    (hB : FLK.IsFinIrr B) (σ : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K))
    (hinv : Function.Involutive σ) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (σ i))
    {J : Finset (Fin n)} (stable : ∀ i, σ i ∈ J ↔ i ∈ J) (hg : FLK.InWL B J g)
    (pos : ∀ x : FLK.Vec n, (∀ i ∉ J, x i=0) → (K*g) *ᵥ x=x → x=0)
    (neg : ∀ x : FLK.Vec n, (K*g) *ᵥ x= -x → x=0) :
    (∀ i ∉ J, σ i=i) ∧ Module.finrank ℝ (FLK.Fix (K*g)) = Jᶜ.card := by
  classical
  have fix := (fixes_dual_weights_iff (J := Jᶜ) hB (parabolic_group hg)).mpr (by simpa using hg)
  have perm (i : Fin n) : K *ᵥ dualWeight B i=dualWeight B (σ i) := by
    apply hB.1.1.mulVec_injective
    ext j
    obtain ⟨k,rfl⟩ := σ.surjective j
    rw [opposition_pairing hB σ hK hcol,gram_dualWeight hB,gram_dualWeight hB]
    simp [FLK.root,Pi.single_apply,Equiv.apply_eq_iff_eq]
  have step (i : Fin n) (hi : i ∉ J) : (K*g) *ᵥ dualWeight B i=dualWeight B (σ i) := by
    rw [←Matrix.mulVec_mulVec,fix _ (Finset.mem_compl.mpr hi),perm]
  have stationary (i : Fin n) (hi : i ∉ J) : σ i=i := by
    have bad := neg (dualWeight B i-dualWeight B (σ i)) (by
      rw [Matrix.mulVec_sub,step i hi,step (σ i) (fun h => hi ((stable i).mp h)),hinv,neg_sub])
    have same := congrArg (fun z => B *ᵥ z) (sub_eq_zero.mp bad)
    rw [gram_dualWeight hB,gram_dualWeight hB] at same
    by_contra ne
    have := congrFun same i
    simpa [FLK.root,Pi.single_eq_of_ne (Ne.symm ne)] using this
  refine ⟨stationary,le_antisymm ?_ ?_⟩
  · let f : FLK.Fix (K*g) →ₗ[ℝ] (↥(Jᶜ : Finset (Fin n)) → ℝ) :=
      { toFun := fun x i => x.val i.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      apply Subtype.ext
      exact pos x.val (fun i hi => congrFun hx ⟨i,Finset.mem_compl.mpr hi⟩) (mem_fix.mp x.2)
    simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj
  · let w (i : (Jᶜ : Finset (Fin n))) : FLK.Fix (K*g) :=
      ⟨dualWeight B i.val,mem_fix.mpr ((step _ (Finset.mem_compl.mp i.2)).trans
        (congrArg _ (stationary i.val (Finset.mem_compl.mp i.2))))⟩
    let f := (Matrix.toLin' B).comp (FLK.Fix (K*g)).subtype
    have li : LinearIndependent ℝ (f ∘ w) := by
      have eq : f ∘ w = (Pi.basisFun ℝ (Fin n)) ∘ (Subtype.val : (Jᶜ : Finset (Fin n)) → Fin n) := by
        funext i
        change B *ᵥ dualWeight B i.val=_
        rw [gram_dualWeight hB]
        simp [FLK.root,Pi.basisFun_apply]
      rw [eq]
      exact (Pi.basisFun ℝ (Fin n)).linearIndependent.comp _ Subtype.val_injective
    simpa only [Fintype.card_coe] using (li.of_comp f).fintype_card_le_finrank

open FLKAux in
private theorem twisted_weight_transfer {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {K M Q : FLK.Mat n}
    (σ : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K)) (hKK : K*K=1)
    (hinvol : Function.Involutive σ) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (σ i)) (hM : FLK.InW B M) (hQ : FLK.InW B Q)
    (hell : ∀ x : FLK.Vec n, M *ᵥ x = x → x = 0) (S T : Finset (Fin n))
    (hSfix : ∀ i ∈ S, σ i=i) (hTfix : ∀ i ∈ T, σ i=i)
    (hbal : ∀ J : Finset (Fin n), (∀ i, σ i ∈ J ↔ i ∈ J) → ∀ g : FLK.Mat n, FLK.InWL B J g →
      (∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x = x → x = 0) →
      (∀ x : FLK.Vec n, (K*g) *ᵥ x = -x → x = 0) → (S ∩ J).card = (T ∩ J).card) :
    ∃ P, FLK.InW B P ∧
      (S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card + T.card ≤
      (T.filter (fun i => M *ᵥ (P *ᵥ dualWeight B i) = -(P *ᵥ dualWeight B i))).card + S.card := by
  classical
  let A := S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))
  have exists_inv (R : FLK.Mat n) (hR : FLK.InW B R) : ∃ Ri, FLK.InW B Ri ∧ Ri*R=1 ∧ R*Ri=1 := by
    obtain ⟨l,rfl⟩ := hR
    obtain ⟨Ri,hi,h₁,h₂⟩ := parabolic_inverse hB
      (show FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod from ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩)
    exact ⟨Ri,parabolic_group hi,h₁,h₂⟩
  obtain ⟨Qi,hQi,hl,hr⟩ := exists_inv Q hQ
  let w := K * (Qi * (-M) * Q)
  have hw : FLK.InW B w := by
    simpa only [w,mul_neg,neg_mul,mul_assoc] using group_product hK (group_product (group_product hQi hM) hQ)
  have hKw : K*w = Qi*(-M)*Q := by rw [show w = K*_ from rfl,← mul_assoc,hKK,one_mul]
  have hdual (i : Fin n) (hi : σ i=i) : K *ᵥ dualWeight B i = dualWeight B i := by
    apply hB.1.1.mulVec_injective
    ext j
    obtain ⟨a,rfl⟩ := σ.surjective j
    rw [opposition_pairing hB σ hK hcol,gram_dualWeight hB]
    simp only [FLK.root,Pi.single_apply]
    have he : σ a = i ↔ a=i := ⟨fun h => σ.injective (h.trans hi.symm),fun h => (congrArg σ h).trans hi⟩
    simp only [he]
  have hsup : FLK.InWL B Aᶜ w := by
    apply (fixes_dual_weights_iff hB hw).mp
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i) at h
    simp only [w,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,h,neg_neg]
    have hcancel : Qi *ᵥ (Q *ᵥ dualWeight B i) = dualWeight B i := by
      rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
    rw [hcancel,hdual i (hSfix i (Finset.mem_filter.mp hi).1)]
  have hstable (i) : σ i ∈ Aᶜ ↔ i ∈ Aᶜ := by
    simp only [Finset.mem_compl]
    apply not_congr
    constructor
    · intro hi; have hh := hSfix _ (Finset.mem_filter.mp hi).1
      rw [hinvol] at hh
      rwa [← hh] at hi
    · intro hi; rwa [hSfix i (Finset.mem_filter.mp hi).1]
  obtain ⟨J,p,g,hJ,hstab,hp,hg,hcon,hpos⟩ := twisted_parabolic_normal_form hB hχ σ hK hKK hinvol hcol _ hstable w hsup
  obtain ⟨pi',hpi,hp₁,hp₂⟩ := exists_inv p (parabolic_group hp)
  let P := Q * pi'
  have hinv : (p*Qi)*P = 1 := by simp only [P, mul_assoc, ← mul_assoc Qi, hl, one_mul, hp₂]
  have hrel : (-M)*P = P*(K*g) := by
    have hgw : pi' * (K*g) = (K*w) * pi' := by
      calc pi' * (K*g) = pi' * ((K*g)*p) * pi' := by rw [mul_assoc, mul_assoc (K*g), hp₂, mul_one]
           _ = (K*w)*pi' := by rw [hcon,← mul_assoc,hp₁,one_mul]
    change (-M)*(Q*pi') = (Q*pi')*(K*g)
    rw [mul_assoc, hgw, hKw]
    simp [← mul_assoc,hr]
  have htransport (z : FLK.Vec n) : -(M *ᵥ (P *ᵥ z)) = P *ᵥ ((K*g) *ᵥ z) := by
    simpa only [← Matrix.mulVec_mulVec,Matrix.neg_mulVec] using congrArg (fun U : FLK.Mat n => U *ᵥ z) hrel
  have hno (x : FLK.Vec n) (hx : (K*g) *ᵥ x = -x) : x = 0 := by
    have hh := htransport x
    rw [hx, Matrix.mulVec_neg,neg_inj] at hh
    have hz := congrArg (fun z => (p*Qi) *ᵥ z) (hell _ hh)
    rwa [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at hz
  have heq := hbal J hstab g hg hpos hno
  refine ⟨P,group_product hQ hpi,?_⟩
  have hAS : A ⊆ S \ J := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1,fun hj => Finset.mem_compl.mp (hJ hj) hi⟩
  have hcount := Finset.card_le_card hAS
  have hfix := (fixes_dual_weights_iff (J := Jᶜ) hB (parabolic_group hg)).mpr (by simpa using hg)
  have hT : T \ J ⊆ T.filter (fun i => M *ᵥ (P *ᵥ dualWeight B i) = -(P *ᵥ dualWeight B i)) := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
    have hh := htransport (dualWeight B i)
    have hkg : (K*g) *ᵥ dualWeight B i = dualWeight B i := by
      rw [← Matrix.mulVec_mulVec,hfix i (Finset.mem_compl.mpr hj),hdual i (hTfix i hi)]
    rw [hkg] at hh
    exact Finset.mem_filter.mpr ⟨hi,by simpa only [neg_neg] using congrArg Neg.neg hh⟩
  have hcount' := Finset.card_le_card hT
  have hs := Finset.card_sdiff_add_card_inter S J
  have ht := Finset.card_sdiff_add_card_inter T J
  change A.card + T.card ≤ _
  omega

open FLKAux in
private theorem twisted_neg_rank_conjugate {n : ℕ} {M N P Q : FLK.Mat n}
    (left : Q*P=1) (right : P*Q=1) (rel : (-M)*P=P*N) :
    Module.finrank ℝ (FLK.Neg M) = Module.finrank ℝ (FLK.Fix N) := by
  have back : N*Q=Q*(-M) := by
    calc N*Q = Q*((P*N)*Q) := by rw [←mul_assoc,←mul_assoc,left,one_mul]
         _ = Q*(-M) := by rw [←rel,mul_assoc (-M),right,mul_one]
  have bound {A C U T : FLK.Mat n} (inv : T*U=1) (h : C*U=U*A) :
      Module.finrank ℝ (FLK.Fix A) ≤ Module.finrank ℝ (FLK.Fix C) := by
    let f := ((Matrix.toLin' U).comp (FLK.Fix A).subtype).codRestrict (FLK.Fix C)
      (fun x => mem_fix.mpr (by
        change C *ᵥ (U *ᵥ x.val)=U *ᵥ x.val
        rw [Matrix.mulVec_mulVec,h,←Matrix.mulVec_mulVec,mem_fix.mp x.2]))
    apply LinearMap.finrank_le_finrank_of_injective (f := f)
    intro x y e
    apply Subtype.ext
    have hh := congrArg (fun z : FLK.Fix C => T *ᵥ z.val) e
    change T *ᵥ (U *ᵥ x.val)=T *ᵥ (U *ᵥ y.val) at hh
    simpa only [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec] using hh
  rw [←fix_neg]
  exact le_antisymm (bound right back) (bound left rel)

open FLKAux in
private theorem twisted_weight_absolute {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) {K M Q : FLK.Mat n}
    (σ : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K)) (hKK : K*K=1)
    (hinvol : Function.Involutive σ) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (σ i)) (hM : FLK.InW B M) (hQ : FLK.InW B Q)
    (hell : ∀ x : FLK.Vec n, M *ᵥ x = x → x = 0) (S T : Finset (Fin n))
    (hSfix : ∀ i ∈ S, σ i=i) (hTfix : ∀ i ∈ T, σ i=i)
    (hbal : ∀ J : Finset (Fin n), (∀ i, σ i ∈ J ↔ i ∈ J) → ∀ g : FLK.Mat n, FLK.InWL B J g →
      (∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x = x → x = 0) →
      (∀ x : FLK.Vec n, (K*g) *ᵥ x = -x → x = 0) → (S ∩ J).card = (T ∩ J).card)
    (disj : Disjoint S T) (cover : ∀ i, σ i=i → i ∈ S ∪ T)
    (opt : ∀ R, FLK.InW B R →
      (S.filter (fun i => M *ᵥ (R *ᵥ dualWeight B i) = -(R *ᵥ dualWeight B i))).card ≤
      (S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card) :
    2 * ((S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card : ℤ) =
      (Module.finrank ℝ (FLK.Neg M) : ℤ) + S.card - T.card := by
  classical
  let A := S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))
  have exists_inv (R : FLK.Mat n) (hR : FLK.InW B R) : ∃ Ri, FLK.InW B Ri ∧ Ri*R=1 ∧ R*Ri=1 := by
    obtain ⟨l,rfl⟩ := hR
    obtain ⟨Ri,hi,h₁,h₂⟩ := parabolic_inverse hB
      (show FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod from ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩)
    exact ⟨Ri,parabolic_group hi,h₁,h₂⟩
  obtain ⟨Qi,hQi,hl,hr⟩ := exists_inv Q hQ
  let w := K * (Qi * (-M) * Q)
  have hw : FLK.InW B w := by
    simpa only [w,mul_neg,neg_mul,mul_assoc] using group_product hK (group_product (group_product hQi hM) hQ)
  have hKw : K*w = Qi*(-M)*Q := by rw [show w = K*_ from rfl,← mul_assoc,hKK,one_mul]
  have hdual (i : Fin n) (hi : σ i=i) : K *ᵥ dualWeight B i = dualWeight B i := by
    apply hB.1.1.mulVec_injective
    ext j
    obtain ⟨a,rfl⟩ := σ.surjective j
    rw [opposition_pairing hB σ hK hcol,gram_dualWeight hB]
    simp only [FLK.root,Pi.single_apply]
    have he : σ a = i ↔ a=i := ⟨fun h => σ.injective (h.trans hi.symm),fun h => (congrArg σ h).trans hi⟩
    simp only [he]
  have hsup : FLK.InWL B Aᶜ w := by
    apply (fixes_dual_weights_iff hB hw).mp
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    change M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i) at h
    simp only [w,← Matrix.mulVec_mulVec,Matrix.neg_mulVec,h,neg_neg]
    have hcancel : Qi *ᵥ (Q *ᵥ dualWeight B i) = dualWeight B i := by
      rw [Matrix.mulVec_mulVec,hl,Matrix.one_mulVec]
    rw [hcancel,hdual i (hSfix i (Finset.mem_filter.mp hi).1)]
  have hstable (i) : σ i ∈ Aᶜ ↔ i ∈ Aᶜ := by
    simp only [Finset.mem_compl]
    apply not_congr
    constructor
    · intro hi; have hh := hSfix _ (Finset.mem_filter.mp hi).1
      rw [hinvol] at hh
      rwa [← hh] at hi
    · intro hi; rwa [hSfix i (Finset.mem_filter.mp hi).1]
  obtain ⟨J,p,g,hJ,hstab,hp,hg,hcon,hpos⟩ := twisted_parabolic_normal_form hB hχ σ hK hKK hinvol hcol _ hstable w hsup
  obtain ⟨pi',hpi,hp₁,hp₂⟩ := exists_inv p (parabolic_group hp)
  let P := Q * pi'
  have hinv : (p*Qi)*P = 1 := by simp only [P, mul_assoc, ← mul_assoc Qi, hl, one_mul, hp₂]
  have hrel : (-M)*P = P*(K*g) := by
    have hgw : pi' * (K*g) = (K*w) * pi' := by
      calc pi' * (K*g) = pi' * ((K*g)*p) * pi' := by rw [mul_assoc, mul_assoc (K*g), hp₂, mul_one]
           _ = (K*w)*pi' := by rw [hcon,← mul_assoc,hp₁,one_mul]
    change (-M)*(Q*pi') = (Q*pi')*(K*g)
    rw [mul_assoc, hgw, hKw]
    simp [← mul_assoc,hr]
  have htransport (z : FLK.Vec n) : -(M *ᵥ (P *ᵥ z)) = P *ᵥ ((K*g) *ᵥ z) := by
    simpa only [← Matrix.mulVec_mulVec,Matrix.neg_mulVec] using congrArg (fun U : FLK.Mat n => U *ᵥ z) hrel
  have hno (x : FLK.Vec n) (hx : (K*g) *ᵥ x = -x) : x = 0 := by
    have hh := htransport x
    rw [hx, Matrix.mulVec_neg,neg_inj] at hh
    have hz := congrArg (fun z => (p*Qi) *ᵥ z) (hell _ hh)
    rwa [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec,Matrix.mulVec_zero] at hz
  have hAS : A ⊆ S \ J := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hi).1,fun hj => Finset.mem_compl.mp (hJ hj) hi⟩
  have hfix := (fixes_dual_weights_iff (J := Jᶜ) hB (parabolic_group hg)).mpr (by simpa using hg)
  have hAch : S \ J ⊆ S.filter (fun i => M *ᵥ (P *ᵥ dualWeight B i) = -(P *ᵥ dualWeight B i)) := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_sdiff.mp hi
    have hh := htransport (dualWeight B i)
    have hkg : (K*g) *ᵥ dualWeight B i = dualWeight B i := by
      rw [← Matrix.mulVec_mulVec,hfix i (Finset.mem_compl.mpr hj),hdual i (hSfix i hi)]
    rw [hkg] at hh
    exact Finset.mem_filter.mpr ⟨hi,by simpa only [neg_neg] using congrArg Neg.neg hh⟩
  have hpR : P*(p*Qi)=1 := by simp only [P,mul_assoc,←mul_assoc pi',hp₁,one_mul,hr]
  have rank := twisted_neg_rank_conjugate hinv hpR hrel
  obtain ⟨stationary,dim⟩ := twisted_fixed_rank hB σ hK hinvol hcol hstab hg hpos hno
  have d : Disjoint (S \ J) (T \ J) := Finset.disjoint_left.mpr
    (fun _ hs ht => Finset.disjoint_left.mp disj (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp ht).1)
  have un : (S \ J) ∪ (T \ J) = Jᶜ := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_compl]
    constructor
    · rintro (h|h) <;> exact h.2
    · intro hi
      exact (Finset.mem_union.mp (cover _ (stationary i hi))).elim
        (fun h => Or.inl ⟨h,hi⟩) (fun h => Or.inr ⟨h,hi⟩)
  have size := Finset.card_union_of_disjoint d
  rw [un] at size
  have a := Finset.card_le_card hAS
  have b := (Finset.card_le_card hAch).trans (opt P (group_product hQ hpi))
  have bal := hbal J hstab g hg hpos hno
  have hs := Finset.card_sdiff_add_card_inter S J
  have ht := Finset.card_sdiff_add_card_inter T J
  change 2 * (A.card : ℤ) = _
  change (S \ J).card ≤ A.card at b
  omega

open FLKAux in
private theorem simple_dual_action {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hd : ∀ i, B i i = 1) (e : ℤ) (i : Fin n) :
    FLK.colProd B χ e *ᵥ dualWeight B i =
      dualWeight B i - (if χ i = e then 2 else 0 : ℝ) • FLK.root i := by
  classical
  have hw := gram_dualWeight hB i
  ext j
  rw [colour_act_at hB, hw]
  by_cases hij : j = i <;> by_cases hc : χ i = e
  · subst j; simp [FLK.root,hd,hc]
  · subst j; simp [FLK.root,hd,hc]
  · simp [FLK.root,Pi.single_eq_of_ne hij,hd,hc]
  · simp [FLK.root,Pi.single_eq_of_ne hij,hd,hc]

open FLKAux in
private theorem coxeter_part_difference {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (he : e=0 ∨ e=1) {r : FLK.Vec n}
    (hfix : FLK.colProd B χ (1-e) *ᵥ r = r) :
    (1 - FLK.colProd B χ (1-e) * FLK.colProd B χ e) *ᵥ colourPart (colourNodes χ e) r = (2:ℝ) • r := by
  classical
  let x := colourPart (colourNodes χ e) r
  have hx : Supported χ e x := by intro j hj; simp [x,colourPart,colourNodes,hj]
  have hy : Supported χ (1-e) (r-x) := by
    intro j hj
    have hje : χ j = e := by have := hχ.1 j; omega
    simp [x,colourPart,colourNodes,hje]
  have hax := (supported_actions hB hχ he hx).1
  have hby := (supported_actions hB hχ (show 1-e=0 ∨ 1-e=1 by omega) hy).1
  rw [Matrix.mulVec_sub,hfix] at hby
  change (1 - FLK.colProd B χ (1-e) * FLK.colProd B χ e) *ᵥ x = (2:ℝ) • r
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hax, Matrix.mulVec_neg,two_smul]
  abel_nf at hby ⊢
  linear_combination (norm := abel) -hby

private theorem one_sub_coxeter_injective {n : ℕ} (C : FLK.Mat n) (s : ℕ) (hs : C^s = -1) :
    Function.Injective (1-C).mulVec := by
  intro x y hxy
  have hdiff : C *ᵥ (x-y) = x-y := by
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec] at hxy
    rw [Matrix.mulVec_sub]
    linear_combination (norm := abel) -hxy
  have hp (k : ℕ) : C^k *ᵥ (x-y) = x-y := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',← Matrix.mulVec_mulVec,ih,hdiff]
  have heq := hp s
  rw [hs, Matrix.neg_mulVec, Matrix.one_mulVec] at heq
  ext i
  have hh := congrFun heq i
  change -(x i - y i) = x i - y i at hh
  linarith

open FLKAux in
private theorem displacement_injective {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (he : e=0 ∨ e=1) :
    Function.Injective (1-FLK.colProd B χ (1-e)*FLK.colProd B χ e).mulVec := by
  let a := FLK.colProd B χ e
  let b := FLK.colProd B χ (1-e)
  intro x y h
  let z := x-y
  have hz : (b*a) *ᵥ z = z := by
    change (1-b*a) *ᵥ x = (1-b*a) *ᵥ y at h
    simp only [Matrix.sub_mulVec,Matrix.one_mulVec] at h
    change (b*a) *ᵥ (x-y) = x-y
    rw [Matrix.mulVec_sub]
    linear_combination (norm := abel) -h
  have hb := congrArg (fun v => b *ᵥ v) hz
  rw [Matrix.mulVec_mulVec,← mul_assoc,show b*b=1 from colour_square hB hχ,one_mul] at hb
  have hBz : B *ᵥ z = 0 := by
    ext i
    have hh := congrFun hb i
    simp only [a,b,colour_act_at hB] at hh
    have hi := hχ.1 i
    have hc : 2/B i i ≠ 0 := div_ne_zero (by norm_num) hB.1.1.diag_pos.ne'
    by_cases h' : χ i=e
    · have h'' : χ i ≠ 1-e := by omega
      simp only [if_pos h',if_neg h'',sub_zero] at hh
      exact (mul_eq_zero.mp (by linarith : 2/B i i * (B *ᵥ z) i = 0)).resolve_left hc
    · have h'' : χ i = 1-e := by omega
      simp only [if_neg h',if_pos h'',sub_zero] at hh
      exact (mul_eq_zero.mp (by linarith : 2/B i i * (B *ᵥ z) i = 0)).resolve_left hc
  have hzero : z=0 := hB.1.1.mulVec_injective (hBz.trans (Matrix.mulVec_zero B).symm)
  exact sub_eq_zero.mp hzero

open FLKAux in
private theorem commutes_with_colour {n : ℕ} {B K : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hd : ∀ i, B i i=1) (p : Equiv.Perm (Fin n))
    (hK : FLK.InW B (-K)) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i))
    (hkeep : ∀ i, χ (p i)=χ i) (hcoord : ∀ x i, (K *ᵥ x) (p i)=x i) (e : ℤ) :
    Commute K (FLK.colProd B χ e) := by
  apply Matrix.mulVec_injective
  funext x j
  obtain ⟨i,rfl⟩ := p.surjective j
  simp only [← Matrix.mulVec_mulVec,hcoord,colour_act_at hB,hkeep,hd,opposition_pairing hB p hK hcol]

open FLKAux in
private theorem central_transport_weights {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i = 1)
    (he : e=0 ∨ e=1) (s : ℕ)
    (hs : (FLK.colProd B χ (1-e) * FLK.colProd B χ e)^s = -1) :
    ∃ A, FLK.InW B A ∧ ∀ M Q : FLK.Mat n, transportedCard B (colourNodes χ e) M Q =
      ((colourNodes χ (if Even s then 1-e else e)).filter (fun i =>
        M *ᵥ (Q *ᵥ (A *ᵥ dualWeight B i)) = -(Q *ᵥ (A *ᵥ dualWeight B i)))).card := by
  classical
  let a := FLK.colProd B χ e
  let b := FLK.colProd B χ (1-e)
  let C := b*a
  let j := s/2
  let A := C^j
  let Ai := (a*b)^j
  have haa : a*a = 1 := colour_square hB hχ
  have hbb : b*b = 1 := colour_square hB hχ
  have hga : FLK.InW B a := col_in_group hχ
  have hgb : FLK.InW B b := col_in_group hχ
  have hgA : FLK.InW B A := group_pow (group_product hgb hga) j
  have hgAi : FLK.InW B Ai := group_pow (group_product hga hgb) j
  obtain ⟨hba,hleft,hright⟩ := reflection_powers haa hbb j
  change b*Ai = A*b at hba
  change Ai*A = 1 at hleft
  change A*Ai = 1 at hright
  let d := if Even s then 1-e else e
  let U := if Even s then (1 : FLK.Mat n) else b
  have hgU : FLK.InW B U := by by_cases h : Even s <;> simp [U,h,hgb]; exact ⟨[],by simp⟩
  have hUU : U*U=1 := by by_cases h : Even s <;> simp [U,h,hbb]
  have hP : (A*U)*(U*Ai) = 1 := by rw [mul_assoc,← mul_assoc U,hUU,one_mul,hright]
  have hPi : (U*Ai)*(A*U) = 1 := by rw [mul_assoc,← mul_assoc Ai,hleft,one_mul,hUU]
  have hT : b = -((A*U)*FLK.colProd B χ d*(U*Ai)) := by
    have hbA : b*Ai = A*b := hba
    change C^s = -1 at hs
    by_cases h : Even s
    · have hl : s=j+j := by dsimp [j]; rw [Nat.even_iff] at h; omega
      have haa' : A*A = -1 := by simpa only [hl,pow_add] using hs
      simp only [U,d,if_pos h,mul_one,one_mul]
      change b = -(A*b*Ai)
      rw [mul_assoc,hbA,← mul_assoc,haa',neg_one_mul,neg_neg]
    · have hl : s=j+1+j := by dsimp [j]; rw [Nat.even_iff] at h; omega
      have hc : A*(b*a)*A = -1 := by simpa only [hl,pow_add,pow_one] using hs
      simp only [U,d,if_neg h]
      change b = -(A*b*a*(b*Ai))
      rw [hbA,mul_assoc A b a,← mul_assoc _ A b,hc,neg_one_mul,neg_neg]
  have hdual (i : Fin n) (hi : i ∈ colourNodes χ d) :
      (1-C) *ᵥ dualWeight B i = (2:ℝ) • (U *ᵥ FLK.root i) := by
    have hh := (Finset.mem_filter.mp hi).2
    by_cases hv : Even s
    · have hib : χ i = 1-e := by simpa [d,hv] using hh
      have hia : χ i ≠ e := by omega
      have hne : 1-e ≠ e := by omega
      simp [C,b,a,U,hv,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,simple_dual_action hB hd,hib,hne]
    · have hia : χ i = e := by simpa [d,hv] using hh
      have hib : χ i ≠ 1-e := by omega
      have hne : e ≠ 1-e := by omega
      simp [C,b,a,U,hv,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,simple_dual_action hB hd,
        hia,hne,Matrix.mulVec_sub,Matrix.mulVec_smul]
  have himfix (i : Fin n) (hi : i ∈ colourNodes χ d) : b *ᵥ ((A*U) *ᵥ FLK.root i) =
      (A*U) *ᵥ FLK.root i := by
    have hci := colour_root hB hχ (Finset.mem_filter.mp hi).2
    rw [hT,Matrix.neg_mulVec,Matrix.mulVec_mulVec, mul_assoc _ (U*Ai) (A*U), hPi,mul_one,
      ← Matrix.mulVec_mulVec,hci,Matrix.mulVec_neg,neg_neg]
  have hproj (i : Fin n) (hi : i ∈ colourNodes χ d) :
      colourPart (colourNodes χ e) ((A*U) *ᵥ FLK.root i) = A *ᵥ dualWeight B i := by
    apply one_sub_coxeter_injective C s hs
    rw [coxeter_part_difference hB hχ he (himfix i hi)]
    have hcomm : Commute (1-C) A := by
      apply Commute.pow_right
      exact (Commute.one_left C).sub_left (Commute.refl C)
    calc (2:ℝ) • ((A*U) *ᵥ FLK.root i) = A *ᵥ ((1-C) *ᵥ dualWeight B i) := by
           rw [hdual i hi,Matrix.mulVec_smul,← Matrix.mulVec_mulVec]
         _ = (1-C) *ᵥ (A *ᵥ dualWeight B i) := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hcomm.eq]
  refine ⟨A,hgA,fun M Q => ?_⟩
  let R := fun r : FLK.Vec n => M *ᵥ (Q *ᵥ colourPart (colourNodes χ e) r) = -(Q *ᵥ colourPart (colourNodes χ e) r)
  have hR (r : FLK.Vec n) : R (-r) ↔ R r := by
    have hh : colourPart (colourNodes χ e) (-r) = -colourPart (colourNodes χ e) r := by
      ext i; by_cases hi : i ∈ colourNodes χ e <;> simp [colourPart,hi]
    change M *ᵥ (Q *ᵥ colourPart (colourNodes χ e) (-r)) = _ ↔ _
    simp only [R,hh,Matrix.mulVec_neg,neg_neg]
    constructor <;> intro h <;> simpa only [neg_neg] using congrArg Neg.neg h
  have hc := conjugated_root_filter hB hχ b (A*U) (U*Ai) d (group_product hgA hgU)
    (group_product hgU hgAi) hP hPi hT R hR
  have hfix (x : FLK.Vec n) : (∀ i ∉ colourNodes χ e, (B *ᵥ x) i = 0) ↔ b *ᵥ x = x := by
    rw [fix_iff_pairings hB]
    have hi (i : Fin n) : i ∈ colourNodes χ (1-e) ↔ i ∉ colourNodes χ e := by
      simp only [colourNodes,Finset.mem_filter,Finset.mem_univ,true_and]
      have := hχ.1 i; omega
    simp only [hi]
  unfold transportedCard
  simp_rw [hfix]
  refine hc.trans (congrArg Finset.card ?_)
  apply Finset.filter_congr
  intro i hi
  simp only [R,hproj i hi]

open FLKAux in
private theorem opposition_transport_weights {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ} {e : ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i = 1)
    (K : FLK.Mat n) (p : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K)) (hKK : K*K=1)
    (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i)) (hcoord : ∀ x i, (K *ᵥ x) (p i)=x i)
    (hkeep : ∀ i, χ (p i)=χ i) (he : e=0 ∨ e=1) (s : ℕ)
    (hs : (FLK.colProd B χ (1-e) * FLK.colProd B χ e)^s = -K) :
    ∃ A, FLK.InW B A ∧
      (FLK.colProd B χ (1-e)).trace = -(FLK.colProd B χ (if Even s then 1-e else e) * K).trace ∧ ∀ M Q : FLK.Mat n, transportedCard B (colourNodes χ e) M Q =
      (((colourNodes χ (if Even s then 1-e else e)).filter (fun i => p i=i)).filter (fun i =>
        M *ᵥ (Q *ᵥ (A *ᵥ dualWeight B i)) = -(Q *ᵥ (A *ᵥ dualWeight B i)))).card := by
  classical
  let a := FLK.colProd B χ e
  let b := FLK.colProd B χ (1-e)
  let C := b*a
  let j := s/2
  let A := C^j
  let Ai := (a*b)^j
  have haa : a*a = 1 := colour_square hB hχ
  have hbb : b*b = 1 := colour_square hB hχ
  have hga : FLK.InW B a := col_in_group hχ
  have hgb : FLK.InW B b := col_in_group hχ
  have hgA : FLK.InW B A := group_pow (group_product hgb hga) j
  have hgAi : FLK.InW B Ai := group_pow (group_product hga hgb) j
  obtain ⟨hba,hleft,hright⟩ := reflection_powers haa hbb j
  change b*Ai = A*b at hba
  change Ai*A = 1 at hleft
  change A*Ai = 1 at hright
  let d := if Even s then 1-e else e
  let U := if Even s then (1 : FLK.Mat n) else b
  have hgU : FLK.InW B U := by by_cases h : Even s <;> simp [U,h,hgb]; exact ⟨[],by simp⟩
  have hUU : U*U=1 := by by_cases h : Even s <;> simp [U,h,hbb]
  have hP : (A*U)*(U*Ai) = 1 := by rw [mul_assoc,← mul_assoc U,hUU,one_mul,hright]
  have hPi : (U*Ai)*(A*U) = 1 := by rw [mul_assoc,← mul_assoc Ai,hleft,one_mul,hUU]
  have hT₀ : K*b = -((A*U)*FLK.colProd B χ d*(U*Ai)) := by
    have hbA : b*Ai = A*b := hba
    change C^s = -K at hs
    by_cases h : Even s
    · have hl : s=j+j := by dsimp [j]; rw [Nat.even_iff] at h; omega
      have haa' : A*A = -K := by simpa only [hl,pow_add] using hs
      simp only [U,d,if_pos h,mul_one,one_mul]
      change K*b = -(A*b*Ai)
      rw [mul_assoc,hbA,← mul_assoc,haa',neg_mul,neg_neg]
    · have hl : s=j+1+j := by dsimp [j]; rw [Nat.even_iff] at h; omega
      have hc : A*(b*a)*A = -K := by simpa only [hl,pow_add,pow_one] using hs
      simp only [U,d,if_neg h]
      change K*b = -(A*b*a*(b*Ai))
      rw [hbA,mul_assoc A b a,← mul_assoc _ A b,hc,neg_mul,neg_neg]
  have hbK := commutes_with_colour hB hd p hK hcol hkeep hcoord (1-e)
  have haK := commutes_with_colour hB hd p hK hcol hkeep hcoord e
  have hUi : Commute K U := by by_cases h : Even s <;> simp only [U,h,↓reduceIte]; exact Commute.one_right _; exact hbK
  have hcQ : Commute K (U*Ai) := hUi.mul_right ((haK.mul_right hbK).pow_right j)
  have hT : b = -((A*U)*(FLK.colProd B χ d * K)*(U*Ai)) := by
    calc b = (K*b)*K := by rw [hbK.eq,mul_assoc,hKK,mul_one]
         _ = _ := by rw [hT₀,neg_mul,mul_assoc _ (U*Ai) K,← hcQ.eq]; simp only [mul_assoc]
  have htrace : b.trace = -(FLK.colProd B χ d * K).trace := by
    rw [hT,Matrix.trace_neg,Matrix.trace_mul_comm,← mul_assoc,hPi,one_mul]
  have hdual (i : Fin n) (hi : i ∈ colourNodes χ d) :
      (1-C) *ᵥ dualWeight B i = (2:ℝ) • (U *ᵥ FLK.root i) := by
    have hh := (Finset.mem_filter.mp hi).2
    by_cases hv : Even s
    · have hib : χ i = 1-e := by simpa [d,hv] using hh
      have hia : χ i ≠ e := by omega
      have hne : 1-e ≠ e := by omega
      simp [C,b,a,U,hv,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,simple_dual_action hB hd,hib,hne]
    · have hia : χ i = e := by simpa [d,hv] using hh
      have hib : χ i ≠ 1-e := by omega
      have hne : e ≠ 1-e := by omega
      simp [C,b,a,U,hv,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,simple_dual_action hB hd,
        hia,hne,Matrix.mulVec_sub,Matrix.mulVec_smul]
  have himfix (i : Fin n) (hi : i ∈ (colourNodes χ d).filter (fun j => p j=j)) : b *ᵥ ((A*U) *ᵥ FLK.root i) =
      (A*U) *ᵥ FLK.root i := by
    obtain ⟨hic,hpi⟩ := Finset.mem_filter.mp hi
    have hci := colour_root hB hχ (Finset.mem_filter.mp hic).2
    have hfi : (FLK.colProd B χ d*K) *ᵥ FLK.root i = -FLK.root i := by rw [← Matrix.mulVec_mulVec,hcol,hpi,hci]
    rw [hT,Matrix.neg_mulVec,Matrix.mulVec_mulVec, mul_assoc _ (U*Ai) (A*U), hPi,mul_one,
      ← Matrix.mulVec_mulVec,hfi,Matrix.mulVec_neg,neg_neg]
  have hproj (i : Fin n) (hi : i ∈ (colourNodes χ d).filter (fun j => p j=j)) :
      colourPart (colourNodes χ e) ((A*U) *ᵥ FLK.root i) = A *ᵥ dualWeight B i := by
    apply displacement_injective hB hχ he
    rw [coxeter_part_difference hB hχ he (himfix i hi)]
    have hcomm : Commute (1-C) A := by
      apply Commute.pow_right
      exact (Commute.one_left C).sub_left (Commute.refl C)
    calc (2:ℝ) • ((A*U) *ᵥ FLK.root i) = A *ᵥ ((1-C) *ᵥ dualWeight B i) := by
           rw [hdual i (Finset.mem_filter.mp hi).1,Matrix.mulVec_smul,← Matrix.mulVec_mulVec]
         _ = (1-C) *ᵥ (A *ᵥ dualWeight B i) := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hcomm.eq]
  refine ⟨A,hgA,htrace,fun M Q => ?_⟩
  let R := fun r : FLK.Vec n => M *ᵥ (Q *ᵥ colourPart (colourNodes χ e) r) = -(Q *ᵥ colourPart (colourNodes χ e) r)
  have hR (r : FLK.Vec n) : R (-r) ↔ R r := by
    have hh : colourPart (colourNodes χ e) (-r) = -colourPart (colourNodes χ e) r := by
      ext i; by_cases hi : i ∈ colourNodes χ e <;> simp [colourPart,hi]
    change M *ᵥ (Q *ᵥ colourPart (colourNodes χ e) (-r)) = _ ↔ _
    simp only [R,hh,Matrix.mulVec_neg,neg_neg]
    constructor <;> intro h <;> simpa only [neg_neg] using congrArg Neg.neg h
  have hc := twisted_root_filter hB hχ K p hcol hcoord b (A*U) (U*Ai) d (group_product hgA hgU)
    (group_product hgU hgAi) hP hPi hT R hR
  have hfix (x : FLK.Vec n) : (∀ i ∉ colourNodes χ e, (B *ᵥ x) i = 0) ↔ b *ᵥ x = x := by
    rw [fix_iff_pairings hB]
    have hi (i : Fin n) : i ∈ colourNodes χ (1-e) ↔ i ∉ colourNodes χ e := by
      simp only [colourNodes,Finset.mem_filter,Finset.mem_univ,true_and]
      have := hχ.1 i; omega
    simp only [hi]
  unfold transportedCard
  simp_rw [hfix]
  refine hc.trans (congrArg Finset.card ?_)
  apply Finset.filter_congr
  intro i hi
  simp only [R,hproj i hi]

open FLKAux in
private theorem colour_opposition_trace {n : ℕ} {B K : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i=1)
    (p : Equiv.Perm (Fin n)) (hcol : ∀ i, K *ᵥ FLK.root i = FLK.root (p i))
    (hkeep : ∀ i, χ (p i)=χ i) {e : ℤ} (he : e=0 ∨ e=1) :
    (FLK.colProd B χ e * K).trace =
      ((((colourNodes χ (1-e)).filter (fun i => p i=i)).card : ℕ) : ℝ) -
      ((((colourNodes χ e).filter (fun i => p i=i)).card : ℕ) : ℝ) := by
  classical
  let A := (colourNodes χ (1-e)).filter (fun i => p i=i)
  let D := (colourNodes χ e).filter (fun i => p i=i)
  have hentry (i : Fin n) : (FLK.colProd B χ e*K) i i =
      (if i ∈ A then 1 else 0 : ℝ) - (if i ∈ D then 1 else 0) := by
    rw [← show ((FLK.colProd B χ e*K) *ᵥ FLK.root i) i = (FLK.colProd B χ e*K) i i from
      congrFun (Matrix.mulVec_single_one _ i) i,← Matrix.mulVec_mulVec,hcol,colour_act_at hB]
    rw [show (B *ᵥ FLK.root (p i)) i=B i (p i) from congrFun (Matrix.mulVec_single_one B (p i)) i]
    by_cases h : p i=i
    · have hh := hχ.1 i
      by_cases hc : χ i=e
      · have hh' : χ i ≠ 1-e := by omega
        norm_num [A,D,colourNodes,h,FLK.root,hd,hc,show e ≠ 1-e by omega]
      · have hh' : χ i=1-e := by omega
        simp [A,D,colourNodes,h,hc,hh',FLK.root,hd,show 1-e ≠ e by omega]
    · have hz : B i (p i)=0 := by
        by_contra hne
        exact hχ.2 i (p i) (Ne.symm h) hne (hkeep i).symm
      simp [A,D,h,FLK.root,Pi.single_eq_of_ne (Ne.symm h),hz]
  change (∑ i, (FLK.colProd B χ e*K) i i) = (A.card : ℝ) - (D.card : ℝ)
  simp_rw [hentry]
  simp [Finset.sum_sub_distrib]

open FLKAux in
private theorem central_path_equality {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i = 1)
    (hpath : ∀ i j : Fin n, i.val < j.val → (B i j ≠ 0 ↔ i.val+1 = j.val))
    {M P₀ P₁ : FLK.Mat n} (hneg : FLK.InW B (-1)) (hM : FLK.InW B M)
    (hell : ∀ x : FLK.Vec n, M *ᵥ x = x → x = 0)
    (h₀ : FLK.InW B P₀) (h₁ : FLK.InW B P₁)
    (hm₀ : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ 0) M Q ≤ transportedCard B (colourNodes χ 0) M P₀)
    (hm₁ : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ 1) M Q ≤ transportedCard B (colourNodes χ 1) M P₁) :
    (transportedCard B (colourNodes χ 0) M P₀ : ℤ) - (transportedCard B (colourNodes χ 1) M P₁ : ℤ) =
      ((colourNodes χ 0).card : ℤ) - ((colourNodes χ 1).card : ℤ) := by
  classical
  let X := colourNodes χ 0
  let Y := colourNodes χ 1
  obtain ⟨s,hs⟩ := central_half_power hB hχ hneg
  let d (e : ℤ) := if Even s then 1-e else e
  let H (Q : FLK.Mat n) (S : Finset (Fin n)) :=
    (S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card
  have optimum (e : ℤ) (he : e=0 ∨ e=1) (P : FLK.Mat n) (hP : FLK.InW B P)
      (hm : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ e) M Q ≤ transportedCard B (colourNodes χ e) M P) :
      ∃ R, FLK.InW B R ∧ H R (colourNodes χ (d e)) = transportedCard B (colourNodes χ e) M P ∧
        ∀ Q, FLK.InW B Q → H Q (colourNodes χ (d e)) ≤ H R (colourNodes χ (d e)) := by
    obtain ⟨A,hA,hw⟩ := central_transport_weights hB hχ hd he s (hs e he)
    have ht (Q) : transportedCard B (colourNodes χ e) M Q = H (Q*A) (colourNodes χ (d e)) := by
      simpa only [H,d,← Matrix.mulVec_mulVec] using hw M Q
    refine ⟨P*A,group_product hP hA,(ht _).symm,?_⟩
    obtain ⟨l,rfl⟩ := hA
    obtain ⟨Ai,hAi,hleft,_⟩ := parabolic_inverse hB
      (show FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod from ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩)
    intro Q hQ
    have hh := hm (Q*Ai) (group_product hQ (parabolic_group hAi))
    rwa [ht,ht,mul_assoc,hleft,mul_one] at hh
  obtain ⟨R₀,hr₀,hval₀,hmax₀⟩ := optimum 0 (Or.inl rfl) P₀ h₀ hm₀
  obtain ⟨R₁,hr₁,hval₁,hmax₁⟩ := optimum 1 (Or.inr rfl) P₁ h₁ hm₁
  have hbal (J) (g : FLK.Mat n) (hg : FLK.InWL B J g)
      (hp : ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → g *ᵥ x = x → x = 0)
      (hn : ∀ x : FLK.Vec n, g *ᵥ x = -x → x = 0) :
      ((colourNodes χ (d 0)) ∩ J).card = ((colourNodes χ (d 1)) ∩ J).card := by
    have hh := balanced_path_support hB hχ hpath J g hg hp hn
    by_cases h : Even s
    · simpa [d,h] using hh.symm
    · simpa [d,h] using hh
  obtain ⟨Q,hQ,hxy⟩ := dual_weight_transfer hB hχ hneg hM hr₀ hell _ _ hbal
  obtain ⟨P,hP,hyx⟩ := dual_weight_transfer hB hχ hneg hM hr₁ hell _ _ (fun J g hg hp hn => (hbal J g hg hp hn).symm)
  change H R₀ _ + _ ≤ H Q _ + _ at hxy
  change H R₁ _ + _ ≤ H P _ + _ at hyx
  have hupper := hmax₁ Q hQ
  have hlower := hmax₀ P hP
  have hdiff : (H R₀ (colourNodes χ (d 0)) : ℤ) - (H R₁ (colourNodes χ (d 1)) : ℤ) =
      ((colourNodes χ (d 0)).card : ℤ) - ((colourNodes χ (d 1)).card : ℤ) := by omega
  rw [← hval₀,← hval₁,hdiff]
  by_cases hev : Even s
  · obtain ⟨A,hA,hw⟩ := central_transport_weights hB hχ hd (e := 1) (Or.inr rfl) s (hs _ (Or.inr rfl))
    have hcount := hw (-1) 1
    have hor (x : FLK.Vec n) : (∀ i ∉ Y, (B *ᵥ x) i = 0) ↔ ∀ i ∈ X, (B *ᵥ x) i = 0 := by
      have hmem (i : Fin n) : i ∉ Y ↔ i ∈ X := by
        simp only [X,Y,colourNodes,Finset.mem_filter,Finset.mem_univ,true_and]
        have := hχ.1 i; omega
      simp_rw [hmem]
    change transportedCard B Y (-1) 1 = _ at hcount
    simp only [transportedCard,Matrix.neg_mulVec,Matrix.one_mulVec,and_true,hor,if_pos hev,sub_self,
      Finset.filter_true_of_mem] at hcount
    have hh := perpendicular_colour_count hB hχ hneg
    change _ = n - X.card at hh
    have hsum : X.card + Y.card = n := by
      have hdj : Disjoint X Y := Finset.disjoint_left.mpr (fun i hi hj => by
        have ha := (Finset.mem_filter.mp hi).2; have hb := (Finset.mem_filter.mp hj).2
        change χ i = 0 at ha; change χ i = 1 at hb; omega)
      have hu : X ∪ Y = Finset.univ := by
        ext i; simpa [X,Y,colourNodes] using hχ.1 i
      simpa [hu] using (Finset.card_union_of_disjoint hdj).symm
    have heq : X.card = Y.card := by
      rw [hh] at hcount
      simp only [Finset.filter_true] at hcount
      change n-X.card = X.card at hcount
      omega
    simpa [d,hev,X,Y] using (show (Y.card : ℤ)-(X.card : ℤ) = (X.card : ℤ)-(Y.card : ℤ) by omega)
  · simp [d,hev]

open FLKAux in
private theorem fixed_opposition_equality {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i = 1)
    {K : FLK.Mat n} (p : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K)) (hKK : K*K=1)
    (hinvol : Function.Involutive p) (hcol : ∀ i, K *ᵥ FLK.root i=FLK.root (p i))
    (hcoord : ∀ x i, (K *ᵥ x) (p i)=x i) (hkeep : ∀ i, χ (p i)=χ i)
    (s : ℕ) (hs : ∀ e : ℤ, e=0 ∨ e=1 → (FLK.colProd B χ (1-e) * FLK.colProd B χ e)^s = -K)
    (hgraphbal : ∀ J : Finset (Fin n), (∀ i, p i ∈ J ↔ i ∈ J) → ∀ g : FLK.Mat n, FLK.InWL B J g →
      (∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x=x → x=0) →
      (∀ x : FLK.Vec n, (K*g) *ᵥ x= -x → x=0) →
      (((colourNodes χ 0).filter (fun i => p i=i)) ∩ J).card = (((colourNodes χ 1).filter (fun i => p i=i)) ∩ J).card)
    {M P₀ P₁ : FLK.Mat n} (hM : FLK.InW B M)
    (hell : ∀ x : FLK.Vec n, M *ᵥ x = x → x = 0)
    (h₀ : FLK.InW B P₀) (h₁ : FLK.InW B P₁)
    (hm₀ : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ 0) M Q ≤ transportedCard B (colourNodes χ 0) M P₀)
    (hm₁ : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ 1) M Q ≤ transportedCard B (colourNodes χ 1) M P₁) :
    (transportedCard B (colourNodes χ 0) M P₀ : ℤ) - (transportedCard B (colourNodes χ 1) M P₁ : ℤ) =
      ((colourNodes χ 0).card : ℤ) - ((colourNodes χ 1).card : ℤ) := by
  classical
  let X := colourNodes χ 0
  let Y := colourNodes χ 1
  let S (l : ℤ) := (colourNodes χ l).filter (fun i => p i=i)
  let d (e : ℤ) := if Even s then 1-e else e
  let H (Q : FLK.Mat n) (S : Finset (Fin n)) :=
    (S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card
  have optimum (e : ℤ) (he : e=0 ∨ e=1) (P : FLK.Mat n) (hP : FLK.InW B P)
      (hm : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ e) M Q ≤ transportedCard B (colourNodes χ e) M P) :
      ∃ R, FLK.InW B R ∧ H R (S (d e)) = transportedCard B (colourNodes χ e) M P ∧
        ∀ Q, FLK.InW B Q → H Q (S (d e)) ≤ H R (S (d e)) := by
    obtain ⟨A,hA,_,hw⟩ := opposition_transport_weights hB hχ hd K p hK hKK hcol hcoord hkeep he s (hs e he)
    have ht (Q) : transportedCard B (colourNodes χ e) M Q = H (Q*A) (S (d e)) := by
      simpa only [H,d,← Matrix.mulVec_mulVec] using hw M Q
    refine ⟨P*A,group_product hP hA,(ht _).symm,?_⟩
    obtain ⟨l,rfl⟩ := hA
    obtain ⟨Ai,hAi,hleft,_⟩ := parabolic_inverse hB
      (show FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod from ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩)
    intro Q hQ
    have hh := hm (Q*Ai) (group_product hQ (parabolic_group hAi))
    rwa [ht,ht,mul_assoc,hleft,mul_one] at hh
  obtain ⟨R₀,hr₀,hval₀,hmax₀⟩ := optimum 0 (Or.inl rfl) P₀ h₀ hm₀
  obtain ⟨R₁,hr₁,hval₁,hmax₁⟩ := optimum 1 (Or.inr rfl) P₁ h₁ hm₁
  have hbal (J) (hJ : ∀ i, p i ∈ J ↔ i ∈ J) (g : FLK.Mat n) (hg : FLK.InWL B J g)
      (hp : ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x = x → x = 0)
      (hn : ∀ x : FLK.Vec n, (K*g) *ᵥ x = -x → x = 0) :
      ((S (d 0)) ∩ J).card = ((S (d 1)) ∩ J).card := by
    have hh := hgraphbal J hJ g hg hp hn
    by_cases h : Even s
    · simpa [S,d,h] using hh.symm
    · simpa [S,d,h] using hh
  have hf (e : ℤ) (i) (hi : i ∈ S e) : p i=i := (Finset.mem_filter.mp hi).2
  obtain ⟨Q,hQ,hxy⟩ := twisted_weight_transfer hB hχ p hK hKK hinvol hcol hM hr₀ hell _ _ (hf _) (hf _) hbal
  obtain ⟨P,hP,hyx⟩ := twisted_weight_transfer hB hχ p hK hKK hinvol hcol hM hr₁ hell _ _ (hf _) (hf _) (fun J hJ g hg hp hn => (hbal J hJ g hg hp hn).symm)
  change H R₀ _ + _ ≤ H Q _ + _ at hxy
  change H R₁ _ + _ ≤ H P _ + _ at hyx
  have hupper := hmax₁ Q hQ
  have hlower := hmax₀ P hP
  have hdiff : (H R₀ (S (d 0)) : ℤ) - (H R₁ (S (d 1)) : ℤ) =
      ((S (d 0)).card : ℤ) - ((S (d 1)).card : ℤ) := by omega
  rw [← hval₀,← hval₁,hdiff]
  obtain ⟨_,_,htr,_⟩ := opposition_transport_weights hB hχ hd K p hK hKK hcol hcoord hkeep
    (e := 0) (Or.inl rfl) s (hs _ (Or.inl rfl))
  have idtrace := colour_opposition_trace (K := 1) hB hχ hd (Equiv.refl _) (fun i => Matrix.one_mulVec _) (fun _ => rfl)
    (e := 1) (Or.inr rfl)
  simp only [mul_one,Equiv.refl_apply,Finset.filter_true,sub_self] at idtrace
  have hh := colour_opposition_trace hB hχ hd p hcol hkeep (e := d 0) (by dsimp [d]; split <;> norm_num)
  have hc : 1-d 0 = d 1 := by dsimp [d]; split <;> norm_num
  rw [hc] at hh
  change (FLK.colProd B χ (1-0)).trace = -(FLK.colProd B χ (d 0)*K).trace at htr
  rw [sub_zero,idtrace,hh] at htr
  have hreal : ((S (d 0)).card : ℝ) - ((S (d 1)).card : ℝ) =
      ((colourNodes χ 0).card : ℝ) - ((colourNodes χ 1).card : ℝ) := by
    change _ = -(((S (d 1)).card : ℝ)-((S (d 0)).card : ℝ)) at htr
    linarith
  exact_mod_cast hreal

open FLKAux in
private theorem fixed_opposition_sum {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (hB : FLK.IsFinIrr B) (hχ : FLK.IsBip B χ) (hd : ∀ i, B i i = 1)
    {K : FLK.Mat n} (p : Equiv.Perm (Fin n)) (hK : FLK.InW B (-K)) (hKK : K*K=1)
    (hinvol : Function.Involutive p) (hcol : ∀ i, K *ᵥ FLK.root i=FLK.root (p i))
    (hcoord : ∀ x i, (K *ᵥ x) (p i)=x i) (hkeep : ∀ i, χ (p i)=χ i)
    (s : ℕ) (hs : ∀ e : ℤ, e=0 ∨ e=1 → (FLK.colProd B χ (1-e) * FLK.colProd B χ e)^s = -K)
    (hgraphbal : ∀ J : Finset (Fin n), (∀ i, p i ∈ J ↔ i ∈ J) → ∀ g : FLK.Mat n, FLK.InWL B J g →
      (∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x=x → x=0) →
      (∀ x : FLK.Vec n, (K*g) *ᵥ x= -x → x=0) →
      (((colourNodes χ 0).filter (fun i => p i=i)) ∩ J).card = (((colourNodes χ 1).filter (fun i => p i=i)) ∩ J).card)
    {M P₀ P₁ : FLK.Mat n} (hM : FLK.InW B M)
    (hell : ∀ x : FLK.Vec n, M *ᵥ x = x → x = 0)
    (h₀ : FLK.InW B P₀) (h₁ : FLK.InW B P₁)
    (hm₀ : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ 0) M Q ≤ transportedCard B (colourNodes χ 0) M P₀)
    (hm₁ : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ 1) M Q ≤ transportedCard B (colourNodes χ 1) M P₁) :
    transportedCard B (colourNodes χ 0) M P₀ + transportedCard B (colourNodes χ 1) M P₁ =
      Module.finrank ℝ (FLK.Neg M) := by
  classical
  let X := colourNodes χ 0
  let Y := colourNodes χ 1
  let S (l : ℤ) := (colourNodes χ l).filter (fun i => p i=i)
  let d (e : ℤ) := if Even s then 1-e else e
  let H (Q : FLK.Mat n) (S : Finset (Fin n)) :=
    (S.filter (fun i => M *ᵥ (Q *ᵥ dualWeight B i) = -(Q *ᵥ dualWeight B i))).card
  have optimum (e : ℤ) (he : e=0 ∨ e=1) (P : FLK.Mat n) (hP : FLK.InW B P)
      (hm : ∀ Q, FLK.InW B Q → transportedCard B (colourNodes χ e) M Q ≤ transportedCard B (colourNodes χ e) M P) :
      ∃ R, FLK.InW B R ∧ H R (S (d e)) = transportedCard B (colourNodes χ e) M P ∧
        ∀ Q, FLK.InW B Q → H Q (S (d e)) ≤ H R (S (d e)) := by
    obtain ⟨A,hA,_,hw⟩ := opposition_transport_weights hB hχ hd K p hK hKK hcol hcoord hkeep he s (hs e he)
    have ht (Q) : transportedCard B (colourNodes χ e) M Q = H (Q*A) (S (d e)) := by
      simpa only [H,d,← Matrix.mulVec_mulVec] using hw M Q
    refine ⟨P*A,group_product hP hA,(ht _).symm,?_⟩
    obtain ⟨l,rfl⟩ := hA
    obtain ⟨Ai,hAi,hleft,_⟩ := parabolic_inverse hB
      (show FLK.InWL B Finset.univ (l.map (FLK.sref B)).prod from ⟨l,fun _ _ => Finset.mem_univ _,rfl⟩)
    intro Q hQ
    have hh := hm (Q*Ai) (group_product hQ (parabolic_group hAi))
    rwa [ht,ht,mul_assoc,hleft,mul_one] at hh
  obtain ⟨R₀,hr₀,hval₀,hmax₀⟩ := optimum 0 (Or.inl rfl) P₀ h₀ hm₀
  obtain ⟨R₁,hr₁,hval₁,hmax₁⟩ := optimum 1 (Or.inr rfl) P₁ h₁ hm₁
  have hbal (J) (hJ : ∀ i, p i ∈ J ↔ i ∈ J) (g : FLK.Mat n) (hg : FLK.InWL B J g)
      (hp : ∀ x : FLK.Vec n, (∀ i ∉ J, x i = 0) → (K*g) *ᵥ x = x → x = 0)
      (hn : ∀ x : FLK.Vec n, (K*g) *ᵥ x = -x → x = 0) :
      ((S (d 0)) ∩ J).card = ((S (d 1)) ∩ J).card := by
    have hh := hgraphbal J hJ g hg hp hn
    by_cases h : Even s
    · simpa [S,d,h] using hh.symm
    · simpa [S,d,h] using hh
  have hf (e : ℤ) (i) (hi : i ∈ S e) : p i=i := (Finset.mem_filter.mp hi).2
  have cover (i : Fin n) (hi : p i=i) : i ∈ S (d 0) ∪ S (d 1) := by
    have binary := hχ.1 i
    by_cases h : Even s <;> rcases binary with b|b <;> simp [S,d,h,colourNodes,b,hi]
  have disj : Disjoint (S (d 0)) (S (d 1)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have a := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
    have b := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    by_cases h : Even s <;> simp [d,h] at a b <;> omega
  have a := twisted_weight_absolute hB hχ p hK hKK hinvol hcol hM hr₀ hell _ _ (hf _) (hf _) hbal disj cover hmax₀
  have b := twisted_weight_absolute hB hχ p hK hKK hinvol hcol hM hr₁ hell _ _ (hf _) (hf _)
    (fun J hJ g hg hp hn => (hbal J hJ g hg hp hn).symm) disj.symm
    (fun i hi => Finset.union_comm (S (d 0)) (S (d 1)) ▸ cover i hi) hmax₁
  change 2*(H R₀ (S (d 0)) : ℤ) = _ at a
  change 2*(H R₁ (S (d 1)) : ℤ) = _ at b
  omega

private theorem transportedCard_eq [DecidableEq ι] {n : ℕ} {D : Finset ι} (e : Fin n ≃ ↥D)
    (hli : LinearIndependent ℝ α) (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun i => α (e i))))
    (S : Finset ι) (M Q : FLK.Mat n) (v q : Module.End ℝ V)
    (hM : ∀ x, Fintype.linearCombination ℝ (fun i => α (e i)) (M *ᵥ x) =
        v (Fintype.linearCombination ℝ (fun i => α (e i)) x))
    (hQ : ∀ x, Fintype.linearCombination ℝ (fun i => α (e i)) (Q *ᵥ x) =
        q (Fintype.linearCombination ℝ (fun i => α (e i)) x)) :
    transportedCard (Matrix.gram ℝ (fun i => α (e i))) (Finset.univ.filter (fun i => (e i).val ∈ S)) M Q =
      Set.ncard {a : V | IsPosRootIn α D a ∧ (∀ j ∈ D, j ∉ (S : Set ι) → ⟪a, α j⟫ = 0) ∧
        ∀ z, IsPartOn α D (S : Set ι) a z → v (q z) = -(q z)} := by
  classical
  let β := fun i : Fin n => α (e i)
  let B := Matrix.gram ℝ β
  let F := Fintype.linearCombination ℝ β
  let T := Finset.univ.filter (fun i => (e i).val ∈ S)
  have hF : Function.Injective F := (hli.comp (fun i : Fin n => (e i).val)
    (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
  have ho (x : FLK.Vec n) : (∀ i ∉ T, (B *ᵥ x) i = 0) ↔
      ∀ j ∈ D, j ∉ (S : Set ι) → ⟪F x, α j⟫ = 0 := by
    have hpair (i) : (B *ᵥ x) i = ⟪F x, α (e i)⟫ := (gram_pair β i x).trans (real_inner_comm _ _)
    constructor
    · intro h j hj hs
      let i := e.symm ⟨j,hj⟩
      have he : (e i).val = j := by simp [i]
      have hp := h i (by intro hm; exact hs (he ▸ (Finset.mem_filter.mp hm).2))
      rwa [hpair,he] at hp
    · intro h i hi
      exact (hpair i).trans (h _ (e i).property (fun hs => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)))
  have hn (x : FLK.Vec n) : M *ᵥ (Q *ᵥ colourPart T x) = -(Q *ᵥ colourPart T x) ↔
      ∀ z, IsPartOn α D (S : Set ι) (F x) z → v (q z) = -(q z) := by
    have he : M *ᵥ (Q *ᵥ colourPart T x) = -(Q *ᵥ colourPart T x) ↔
        v (q (F (colourPart T x))) = -(q (F (colourPart T x))) := by
      rw [← hF.eq_iff]
      change F (M *ᵥ (Q *ᵥ colourPart T x)) = F (-(Q *ᵥ colourPart T x)) ↔ _
      rw [show F (M *ᵥ (Q *ᵥ colourPart T x)) = v (F (Q *ᵥ colourPart T x)) from hM _,
        map_neg,show F (Q *ᵥ colourPart T x) = q (F (colourPart T x)) from hQ _]
    exact ⟨fun h z hz => (part_coordinates e hli S x z |>.mp hz) ▸ he.mp h,
      fun h => he.mpr (h _ ((part_coordinates e hli S x _).mpr rfl))⟩
  apply Set.ncard_congr (fun x _ => F x)
  · intro x hx
    exact ⟨(positive_coordinates e hli hB _).mpr ⟨x,hx.1,rfl⟩,(ho x).mp hx.2.1,(hn x).mp hx.2.2⟩
  · exact fun _ _ _ _ he => hF he
  · rintro a ⟨ha,hor,hneg⟩
    obtain ⟨x,hx,rfl⟩ := (positive_coordinates e hli hB a).mp ha
    exact ⟨x,⟨hx,(ho x).mpr hor,(hn x).mpr hneg⟩,rfl⟩

private theorem hasNeg_of_coordinates {n : ℕ} {D : Finset ι} (e : Fin n ≃ ↥D)
    (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun i => α (e i))))
    (hneg : FLK.InW (Matrix.gram ℝ (fun i => α (e i))) (-1)) : LSC31U.HasNegOneIn α D := by
  obtain ⟨g,hg,hm⟩ := word_of_coordinates e hB hneg
  refine ⟨g,hg,fun z hz => ?_⟩
  induction hz using Submodule.span_induction with
  | mem a ha' =>
    obtain ⟨j,hj,rfl⟩ := ha'
    let i := e.symm ⟨j,hj⟩
    have he : (e i).val = j := by simp [i]
    have hh := hm (FLK.root i)
    rw [Matrix.neg_mulVec,Matrix.one_mulVec,map_neg] at hh
    simpa [FLK.root,he] using hh.symm
  | zero => simp
  | add x y _ _ hx hy => simp [hx,hy,add_comm]
  | smul r x _ hx => simp [hx]

/-- Two excess vertices of one colour force negation to belong to the parabolic group. -/
theorem negation_of_colour_gap [DecidableEq ι] {C X Y : Finset ι}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hc : Connected α (C : Set ι)) (hcols : LSC31U.AreColourClasses α C X Y)
    (hsize : X.card+2 ≤ Y.card) : LSC31U.HasNegOneIn α C := by
  classical
  let n := Fintype.card ↥C
  let e : Fin n ≃ ↥C := (Fintype.equivFin _).symm
  let f (i : Fin n) : ι := (e i).val
  let β := α ∘ f
  let B := Matrix.gram ℝ β
  let χ (i : Fin n) : ℤ := if f i ∈ X then 0 else 1
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hB : FLK.IsFinIrr B := connected_gram e hli hn ha hc
  have hpart (i : Fin n) : f i ∉ X ↔ f i ∈ Y := by
    have hh : f i ∈ X ∪ Y := hcols.1 ▸ (e i).property
    exact ⟨Finset.mem_union.mp hh |>.resolve_left, fun hy hx => Finset.disjoint_left.mp hcols.2.1 hx hy⟩
  have hχ : FLK.IsBip B χ := reindexed_colouring e hcols
  have count (a : ℤ) (S : Finset ι) (hs : S ⊆ C) (hm : ∀ i, χ i = a ↔ f i ∈ S) :
      (FLKAux.colourNodes χ a).card = S.card := by
    apply Finset.card_bij (fun i _ => f i)
    · intro i hi; exact (hm i).mp (Finset.mem_filter.mp hi).2
    · exact fun _ _ _ _ he => hf he
    · intro j hj
      let i := e.symm ⟨j,hs hj⟩
      have hi : f i = j := by simp [i,f]
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm i).mpr (hi ▸ hj)⟩,hi⟩
  have hx := count 0 X (hcols.1 ▸ Finset.subset_union_left) (fun i => by by_cases h : f i ∈ X <;> simp [χ,h])
  have hy := count 1 Y (hcols.1 ▸ Finset.subset_union_right) (fun i => by
    rw [← hpart]; by_cases h : f i ∈ X <;> simp [χ,h])
  exact hasNeg_of_coordinates e hB (matrix_neg_of_colour_gap β (hli.comp f hf) (fun i => hn (f i))
    (fun i j hij => ha _ _ (hf.ne hij)) hB χ hχ (by omega))

end OppositionCount.PerpendicularCount

namespace OppositionCount

open L65C31

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} {α : ι → V}

private theorem sref_twice (a x : V) : sref a (sref a x) = x := by
  by_cases ha : a = 0
  · simp [ha, sref]
  have haa : ⟪a, a⟫ ≠ 0 := fun h => ha (inner_self_eq_zero.mp h)
  change x - _ • a - (2 * ⟪a, x - _ • a⟫ / ⟪a, a⟫) • a = x
  rw [inner_sub_right, real_inner_smul_right]
  have h : 2 * (⟪a, x⟫ - 2 * ⟪a, x⟫ / ⟪a, a⟫ * ⟪a, a⟫) / ⟪a, a⟫ =
      -(2 * ⟪a, x⟫ / ⟪a, a⟫) := by field_simp; ring
  rw [h, neg_smul]
  abel

private theorem inW_inverse {S : Set ι} {g : Module.End ℝ V} (hg : InW α S g) :
    ∃ q, InW α S q ∧ g * q = 1 ∧ q * g = 1 := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => exact ⟨1, ⟨[], by simp, rfl⟩, by simp, by simp⟩
  | cons i l ih =>
    obtain ⟨q, ⟨k, hk, rfl⟩, hf, hb⟩ := ih (fun j hj => hl j (by simp [hj]))
    have hi := hl i List.mem_cons_self
    have hs : sref (α i) * sref (α i) = 1 := by ext x; exact sref_twice _ _
    refine ⟨_, ⟨k ++ [i], ?_, rfl⟩, ?_, ?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hk j hj
      · exact (List.mem_singleton.mp hj).symm ▸ hi
    · simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc _ _ (sref (α i)), hf, one_mul, hs]
    · simp only [List.map_cons, List.prod_cons, List.map_append, List.prod_append,
        List.map_nil, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (sref (α i)), hs, one_mul, hb]

private theorem inW_span {S : Set ι} {g : Module.End ℝ V} (hg : InW α S g)
    {x : V} (hx : x ∈ Submodule.span ℝ (α '' S)) :
    g x ∈ Submodule.span ℝ (α '' S) := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => exact hx
  | cons i l ih =>
    change _ - _ • α i ∈ _
    apply Submodule.sub_mem
    · exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hl i List.mem_cons_self, rfl⟩)

private theorem posRoot_ne_zero {D : Finset ι} {a : V} (ha : IsPosRootIn α D a)
    (hα : ∀ i ∈ D, α i ≠ 0) : a ≠ 0 := by
  obtain ⟨⟨g, hg, i, hi, rfl⟩, _⟩ := ha
  obtain ⟨q, _, _, hq⟩ := inW_inverse hg
  intro h
  apply hα i hi
  simpa [Module.End.mul_apply, h] using (DFunLike.congr_fun hq (α i)).symm

/-- A positive class maximum supplies a nonzero vector in the negative eigenspace
of the original element on the parabolic span. -/
theorem exists_neg_eigenvector_of_nMax_ne_zero {D : Finset ι} {X : Set ι}
    {v : Module.End ℝ V} (hα : ∀ i ∈ D, α i ≠ 0) (hn : nMax α D X v ≠ 0) :
    ∃ x ∈ Submodule.span ℝ (α '' (D : Set ι)), x ≠ 0 ∧ v x = -x := by
  classical
  have hex : ∃ w, ConjIn α (D : Set ι) v w ∧ NCount α D X w ≠ 0 := by
    by_contra! h
    apply hn
    apply Nat.eq_zero_of_le_zero
    unfold nMax
    apply csSup_le'
    rintro k ⟨w, hw, rfl⟩
    simp [h w hw]
  obtain ⟨w, ⟨g, hg, hw⟩, hcount⟩ := hex
  obtain ⟨q, hq, hforward, hback⟩ := inW_inverse hg
  obtain ⟨a, ha, horth, hneg⟩ :=
    Set.nonempty_of_ncard_ne_zero hcount
  obtain ⟨c, hc, _⟩ := ha.2
  let x := ∑ i ∈ D with i ∈ X, c i • α i
  have hpart : IsPartOn α D X a x := ⟨c, hc, rfl⟩
  have hx : x ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩)
  have hxne : x ≠ 0 := by
    intro hx0
    apply posRoot_ne_zero ha hα
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪a, a⟫ = ⟪a, ∑ i ∈ D, c i • α i⟫ := congrArg (fun z : V => ⟪a, z⟫) hc
      _ = ∑ i ∈ D, ⟪a, c i • α i⟫ := inner_sum _ _ _
      _ = ∑ i ∈ D with i ∈ X, ⟪a, c i • α i⟫ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hiX : i ∈ X
        · simp [hiX]
        · simp [hiX, real_inner_smul_right, horth i hi hiX]
      _ = ⟪a, x⟫ := (inner_sum _ _ _).symm
      _ = 0 := by simp [hx0]
  have hgq (z : V) : g (q z) = z := DFunLike.congr_fun hforward z
  have hqg (z : V) : q (g z) = z := DFunLike.congr_fun hback z
  refine ⟨q x, inW_span hq hx, fun hz => hxne (by rw [← hgq x, hz, map_zero]), ?_⟩
  have h := congrArg q (DFunLike.congr_fun hw (q x))
  change q (w (g (q x))) = q (g (v (q x))) at h
  simpa only [hgq, hqg, hneg x hpart, map_neg] using h.symm

private theorem sref_norm (a z : V) : ‖sref a z‖ = ‖z‖ := by
  have heq : sref a z = -((ℝ ∙ a).reflection z) := by
    rw [Submodule.reflection_singleton_apply]
    change z - (2 * ⟪a, z⟫ / ⟪a, a⟫) • a = _
    rw [real_inner_self_eq_norm_sq, neg_sub, two_smul, ← add_smul]
    congr 2
    change 2 * ⟪a, z⟫ / ‖a‖ ^ 2 = ⟪a, z⟫ / ‖a‖ ^ 2 + ⟪a, z⟫ / ‖a‖ ^ 2
    ring
  rw [heq, norm_neg, LinearIsometryEquiv.norm_map]

private theorem inW_norm {S : Set ι} {v : Module.End ℝ V} (hv : InW α S v)
    (x : V) : ‖v x‖ = ‖x‖ := by
  obtain ⟨l, hl, rfl⟩ := hv
  clear hl
  induction l with
  | nil => rfl
  | cons i l ih => exact (sref_norm _ _).trans ih

private theorem parabolic_finrank (D : Finset ι) (hli : LinearIndependent ℝ α) :
    Module.finrank ℝ (Submodule.span ℝ (α '' (D : Set ι))) = D.card := by
  classical
  have hh := finrank_span_eq_card (hli.comp (fun i : D => (i : ι)) Subtype.val_injective)
  have hrange : Set.range (α ∘ fun i : D => (i : ι)) = α '' (D : Set ι) := by
    ext z
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨i, hi, hz⟩ => ⟨⟨i, hi⟩, hz⟩⟩
  exact (congrArg (fun s : Set V => Module.finrank ℝ (Submodule.span ℝ s)) hrange.symm).trans
    (hh.trans (Fintype.card_coe D))

private theorem even_finrank_of_no_real_eigenvectors [FiniteDimensional ℝ V]
    (f : Module.End ℝ V) (hiso : ∀ x, ‖f x‖ = ‖x‖)
    (hp : ∀ x, f x = x → x = 0) (hm : ∀ x, f x = -x → x = 0) :
    Even (Module.finrank ℝ V) := by
  by_contra he
  have ho : Odd f.charpoly.natDegree := by
    simpa [LinearMap.charpoly_natDegree] using (Nat.not_even_iff_odd.mp he)
  obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree ho
  obtain ⟨x, hx⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f r).mpr hr).exists_hasEigenvector
  have hnorm := hiso x
  rw [hx.apply_eq_smul, norm_smul, Real.norm_eq_abs] at hnorm
  have hab : |r| = 1 := (mul_right_cancel₀ (norm_ne_zero_iff.mpr hx.2))
    (hnorm.trans (one_mul _).symm)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hab with h | h
  · exact hx.2 (hp _ (by simpa [h] using hx.apply_eq_smul))
  · exact hx.2 (hm _ (by simpa [h] using hx.apply_eq_smul))

/-- With neither real eigenvalue on the parabolic span, its dimension is even. -/
private theorem even_card_of_no_real_eigenvectors {D : Finset ι}
    {v : Module.End ℝ V} (hli : LinearIndependent ℝ α) (hv : InW α (D : Set ι) v)
    (hp : LSC31U.IsEllipticIn α D v)
    (hm : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), v x = -x → x = 0) :
    Even D.card := by
  classical
  let P := Submodule.span ℝ (α '' (D : Set ι))
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite _ (D.finite_toSet.image α)
  let f : Module.End ℝ P := v.restrict (fun x hx => inW_span hv hx)
  rw [← parabolic_finrank D hli]
  exact even_finrank_of_no_real_eigenvectors f (fun x => inW_norm hv x)
    (fun x hx => Subtype.ext (hp _ x.property (congrArg Subtype.val hx)))
    (fun x hx => Subtype.ext (hm _ x.property (congrArg Subtype.val hx)))

private theorem count_equal_on_even_chain [DecidableEq ι] (X Y : Finset ι) (l : List ι)
    (hchain : l.IsChain (fun i j => i ∈ X ↔ j ∉ X))
    (hcover : ∀ i ∈ l, i ∈ Y ↔ i ∉ X) (he : Even l.length) :
    l.countP (fun i => decide (i ∈ X)) = l.countP (fun i => decide (i ∈ Y)) := by
  match l with
  | [] => rfl
  | [i] => simp at he
  | i :: j :: tl =>
    have htail := count_equal_on_even_chain X Y tl hchain.tail.tail
      (fun k hk => hcover _ (by simp [hk]))
      (by simp only [Nat.even_iff, List.length_cons] at he ⊢; omega)
    have hij := (List.isChain_cons_cons.mp hchain).1
    have hi := hcover i (by simp)
    have hj := hcover j (by simp)
    by_cases h : j ∈ X
    · have hiX : i ∉ X := fun hh => hij.mp hh h
      have hjY : j ∉ Y := fun hy => hj.mp hy h
      simp [hiX, hi.mpr hiX, h, hjY, htail]
    · have hiX := hij.mpr h
      have hiY : i ∉ Y := fun hy => hi.mp hy hiX
      simp [hiX, hiY, h, hj.mpr h, htail]

private theorem card_eq_of_even_path [DecidableEq ι] {D X Y : Finset ι}
    (hpath : LSC31U.IsPathDiagram α D) (hc : LSC31U.AreColourClasses α D X Y)
    (he : Even D.card) : X.card = Y.card := by
  obtain ⟨l, hnodup, hmem, hedge⟩ := hpath
  obtain ⟨hu, hd, hX, hY⟩ := hc
  have hl : l.toFinset = D := by ext i; simpa using hmem i
  have hpart (i : ι) (hi : i ∈ l) : i ∈ Y ↔ i ∉ X := by
    have := hmem i |>.mp hi
    rw [← hu, Finset.mem_union] at this
    exact ⟨fun hy hx => Finset.disjoint_left.mp hd hx hy, this.resolve_left⟩
  have hchain : l.IsChain (fun i j => i ∈ X ↔ j ∉ X) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hadj := (hedge ⟨k, by omega⟩ ⟨k+1, hk⟩ (by simp)).mpr rfl
    exact ⟨fun hi hj => hX _ hi _ hj hadj, fun hj => by
      by_contra hi
      exact hY _ ((hpart _ (List.getElem_mem ..)).mpr hi)
        _ ((hpart _ (List.getElem_mem ..)).mpr hj) hadj⟩
  have hcount := count_equal_on_even_chain X Y l hchain hpart
    (by rwa [← List.toFinset_card_of_nodup hnodup, hl])
  rw [← hnodup.card_eq_countP (P := fun i => i ∈ X),
      ← hnodup.card_eq_countP (P := fun i => i ∈ Y), hl, ← hu] at hcount
  simpa only [Finset.filter_mem_eq_inter, Finset.union_inter_cancel_left,
    Finset.union_inter_cancel_right] using hcount

/-- Equality SWI on a path whenever the elliptic element has trivial
negative eigenspace on its parabolic span. -/
theorem equality_on_path_of_no_neg_eigenvector [DecidableEq ι] {D X Y : Finset ι}
    {v : Module.End ℝ V} (hli : LinearIndependent ℝ α)
    (hpath : LSC31U.IsPathDiagram α D) (hc : LSC31U.AreColourClasses α D X Y)
    (hv : InW α (D : Set ι) v) (hp : LSC31U.IsEllipticIn α D v)
    (hm : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), v x = -x → x = 0) :
    (nMax α D (X : Set ι) v : ℤ) - (nMax α D (Y : Set ι) v : ℤ) =
    (X.card : ℤ) - (Y.card : ℤ) := by
  have hz (S : Set ι) : nMax α D S v = 0 := by
    by_contra hn
    obtain ⟨x, hx, hne, he⟩ := exists_neg_eigenvector_of_nMax_ne_zero
      (fun i _ => hli.ne_zero i) hn
    exact hne (hm x hx he)
  rw [hz, hz, card_eq_of_even_path hpath hc (even_card_of_no_real_eigenvectors hli hv hp hm)]
  simp

private theorem conj_self (S : Set ι) (v : Module.End ℝ V) : ConjIn α S v v :=
  ⟨1, ⟨[], by simp, rfl⟩, by simp⟩

/-- Compute the class maximum by moving the projected roots into the negative
eigenspace of the original element. -/
theorem nMax_eq_max_transported_roots (D : Finset ι) (X : Set ι) (v : Module.End ℝ V) :
    nMax α D X v = sSup {k : ℕ | ∃ q, InW α (D : Set ι) q ∧
      k = Set.ncard {a : V | IsPosRootIn α D a ∧ (∀ j ∈ D, j ∉ X → ⟪a, α j⟫ = 0) ∧
        ∀ z, IsPartOn α D X a z → v (q z) = -(q z)}} := by
  let roots (q : Module.End ℝ V) :=
    {a : V | IsPosRootIn α D a ∧ (∀ j ∈ D, j ∉ X → ⟪a, α j⟫ = 0) ∧
      ∀ z, IsPartOn α D X a z → v (q z) = -(q z)}
  have count_eq (w g q : Module.End ℝ V) (hfw : g * q = 1) (hbw : q * g = 1)
      (hcomm : w * g = g * v) : NCount α D X w = (roots q).ncard := by
    have hgq (z : V) : g (q z) = z := DFunLike.congr_fun hfw z
    have hqg (z : V) : q (g z) = z := DFunLike.congr_fun hbw z
    have heq (z : V) : w z = g (v (q z)) := by
      have hc : w (g (q z)) = g (v (q z)) := DFunLike.congr_fun hcomm (q z)
      simpa only [hgq] using hc
    apply congrArg Set.ncard
    ext a
    refine and_congr_right (fun _ => and_congr_right (fun _ =>
      forall_congr' (fun z => imp_congr_right (fun _ => ?_))))
    constructor
    · intro h
      simpa only [hqg, h, map_neg] using congrArg q (heq z).symm
    · intro h
      simpa only [h, map_neg, hgq] using heq z
  unfold nMax
  apply congrArg sSup
  ext k
  constructor
  · rintro ⟨w, ⟨g, hg, hcomm⟩, rfl⟩
    obtain ⟨q, hq, hfw, hbw⟩ := inW_inverse hg
    exact ⟨q, hq, count_eq w g q hfw hbw hcomm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨g, hg, hbw, hfw⟩ := inW_inverse hq
    have hc : (g * v * q) * g = g * v := by rw [mul_assoc, hbw, mul_one]
    exact ⟨_, ⟨g, hg, hc⟩, (count_eq _ g q hfw hbw hc).symm⟩

/-- Each maximum is attained by a parabolic group element transporting the colour
parts into the negative eigenspace. -/
theorem exists_maximizing_transport {D : Finset ι} (S : Set ι) (v : Module.End ℝ V)
    (hfin : Set.Finite {a : V | IsPosRootIn α D a}) :
    ∃ q, InW α (D : Set ι) q ∧
      nMax α D S v = Set.ncard {a : V | IsPosRootIn α D a ∧
        (∀ j ∈ D, j ∉ S → ⟪a, α j⟫ = 0) ∧
        ∀ z, IsPartOn α D S a z → v (q z) = -(q z)} ∧
      ∀ p, InW α (D : Set ι) p →
        Set.ncard {a : V | IsPosRootIn α D a ∧
          (∀ j ∈ D, j ∉ S → ⟪a, α j⟫ = 0) ∧
          ∀ z, IsPartOn α D S a z → v (p z) = -(p z)} ≤ nMax α D S v := by
  classical
  let A (q : Module.End ℝ V) := {a : V | IsPosRootIn α D a ∧
    (∀ j ∈ D, j ∉ S → ⟪a, α j⟫ = 0) ∧ ∀ z, IsPartOn α D S a z → v (q z) = -(q z)}
  let C := {k : ℕ | ∃ q, InW α (D : Set ι) q ∧ k = (A q).ncard}
  have hb : BddAbove C := by
    refine ⟨{a : V | IsPosRootIn α D a}.ncard,?_⟩
    rintro k ⟨q,_,rfl⟩
    exact Set.ncard_le_ncard (fun a ha => ha.1) hfin
  have he : nMax α D S v = sSup C := nMax_eq_max_transported_roots ..
  have hne : C.Nonempty := ⟨(A 1).ncard,1,⟨[],by simp,rfl⟩,rfl⟩
  obtain ⟨q,hq,hm⟩ := Nat.sSup_mem hne hb
  exact ⟨q,hq,he.trans hm,fun p hp => he ▸ le_csSup hb ⟨p,hp,rfl⟩⟩

/-- For an element acting by negation on the parabolic span, the maximum is
the number of positive roots orthogonal to the complementary vertices. -/
theorem nMax_of_neg_on_span {D : Finset ι} (X : Set ι) {v : Module.End ℝ V}
    (hv : ∀ z ∈ Submodule.span ℝ (α '' (D : Set ι)), v z = -z) :
    nMax α D X v =
      Set.ncard {a : V | IsPosRootIn α D a ∧ ∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0} := by
  classical
  let A := {a : V | IsPosRootIn α D a ∧ ∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0}
  have hcount (w : Module.End ℝ V) (hw : ConjIn α (D : Set ι) v w) : NCount α D X w = A.ncard := by
    obtain ⟨g, hg, hcomm⟩ := hw
    obtain ⟨q, hq, hright, _⟩ := inW_inverse hg
    apply congrArg Set.ncard
    ext a
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    rintro z ⟨c, _, hz⟩
    have hspan : z ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
      rw [hz]
      apply Submodule.sum_mem
      intro i hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩)
    have hgq : g (q z) = z := DFunLike.congr_fun hright z
    have hc : w (g (q z)) = g (v (q z)) := DFunLike.congr_fun hcomm (q z)
    simpa only [hgq, hv _ (inW_span hq hspan), map_neg] using hc
  unfold nMax
  have hs : {k | ∃ w, ConjIn α (D : Set ι) v w ∧ k = NCount α D X w} = {A.ncard} := by
    ext k
    exact ⟨fun ⟨w, hw, hk⟩ => hk.trans (hcount w hw),
      fun h => ⟨v, conj_self _ _, h.trans (hcount _ (conj_self _ _)).symm⟩⟩
  rw [hs, csSup_singleton]

/-- The class maximum of an element acting by negation is the size of its
colour class in any connected finite Coxeter diagram. -/
theorem nMax_eq_card_of_negation [DecidableEq ι] {D X : Finset ι} {v : Module.End ℝ V}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1)
    (ha : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i, α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hc : Connected α (D : Set ι)) (hX : LSC31U.IsColourClass α D X)
    (hv : InW α (D : Set ι) v) (hneg : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), v x = -x) :
    nMax α D (X : Set ι) v = X.card := by
  rw [nMax_of_neg_on_span _ hneg]
  exact PerpendicularCount.component_root_count hli hn ha hc hX ⟨v, hv, hneg⟩

private theorem singleton_posRoot [DecidableEq ι] (i : ι) (hi : ‖α i‖ = 1) (a : V) :
    IsPosRootIn α {i} a ↔ a = α i := by
  constructor
  · rintro ⟨⟨g, hg, j, hj, ha⟩, c, hc, hn⟩
    obtain rfl : j = i := Finset.mem_singleton.mp hj
    have hnorm := inW_norm hg (α j)
    rw [← ha, hc, Finset.sum_singleton, norm_smul, Real.norm_eq_abs, hi,
      abs_of_nonneg (hn j (by simp)), mul_one] at hnorm
    simp [hc, hnorm]
  · rintro rfl
    exact ⟨⟨1, ⟨[], by simp, rfl⟩, i, by simp, rfl⟩, fun _ => 1, by simp, by simp⟩

/-- The maximum on a single vertex is its membership indicator in the colour class. -/
theorem nMax_singleton [DecidableEq ι] (i : ι) (X : Set ι) [Decidable (i ∈ X)]
    (hi : ‖α i‖ = 1) {v : Module.End ℝ V} (hv : InW α ({i} : Set ι) v)
    (hp : LSC31U.IsEllipticIn α {i} v) :
    nMax α {i} X v = if i ∈ X then 1 else 0 := by
  classical
  have hspan : α i ∈ Submodule.span ℝ (α '' ({i} : Set ι)) :=
    Submodule.subset_span ⟨i, rfl, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r • α i = v (α i) := by
    apply Submodule.mem_span_singleton.mp
    simpa using inW_span hv hspan
  have hnorm := inW_norm hv (α i)
  rw [← hr, norm_smul, Real.norm_eq_abs, hi, mul_one] at hnorm
  have hne : α i ≠ 0 := by intro hz; simp [hz] at hi
  have hn : v (α i) = -(α i) := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hnorm with h | h
    · exact False.elim (hne (hp _ (by simp) (by simpa [h] using hr.symm)))
    · simpa [h] using hr.symm
  rw [nMax_of_neg_on_span X (v := v) (by
    intro z hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp
      (show z ∈ ℝ ∙ α i by simpa using hz)
    simp [hn])]
  simp only [singleton_posRoot i hi, Finset.mem_singleton, forall_eq]
  by_cases h : i ∈ X
  · simp [h]
  · have haa : ⟪α i, α i⟫ ≠ 0 := fun hzero => hne (inner_self_eq_zero.mp hzero)
    have he : {a : V | a = α i ∧ ⟪a, α i⟫ = 0} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, ho⟩
      exact haa ho
    simp [h, he]

private theorem inner_of_norm_preserving (f : Module.End ℝ V) (hn : ∀ x, ‖f x‖ = ‖x‖)
    (x y : V) : ⟪f x, f y⟫ = ⟪x, y⟫ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← map_add, hn]

/-- On the image of `1 + f`, an elliptic orthogonal map has neither real eigenvalue. -/
private theorem even_range_add_one [FiniteDimensional ℝ V] (f : Module.End ℝ V)
    (hn : ∀ x, ‖f x‖ = ‖x‖) (hp : ∀ x, f x = x → x = 0) :
    Even (Module.finrank ℝ (LinearMap.range (f + 1))) := by
  let R := LinearMap.range (f + 1)
  have hinv : ∀ x ∈ R, f x ∈ R := by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, (map_add f (f y) y).symm⟩
  apply even_finrank_of_no_real_eigenvectors (f.restrict hinv) (fun x => hn x)
    (fun x hx => Subtype.ext (hp _ (congrArg Subtype.val hx)))
  intro x hx
  obtain ⟨y, hy⟩ := x.property
  change f y + y = (x : V) at hy
  have hfx : f (x : V) = -(x : V) := congrArg Subtype.val hx
  have horth := inner_of_norm_preserving f hn y x
  rw [hfx, inner_neg_right] at horth
  apply Subtype.ext
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪(x : V), (x : V)⟫ = ⟪f y + y, (x : V)⟫ := congrArg (fun z : V => ⟪z, (x : V)⟫) hy.symm
    _ = 0 := by rw [inner_add_left]; linarith

private theorem neg_on_rank_two {D : Finset ι} {v : Module.End ℝ V}
    (hli : LinearIndependent ℝ α) (hD : D.card = 2)
    (hv : InW α (D : Set ι) v) (hp : LSC31U.IsEllipticIn α D v)
    (hex : ∃ x ∈ Submodule.span ℝ (α '' (D : Set ι)), x ≠ 0 ∧ v x = -x) :
    ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), v x = -x := by
  let P := Submodule.span ℝ (α '' (D : Set ι))
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite _ (D.finite_toSet.image α)
  let f : Module.End ℝ P := v.restrict (fun x hx => inW_span hv hx)
  have he := even_range_add_one f (fun x => inW_norm hv x)
    (fun x hx => Subtype.ext (hp _ x.property (congrArg Subtype.val hx)))
  have hk : LinearMap.ker (f + 1) ≠ ⊥ := by
    obtain ⟨x, hx, hx0, hneg⟩ := hex
    intro hk
    let y : P := ⟨x, hx⟩
    have hy : y ∈ LinearMap.ker (f + 1) := by
      apply Subtype.ext
      change v x + x = 0
      simp [hneg]
    rw [hk] at hy
    exact hx0 (congrArg Subtype.val (show y = 0 from hy))
  have hdim : Module.finrank ℝ P = 2 := (parabolic_finrank D hli).trans hD
  have hsum := (f + 1).finrank_range_add_finrank_ker
  have hkpos := Submodule.one_le_finrank_iff.mpr hk
  obtain ⟨k, hk⟩ := he
  have hr : LinearMap.range (f + 1) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro x hx
  let y : P := ⟨x, hx⟩
  have hy : (f+1) y ∈ LinearMap.range (f+1) := ⟨y, rfl⟩
  rw [hr] at hy
  exact eq_neg_of_add_eq_zero_left (congrArg Subtype.val (show (f + 1) y = 0 from hy))

private theorem sref_swap {a b : V} (hne : a ≠ b) (hn : ‖a‖ = ‖b‖) :
    sref (a-b) a = b ∧ sref (a-b) b = a := by
  have h0 : ⟪a-b, a-b⟫ ≠ 0 := fun h => sub_ne_zero.mpr hne (inner_self_eq_zero.mp h)
  have he : ⟪a-b, a-b⟫ = 2 * ⟪a-b, a⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_comm b a, real_inner_self_eq_norm_sq, hn]
    ring
  have h₁ : sref (a-b) a = b := by
    change a - (2 * ⟪a-b, a⟫ / ⟪a-b, a-b⟫) • (a-b) = b
    rw [← he, div_self h0, one_smul]
    abel
  exact ⟨h₁, (congrArg (sref (a-b)) h₁.symm).trans (sref_twice _ _)⟩

private theorem posRoot_map_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (e : Module.End ℝ V) (hn : ∀ x, ‖e x‖ = ‖x‖) (hi : e (α i) = α j) (hj : e (α j) = α i)
    {a : V} (ha : IsPosRootIn α {i,j} a) : IsPosRootIn α {i,j} (e a) := by
  let p := Equiv.swap i j
  have hp (k : ι) (hk : k ∈ ({i,j} : Finset ι)) : e (α k) = α (p k) := by
    rcases Finset.mem_insert.mp hk with rfl | h
    · simpa [p] using hi
    · obtain rfl := Finset.mem_singleton.mp h
      simpa [p] using hj
  have hmem (k : ι) (hk : k ∈ ({i,j} : Finset ι)) : p k ∈ ({i,j} : Finset ι) := by
    rcases Finset.mem_insert.mp hk with rfl | h
    · simp [p]
    · obtain rfl := Finset.mem_singleton.mp h
      simp [p]
  have hword (l : List ι) (hl : ∀ k ∈ l, k ∈ ({i,j} : Finset ι)) (z : V) :
      ((l.map p).map (fun k => sref (α k))).prod (e z) =
        e ((l.map (fun k => sref (α k))).prod z) := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [ih (fun m hm => hl m (List.mem_cons_of_mem _ hm)), ← hp _ (hl _ List.mem_cons_self)]
      change e _ - _ • e (α k) = e (_ - _ • α k)
      rw [map_sub, map_smul, inner_of_norm_preserving e hn, inner_of_norm_preserving e hn]
  obtain ⟨⟨g, ⟨l, hl, rfl⟩, k, hk, ha⟩, c, hc, hcpos⟩ := ha
  refine ⟨⟨_, ⟨l.map p, ?_, rfl⟩, p k, hmem k hk, ?_⟩, c ∘ p, ?_, ?_⟩
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    exact hmem _ (hl _ hk)
  · rw [ha, ← hword _ hl, hp k hk]
  · rw [hc]
    simp [Finset.sum_insert, hij, p, hi, hj, add_comm]
  · exact fun k hk => hcpos _ (hmem k hk)

/-- For a two-vertex diagram with singleton colour classes, every elliptic
element has equal maxima on the two classes. -/
theorem nMax_pair [DecidableEq ι] (i j : ι) (hij : i ≠ j) (hli : LinearIndependent ℝ α)
    (hn : ‖α i‖ = ‖α j‖) {v : Module.End ℝ V}
    (hv : InW α (({i,j} : Finset ι) : Set ι) v) (hp : LSC31U.IsEllipticIn α {i,j} v) :
    nMax α {i,j} {i} v = nMax α {i,j} {j} v := by
  classical
  by_cases hex : ∃ x ∈ Submodule.span ℝ (α '' (({i,j} : Finset ι) : Set ι)), x ≠ 0 ∧ v x = -x
  · have hneg := neg_on_rank_two hli (by simp [hij] : ({i,j} : Finset ι).card = 2) hv hp hex
    rw [nMax_of_neg_on_span _ hneg, nMax_of_neg_on_span _ hneg]
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, not_true_eq_false, false_implies, true_and, and_true]
    let e := sref (α i - α j)
    obtain ⟨hi, hj⟩ := sref_swap (hli.injective.ne hij) hn
    have hroot {a : V} (ha : IsPosRootIn α {i,j} a) : IsPosRootIn α {i,j} (e a) :=
      posRoot_map_pair hij e (sref_norm _) hi hj ha
    have hswap (z : V) : ⟪e z, α i⟫ = ⟪z, α j⟫ := by
      rw [← hj, inner_of_norm_preserving e (sref_norm _)]
    have hswap' (z : V) : ⟪e z, α j⟫ = ⟪z, α i⟫ := by
      rw [← hi, inner_of_norm_preserving e (sref_norm _)]
    simp only [hij, Ne.symm hij, not_false_eq_true, true_implies]
    apply Set.ncard_congr (fun a _ => e a)
    · exact fun a ha => ⟨hroot ha.1, (hswap a).trans ha.2⟩
    · exact fun a b _ _ hab => (sref_twice _ a).symm.trans ((congrArg e hab).trans (sref_twice _ b))
    · exact fun b hb => ⟨e b, ⟨hroot hb.1, (hswap' b).trans hb.2⟩, sref_twice _ _⟩
  · have hz (X : Set ι) : nMax α {i,j} X v = 0 := by
      by_contra h
      exact hex (exists_neg_eigenvector_of_nMax_ne_zero (fun k _ => hli.ne_zero k) h)
    rw [hz, hz]

private theorem card_le_one_of_connected_independent {D : Finset ι}
    (hc : Connected α (D : Set ι)) (h : ∀ i ∈ D, ∀ j ∈ D, ¬ (diagram α).Adj i j) :
    D.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have hp := hc.2 i hi j hj
  induction hp with
  | refl => rfl
  | tail _ he _ => exact (h _ he.1 _ he.2.1 he.2.2).elim

/-- Equality SWI on connected diagrams of rank at most two. -/
theorem equality_of_card_le_two [DecidableEq ι] {D X Y : Finset ι} {v : Module.End ℝ V}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1)
    (hD : Connected α (D : Set ι)) (hc : LSC31U.AreColourClasses α D X Y)
    (hv : InW α (D : Set ι) v) (hp : LSC31U.IsEllipticIn α D v) (hsmall : D.card ≤ 2) :
    (nMax α D (X : Set ι) v : ℤ) - (nMax α D (Y : Set ι) v : ℤ) =
      (X.card : ℤ) - (Y.card : ℤ) := by
  classical
  obtain ⟨hu, hd, hiX, hiY⟩ := hc
  by_cases h1 : D.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have hcard (Z : Finset ι) (hZ : Z ⊆ {i}) :
        Z.card = if i ∈ (Z : Set ι) then 1 else 0 := by
      by_cases hi : i ∈ Z
      · have he : Z = {i} := Finset.Subset.antisymm hZ (Finset.singleton_subset_iff.mpr hi)
        simp [he]
      · have he : Z = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun j hj =>
          hi (Finset.mem_singleton.mp (hZ hj) ▸ hj))
        simp [he]
    have hX : X ⊆ {i} := hu ▸ Finset.subset_union_left (s₂ := Y)
    have hY : Y ⊆ {i} := hu ▸ Finset.subset_union_right (s₁ := X)
    rw [nMax_singleton i _ (hn i) (by simpa using hv) hp,
        nMax_singleton i _ (hn i) (by simpa using hv) hp, hcard _ hX, hcard _ hY]
  · have hpos : 0 < D.card := Finset.card_pos.mpr hD.1
    have h2 : D.card = 2 := by omega
    have hsum := Finset.card_union_of_disjoint hd
    rw [hu, h2] at hsum
    have hx : X.card ≠ 0 := by
      intro hz
      have hy : Y = D := by simpa [Finset.card_eq_zero.mp hz] using hu
      have := card_le_one_of_connected_independent hD (hy ▸ hiY)
      omega
    have hy : Y.card ≠ 0 := by
      intro hz
      have hx : X = D := by simpa [Finset.card_eq_zero.mp hz] using hu
      have := card_le_one_of_connected_independent hD (hx ▸ hiX)
      omega
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show X.card = 1 by omega)
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (show Y.card = 1 by omega)
    have hij : i ≠ j := by simpa using hd
    have hpair : D = {i,j} := by simpa using hu.symm
    subst D
    have he := nMax_pair i j hij hli ((hn i).trans (hn j).symm) hv hp
    simp [he]

private theorem path_difference_model {n : ℕ} (β : Fin n → V)
    (hG : ∀ i j, 2 * ⟪β i, β j⟫ = if i = j then 2 else
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0) :
    ∃ P : Fin (n+1) → V,
      (∀ i : Fin n, P i.castSucc - P i.succ = β i) ∧
      (∀ (i : Fin n) (a b : Fin (n+1)), 2 * ⟪β i, P a - P b⟫ =
        ((if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)) -
        ((if b = i.castSucc then 1 else 0) - (if b = i.succ then 1 else 0))) ∧
      ∀ (i : Fin n) (a b : Fin (n+1)), sref (β i) (P a - P b) =
        P (Equiv.swap i.castSucc i.succ a) - P (Equiv.swap i.castSucc i.succ b) := by
  classical
  let Q (k : ℕ) : V := -∑ r ∈ Finset.range k, if h : r < n then β ⟨r, h⟩ else 0
  have hs (r : Fin n) : Q (r.val + 1) = Q r.val - β r := by
    simp [Q, Finset.sum_range_succ, r.isLt, sub_eq_add_neg, add_comm]
  let d (i : Fin n) (k : ℕ) : ℝ := (if k = i.val then 1 else 0) - (if k = i.val+1 then 1 else 0)
  have hd (i j : Fin n) : 2 * ⟪β i, β j⟫ = d i j.val - d i (j.val+1) := by
    rw [hG]
    simp only [d, Fin.ext_iff]
    split_ifs <;> norm_num <;> omega
  have hpot (i : Fin n) (k : ℕ) (hk : k ≤ n) :
      2 * ⟪β i, Q k⟫ = d i k - d i 0 := by
    induction k with
    | zero => simp [Q]
    | succ k ih =>
      let j : Fin n := ⟨k, by omega⟩
      rw [hs j, inner_sub_right, mul_sub, ih (by omega), hd i j]
      change d i k - d i 0 - (d i k - d i (k+1)) = d i (k+1) - d i 0
      ring
  let P (a : Fin (n+1)) := Q a.val
  have hinner (i : Fin n) (a b : Fin (n+1)) : 2 * ⟪β i, P a - P b⟫ = d i a.val - d i b.val := by
    change 2 * ⟪β i, Q a.val - Q b.val⟫ = _
    rw [inner_sub_right, mul_sub, hpot i a.val (by omega), hpot i b.val (by omega)]
    ring
  have hswap (i : Fin n) (a : Fin (n+1)) :
      P a - d i a.val • β i = P (Equiv.swap i.castSucc i.succ a) := by
    by_cases h : a = i.castSucc
    · subst a
      simp [d, P, hs]
    by_cases h' : a = i.succ
    · subst a
      simp [d, P, hs]
    have ha : a.val ≠ i.val := fun he => h (Fin.ext he)
    have hb : a.val ≠ i.val+1 := fun he => h' (Fin.ext he)
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    simp [d, ha, hb]
  refine ⟨P, fun i => ?_, fun i a b => ?_, fun i a b => ?_⟩
  · change Q i.val - Q (i.val+1) = β i
    rw [hs]; abel
  · simpa only [d, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] using hinner i a b
  · have hu : ⟪β i, β i⟫ = 1 := by
      have h := hG i i
      simp only [↓reduceIte] at h
      linarith only [h]
    change P a - P b - (2 * ⟪β i, P a - P b⟫ / ⟪β i, β i⟫) • β i = _
    rw [hu, div_one, hinner, sub_smul, ← hswap, ← hswap]
    abel

private theorem path_gram {n : ℕ} {D : Finset ι} {e : Fin n → ι}
    (he : Function.Injective e) (hm : ∀ i, e i ∈ D) (hn : ∀ i, ‖α i‖ = 1)
    (hedge : ∀ a b : Fin n, a.val < b.val →
      ((diagram α).Adj (e a) (e b) ↔ a.val+1 = b.val))
    (hsimple : ∀ i ∈ D, ∀ j ∈ D, (diagram α).Adj i j → 2 * ⟪α i, α j⟫ = -1) :
    ∀ i j : Fin n, 2 * ⟪α (e i), α (e j)⟫ = if i = j then 2 else
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1 else 0 := by
  intro i j
  by_cases h : i = j
  · subst j; simp [hn]
  simp only [h, ↓reduceIte]
  have ha : (diagram α).Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    rcases lt_or_gt_of_ne h with hl | hl
    · rw [hedge _ _ hl]
      have := Fin.lt_def.mp hl
      omega
    · rw [SimpleGraph.adj_comm, hedge _ _ hl]
      have := Fin.lt_def.mp hl
      omega
  split_ifs with hadj
  · exact hsimple _ (hm _) _ (hm _) (ha.mpr hadj)
  · have hh : ⟪α (e i), α (e j)⟫ = 0 := by
      by_contra hz
      exact hadj (ha.mp ⟨he.ne h, hz⟩)
    simp [hh]

private theorem perm_of_path_word {n : ℕ} {D : Finset ι} (e : Fin n → ι)
    (henum : ∀ k ∈ D, ∃ i, e i = k) (P : Fin (n+1) → V)
    (hs : ∀ (i : Fin n) (a b : Fin (n+1)), sref (α (e i)) (P a - P b) =
      P (Equiv.swap i.castSucc i.succ a) - P (Equiv.swap i.castSucc i.succ b))
    {g : Module.End ℝ V} (hg : InW α (D : Set ι) g) :
    ∃ σ : Equiv.Perm (Fin (n+1)), ∀ a b, g (P a - P b) = P (σ a) - P (σ b) := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => exact ⟨1, fun _ _ => rfl⟩
  | cons k l ih =>
    obtain ⟨i, rfl⟩ := henum k (hl _ List.mem_cons_self)
    obtain ⟨σ, hσ⟩ := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    exact ⟨(Equiv.swap i.castSucc i.succ) * σ, fun a b => by
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, hσ, hs, Equiv.Perm.mul_apply]⟩

private theorem path_numbering {D : Finset ι} (hp : LSC31U.IsPathDiagram α D) :
    ∃ e : Fin D.card → ι, Function.Injective e ∧ (∀ i, e i ∈ D) ∧
      (∀ k ∈ D, ∃ i, e i = k) ∧ ∀ i j : Fin D.card, i.val < j.val →
      ((diagram α).Adj (e i) (e j) ↔ i.val+1 = j.val) := by
  classical
  obtain ⟨l, hnd, hl, ha⟩ := hp
  have hD : l.toFinset = D := by ext k; simpa using hl k
  rw [show D.card = l.length from hD ▸ List.toFinset_card_of_nodup hnd]
  exact ⟨l.get, List.nodup_iff_injective_get.mp hnd, fun i => (hl _).mp (List.get_mem ..),
    fun k hk => List.mem_iff_get.mp ((hl k).mpr hk), ha⟩

private theorem alternate_membership [DecidableEq ι] {n : ℕ} {D X Y : Finset ι}
    {e : Fin n → ι} (hm : ∀ i, e i ∈ D) (hc : LSC31U.AreColourClasses α D X Y)
    (hadj : ∀ i j : Fin n, i.val+1 = j.val → (diagram α).Adj (e i) (e j))
    (i j : Fin n) (hij : i.val+1 = j.val) : e i ∈ X ↔ e j ∉ X := by
  obtain ⟨hu, hd, hx, hy⟩ := hc
  have hcov (k : Fin n) : e k ∈ X ∨ e k ∈ Y := Finset.mem_union.mp (hu ▸ hm k : e k ∈ X ∪ Y)
  have ha := hadj i j hij
  exact ⟨fun hi hj => hx _ hi _ hj ha, fun hj => by
    by_contra hi
    exact hy _ ((hcov i).resolve_left hi) _ ((hcov j).resolve_left hj) ha⟩

private theorem even_nodes_of_initial_colour [DecidableEq ι] {n : ℕ} {X : Finset ι}
    {e : Fin n → ι} (hpos : 0 < n) (h0 : e ⟨0,hpos⟩ ∈ X)
    (halt : ∀ i j : Fin n, i.val+1 = j.val → (e i ∈ X ↔ e j ∉ X)) :
    ∀ k : Fin n, e k ∈ X ↔ Even k.val := by
  rintro ⟨k,hk⟩
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hprev := ih (by omega)
    have hnext := halt ⟨k,by omega⟩ ⟨k+1,hk⟩ rfl
    change e ⟨k+1,hk⟩ ∈ X ↔ Even (k+1)
    rw [Nat.even_add_one]
    tauto

/-- A root perpendicular to all simple roots off an independent colour
has no interior endpoint in the consecutive-difference model. -/
private theorem boundary_of_orthogonal_root [DecidableEq ι] {n : ℕ} {D X Y : Finset ι}
    {e : Fin n → ι} (hm : ∀ i, e i ∈ D) (hc : LSC31U.AreColourClasses α D X Y)
    (hadj : ∀ i j : Fin n, i.val+1 = j.val → (diagram α).Adj (e i) (e j))
    (P : Fin (n+1) → V)
    (hinner : ∀ (i : Fin n) (a b : Fin (n+1)), 2 * ⟪α (e i), P a - P b⟫ =
        ((if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)) -
        ((if b = i.castSucc then 1 else 0) - (if b = i.succ then 1 else 0)))
    {a b : Fin (n+1)} (hab : a ≠ b)
    (hort : ∀ k ∈ D, k ∉ X → ⟪P a - P b, α k⟫ = 0) :
    (a.val = 0 ∧ b.val = n ∨ a.val = n ∧ b.val = 0) ∧
      ∀ k : Fin n, k.val = 0 ∨ k.val+1 = n → e k ∈ X := by
  have hinc (k : Fin n) (h : a = k.castSucc ∨ a = k.succ ∨ b = k.castSucc ∨ b = k.succ) : e k ∈ X := by
    by_contra hn
    have hz := hort (e k) (hm k) hn
    rw [real_inner_comm] at hz
    have he := hinner k a b
    rw [hz, mul_zero] at he
    have hne : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp)
    split_ifs at he <;> grind
  have hbound (k : Fin (n+1)) (hk : k = a ∨ k = b) : k.val = 0 ∨ k.val = n := by
    by_contra! h
    let i : Fin n := ⟨k.val-1, by omega⟩
    let j : Fin n := ⟨k.val, by omega⟩
    have he : i.val+1 = j.val := by dsimp [i,j]; omega
    have hki : k = i.succ := Fin.ext he.symm
    have hkj : k = j.castSucc := rfl
    apply hc.2.2.1 _ (hinc i (by rcases hk with rfl | rfl <;> tauto)) _
      (hinc j (by rcases hk with rfl | rfl <;> tauto)) (hadj i j he)
  have ha := hbound a (Or.inl rfl)
  have hb := hbound b (Or.inr rfl)
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hor : a.val = 0 ∧ b.val = n ∨ a.val = n ∧ b.val = 0 := by omega
  refine ⟨hor, fun k hk => hinc _ ?_⟩
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

private theorem colour_symm [DecidableEq ι] {D X Y : Finset ι} (hc : LSC31U.AreColourClasses α D X Y) :
    LSC31U.AreColourClasses α D Y X :=
  ⟨(Finset.union_comm ..).trans hc.1, hc.2.1.symm, hc.2.2.2, hc.2.2.1⟩

/-- On a simply laced path of even rank, the maximum is zero for either colour
and every linear endomorphism. -/
theorem nMax_even_simply_laced_path [DecidableEq ι] {D X Y : Finset ι}
    (hn : ∀ i, ‖α i‖ = 1) (hp : LSC31U.IsPathDiagram α D)
    (hc : LSC31U.AreColourClasses α D X Y) (heven : Even D.card)
    (hsimple : ∀ i ∈ D, ∀ j ∈ D, (diagram α).Adj i j → 2 * ⟪α i, α j⟫ = -1)
    (v : Module.End ℝ V) : nMax α D (X : Set ι) v = 0 := by
  classical
  obtain ⟨e, he, hm, henum, hedge⟩ := path_numbering hp
  obtain ⟨P, hβ, hi, hs⟩ := path_difference_model (α ∘ e)
    (path_gram (α := α) (e := e) he hm hn hedge hsimple)
  have hadj (i j : Fin D.card) (hij : i.val+1 = j.val) : (diagram α).Adj (e i) (e j) :=
    (hedge i j (by omega)).mpr hij
  have hcount (w : Module.End ℝ V) : NCount α D (X : Set ι) w = 0 := by
    by_contra hnz
    obtain ⟨z, ⟨⟨g,hg,k,hk,rfl⟩, _⟩, hort, _⟩ := Set.nonempty_of_ncard_ne_zero hnz
    obtain ⟨i,rfl⟩ := henum _ hk
    obtain ⟨σ,hσ⟩ := perm_of_path_word e henum P hs hg
    have hp0 : 0 < D.card := by have := i.isLt; omega
    have hz := hσ i.castSucc i.succ
    rw [hβ] at hz
    have hb := (boundary_of_orthogonal_root hm hc hadj P hi
      (σ.injective.ne (show i.castSucc ≠ i.succ by simp [Fin.ext_iff]))
      (fun k hk hx => by rw [← hz]; exact hort k hk hx)).2
    have hstart := hb ⟨0,hp0⟩ (Or.inl rfl)
    let last : Fin D.card := ⟨D.card-1,by omega⟩
    have hend := hb last (Or.inr (by dsimp [last]; omega))
    have hpar := (even_nodes_of_initial_colour hp0 hstart (alternate_membership hm hc hadj) last).mp hend
    simp only [Nat.even_iff, last] at heven hpar
    omega
  apply Nat.eq_zero_of_le_zero
  unfold nMax
  apply csSup_le'
  rintro k ⟨w, _, rfl⟩
  simp [hcount]

private theorem realise_path_permutation {n : ℕ} {D : Finset ι} (e : Fin n → ι)
    (hm : ∀ i, e i ∈ D) (P : Fin (n+1) → V)
    (hs : ∀ (i : Fin n) (a b : Fin (n+1)), sref (α (e i)) (P a - P b) =
      P (Equiv.swap i.castSucc i.succ a) - P (Equiv.swap i.castSucc i.succ b))
    (σ : Equiv.Perm (Fin (n+1))) :
    ∃ g, InW α (D : Set ι) g ∧ ∀ a b, g (P a - P b) = P (σ a) - P (σ b) := by
  classical
  have hmem : σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hmem using Submonoid.closure_induction with
  | mem σ hσ =>
    obtain ⟨i, rfl⟩ := hσ
    exact ⟨sref (α (e i)), ⟨[e i], by simpa using hm i, by simp⟩, hs i⟩
  | one => exact ⟨1, ⟨[], by simp, rfl⟩, fun _ _ => rfl⟩
  | mul σ τ _ _ ihσ ihτ =>
    obtain ⟨g, ⟨l, hl, rfl⟩, hg⟩ := ihσ
    obtain ⟨h, ⟨m, hm, rfl⟩, hh⟩ := ihτ
    exact ⟨_, ⟨l ++ m, fun i hi => (List.mem_append.mp hi).elim (hl _) (hm _), rfl⟩,
      fun a b => by simp only [List.map_append, List.prod_append, Module.End.mul_apply,
        hh, hg, Equiv.Perm.mul_apply]⟩

/-- Fixed sums of endpoints over permutation orbits detect non-ellipticity. -/
private theorem elliptic_path_perm_transitive {n : ℕ} {D : Finset ι} (e : Fin n → ι)
    (hm : ∀ i, e i ∈ D) (P : Fin (n+1) → V)
    (hβ : ∀ i : Fin n, P i.castSucc - P i.succ = α (e i))
    (hinner : ∀ (i : Fin n) (a b : Fin (n+1)), 2 * ⟪α (e i), P a - P b⟫ =
        ((if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)) -
        ((if b = i.castSucc then 1 else 0) - (if b = i.succ then 1 else 0)))
    {v : Module.End ℝ V} (hell : LSC31U.IsEllipticIn α D v)
    (σ : Equiv.Perm (Fin (n+1))) (hv : ∀ a b, v (P a - P b) = P (σ a) - P (σ b)) :
    ∀ a b, σ.SameCycle a b := by
  classical
  let S := Submodule.span ℝ (α '' (D : Set ι))
  have hp (a : Fin (n+1)) : P a - P 0 ∈ S := by
    induction a using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := S.sub_mem ih (Submodule.subset_span ⟨e i, hm i, rfl⟩ : α (e i) ∈ S)
      rw [← hβ i] at h
      convert h using 1; abel
  have hdiff (a b : Fin (n+1)) : P a - P b ∈ S := by
    convert S.sub_mem (hp a) (hp b) using 1; abel
  let C (a : Fin (n+1)) := ∑ b, (P a - P b)
  have hvC (a : Fin (n+1)) : v (C a) = C (σ a) := by
    simp only [C, map_sum, hv]
    exact Equiv.sum_comp σ (fun b => P (σ a) - P b)
  let δ (i : Fin n) (a : Fin (n+1)) : ℝ :=
    (if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)
  have hC (i : Fin n) (a : Fin (n+1)) : 2 * ⟪α (e i), C a⟫ = (n+1 : ℝ) * δ i a := by
    unfold C
    rw [inner_sum, Finset.mul_sum]
    simp_rw [hinner]
    simp [Finset.sum_sub_distrib, δ, mul_sub, mul_ite]
  intro a
  let T := Finset.univ.filter (σ.SameCycle a)
  have hT : ∀ b, σ b ∈ T ↔ b ∈ T := by simp [T]
  let z := ∑ b ∈ T, C b
  have hz : z = 0 := by
    apply hell
    · exact S.sum_mem (fun b _ => S.sum_mem (fun c _ => hdiff b c))
    · simp only [z, map_sum, hvC]
      apply Finset.sum_bij (fun b _ => σ b)
      · exact fun b hb => (hT b).mpr hb
      · exact fun _ _ _ _ h => σ.injective h
      · exact fun b hb => ⟨σ.symm b, (hT _).mp (by simpa using hb), by simp⟩
      · exact fun _ _ => rfl
  have hstep (i : Fin n) : i.castSucc ∈ T ↔ i.succ ∈ T := by
    have h : 2 * ⟪α (e i), z⟫ = 0 := by simp [hz]
    unfold z at h
    rw [inner_sum, Finset.mul_sum] at h
    simp_rw [hC] at h
    rw [← Finset.mul_sum] at h
    by_cases h₁ : i.castSucc ∈ T <;> by_cases h₂ : i.succ ∈ T <;>
      simp [δ, Finset.sum_sub_distrib, h₁, h₂] at h ⊢ <;> linarith
  have hconst (b : Fin (n+1)) : b ∈ T ↔ 0 ∈ T := by
    induction b using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hstep i).symm.trans ih
  have ha : a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
  intro b
  have hb := (hconst b).mpr ((hconst a).mp ha)
  simpa [T] using hb

omit [InnerProductSpace ℝ V] in
private theorem rotate_even_edges {n : ℕ} (ho : Odd n) (P : Fin (n+1) → V) :
    (∑ i : Fin n with Even i.val, (P (finRotate (n+1) i.castSucc) - P (finRotate (n+1) i.succ))) =
    -(∑ i : Fin n with Even i.val, (P i.castSucc - P i.succ)) := by
  classical
  let r := finRotate (n+1)
  have hs (Q : Fin (n+1) → V) :
      (∑ i : Fin n with Even i.val, (Q i.castSucc - Q i.succ)) =
      (∑ a, if Even a.val then Q a else 0) - (∑ a, if ¬ Even a.val then Q a else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_filter, Finset.sum_filter]
    congr 1
    · rw [Fin.sum_univ_castSucc (fun a : Fin (n+1) => if Even a.val then Q a else 0)]
      simp only [Fin.val_castSucc, Fin.val_last, ite_eq_right (Nat.not_even_iff_odd.mpr ho), add_zero]
    · rw [Fin.sum_univ_succ (fun a : Fin (n+1) => if ¬ Even a.val then Q a else 0)]
      simp [Nat.even_add_one]
  change (∑ i : Fin n with Even i.val, ((P ∘ r) i.castSucc - (P ∘ r) i.succ)) = _
  rw [hs, hs]
  have hflip (a : Fin (n+1)) : Even (r a).val ↔ ¬ Even a.val := by
    induction a using Fin.lastCases with
    | last => simpa [r, finRotate_last] using ho
    | cast i =>
      have ht : r i.castSucc = i.succ := finRotate_of_lt i.isLt
      simp [ht, Nat.even_add_one]
  have hpos : (∑ a, if Even a.val then (P ∘ r) a else 0) =
      ∑ a, if ¬ Even a.val then P a else 0 := by
    rw [← Equiv.sum_comp r (fun a => if ¬ Even a.val then P a else 0)]
    simp [Function.comp_apply, hflip]
  have hneg : (∑ a, if ¬ Even a.val then (P ∘ r) a else 0) =
      ∑ a, if Even a.val then P a else 0 := by
    rw [← Equiv.sum_comp r (fun a => if Even a.val then P a else 0)]
    simp [Function.comp_apply, hflip]
  rw [hpos, hneg, neg_sub]

private theorem conj_rotate_of_transitive {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin (n+1)))
    (ht : ∀ a b, σ.SameCycle a b) :
    ∃ τ : Equiv.Perm (Fin (n+1)), ∀ a, σ (τ a) = τ (finRotate (n+1) a) := by
  classical
  have hc : σ.IsCycleOn Set.univ := ⟨σ.bijective.bijOn_univ, fun a _ b _ => ht a b⟩
  have hnt : (Set.univ : Set (Fin (n+1))).Nontrivial :=
    ⟨0, Set.mem_univ _, Fin.last n, Set.mem_univ _, Fin.ne_of_val_ne (by simpa using hn.ne)⟩
  have hcy : σ.IsCycle := ⟨0, hc.apply_ne hnt (Set.mem_univ _), fun a _ => ht _ _⟩
  have hsup : σ.support = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun a => Equiv.Perm.mem_support.mpr (hc.apply_ne hnt (Set.mem_univ _)))
  have hconj : IsConj (finRotate (n+1)) σ := by
    apply Equiv.Perm.isConj_iff_cycleType_eq.mpr
    rw [cycleType_finRotate_of_le (by omega), hcy.cycleType, hsup]
    simp
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  have hcomm : τ * finRotate (n+1) = σ * τ := (mul_inv_eq_iff_eq_mul.mp hτ)
  exact ⟨τ, fun a => (DFunLike.congr_fun hcomm a).symm⟩

private theorem sum_on_path {M : Type*} [AddCommMonoid M] {n : ℕ} {D : Finset ι}
    (e : Fin n → ι) (he : Function.Injective e) (hm : ∀ i, e i ∈ D)
    (hs : ∀ k ∈ D, ∃ i, e i = k) (f : ι → M) : ∑ k ∈ D, f k = ∑ i, f (e i) := by
  symm
  apply Finset.sum_bij (fun i _ => e i)
  · exact fun i _ => hm i
  · exact fun _ _ _ _ h => he h
  · intro k hk
    obtain ⟨i,rfl⟩ := hs k hk
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

omit [InnerProductSpace ℝ V] in
private theorem sum_simple_on_path {n : ℕ} {D : Finset ι} (e : Fin n → ι)
    (he : Function.Injective e) (hm : ∀ i, e i ∈ D) (hs : ∀ k ∈ D, ∃ i, e i = k)
    (P : Fin (n+1) → V) (hβ : ∀ i : Fin n, P i.castSucc - P i.succ = α (e i)) :
    ∑ k ∈ D, α k = P 0 - P (Fin.last n) := by
  rw [sum_on_path e he hm hs]
  simp_rw [← hβ]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr ((Fin.sum_univ_castSucc P).symm.trans (Fin.sum_univ_succ P))

private theorem positive_boundary_root [DecidableEq ι] {n : ℕ} (hn : 0 < n)
    {D X Y : Finset ι} {e : Fin n → ι} (hm : ∀ i, e i ∈ D) (he : ∀ k ∈ D, ∃ i, e i = k)
    (hc : LSC31U.AreColourClasses α D X Y) (hli : LinearIndependent ℝ α)
    (hadj : ∀ i j : Fin n, i.val+1 = j.val → (diagram α).Adj (e i) (e j))
    {P : Fin (n+1) → V} (hβ : ∀ i : Fin n, P i.castSucc - P i.succ = α (e i))
    (hinner : ∀ (i : Fin n) (a b : Fin (n+1)), 2 * ⟪α (e i), P a - P b⟫ =
        ((if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)) -
        ((if b = i.castSucc then 1 else 0) - (if b = i.succ then 1 else 0)))
    (hs : ∀ (i : Fin n) (a b : Fin (n+1)), sref (α (e i)) (P a - P b) =
      P (Equiv.swap i.castSucc i.succ a) - P (Equiv.swap i.castSucc i.succ b))
    (htel : ∑ k ∈ D, α k = P 0 - P (Fin.last n))
    {z : V} (hz : IsPosRootIn α D z) (hort : ∀ k ∈ D, k ∉ X → ⟪z, α k⟫ = 0) :
    z = P 0 - P (Fin.last n) ∧ e ⟨0,hn⟩ ∈ X := by
  obtain ⟨⟨g,hg,k,hk,hz⟩, c, hcz, hpos⟩ := hz
  obtain ⟨i,rfl⟩ := he _ hk
  obtain ⟨σ,hσ⟩ := perm_of_path_word e he P hs hg
  rw [← hβ, hσ] at hz
  have h := boundary_of_orthogonal_root hm hc hadj P hinner
    (σ.injective.ne (show i.castSucc ≠ i.succ by simp [Fin.ext_iff]))
    (fun j hj hjX => by rw [← hz]; exact hort j hj hjX)
  refine ⟨?_, h.2 ⟨0,hn⟩ (Or.inl rfl)⟩
  rcases h.1 with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rwa [show σ i.castSucc = 0 from Fin.ext ha, show σ i.succ = Fin.last n from Fin.ext hb] at hz
  · rw [show σ i.castSucc = Fin.last n from Fin.ext ha, show σ i.succ = 0 from Fin.ext hb] at hz
    have heq : ∑ k ∈ D, c k • α k = ∑ k ∈ D, (-1 : ℝ) • α k := by
      rw [← hcz, hz]
      simp [Finset.sum_neg_distrib, htel]
    have hh := linearIndependent_iff'ₛ.mp hli D c (fun _ => (-1:ℝ)) heq (e i) (hm i)
    exact False.elim (by linarith only [hh, hpos (e i) (hm i)])

private theorem odd_path_colour_difference [DecidableEq ι] {n : ℕ} {D X Y : Finset ι}
    (e : Fin n → ι) (he : Function.Injective e) (hm : ∀ i, e i ∈ D)
    (hen : ∀ k ∈ D, ∃ i, e i = k) (hc : LSC31U.AreColourClasses α D X Y)
    (ho : Odd n) (hcol : ∀ i : Fin n, e i ∈ X ↔ Even i.val) :
    (X.card : ℤ) - (Y.card : ℤ) = 1 := by
  classical
  have hpart (i : Fin n) : e i ∈ Y ↔ ¬ Even i.val := by
    rw [← hcol]
    have hu : e i ∈ X ∪ Y := hc.1.symm ▸ hm i
    exact ⟨fun hy hx => Finset.disjoint_left.mp hc.2.1 hx hy, (Finset.mem_union.mp hu).resolve_left⟩
  have hcard (Z : Finset ι) (hZ : Z ⊆ D) :
      (Z.card : ℤ) = ∑ i, if e i ∈ Z then 1 else 0 := by
    rw [← sum_on_path e he hm hen (fun k => if k ∈ Z then (1:ℤ) else 0)]
    rw [← Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hZ]
  rw [hcard X (hc.1 ▸ Finset.subset_union_left), hcard Y (hc.1 ▸ Finset.subset_union_right),
    ← Finset.sum_sub_distrib]
  have hsum (k : ℕ) : (∑ i : Fin k, if Even i.val then (1:ℤ) else -1) = if Even k then 0 else 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.even_add_one]
      split_ifs <;> omega
  calc
    _ = ∑ i : Fin n, if Even i.val then (1:ℤ) else -1 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : Even i.val <;> simp [hcol, hpart, h]
    _ = 1 := by rw [hsum, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]

private theorem nMax_one_of_unique_root {D : Finset ι} {X : Set ι} {v : Module.End ℝ V}
    (L : V) (honly : ∀ a, IsPosRootIn α D a → (∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0) → a = L)
    (hroot : IsPosRootIn α D L) (hort : ∀ k ∈ D, k ∉ X → ⟪L, α k⟫ = 0)
    (q : Module.End ℝ V) (hq : InW α (D : Set ι) q)
    (hneg : ∀ z, IsPartOn α D X L z → v (q z) = -(q z)) : nMax α D X v = 1 := by
  classical
  rw [nMax_eq_max_transported_roots]
  let A (g : Module.End ℝ V) := {a : V | IsPosRootIn α D a ∧
    (∀ k ∈ D, k ∉ X → ⟪a, α k⟫ = 0) ∧ ∀ z, IsPartOn α D X a z → v (g z) = -(g z)}
  let counts := {k : ℕ | ∃ g, InW α (D : Set ι) g ∧ k = (A g).ncard}
  change sSup counts = 1
  have hsub (g : Module.End ℝ V) : A g ⊆ {L} := fun a h => honly a h.1 h.2.1
  have hupper : 1 ∈ upperBounds counts := by
    rintro _ ⟨g, _, rfl⟩
    simpa only [Set.ncard_singleton] using Set.ncard_le_ncard (hsub g)
  have hqA : A q = {L} := Set.Subset.antisymm (hsub q) (Set.singleton_subset_iff.mpr ⟨hroot, hort, hneg⟩)
  exact le_antisymm (csSup_le' hupper) (le_csSup ⟨1, hupper⟩ ⟨q, hq, by simp [hqA]⟩)

private theorem odd_path_oriented [DecidableEq ι] {D X Y : Finset ι} {v : Module.End ℝ V}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1) (hc : LSC31U.AreColourClasses α D X Y)
    (hv : InW α (D : Set ι) v) (hell : LSC31U.IsEllipticIn α D v)
    (ho : Odd D.card) (hn0 : 0 < D.card) (e : Fin D.card → ι) (he : Function.Injective e)
    (hm : ∀ i, e i ∈ D) (hen : ∀ k ∈ D, ∃ i, e i = k)
    (hedge : ∀ i j : Fin D.card, i.val < j.val → ((diagram α).Adj (e i) (e j) ↔ i.val+1 = j.val))
    (hsimple : ∀ i ∈ D, ∀ j ∈ D, (diagram α).Adj i j → 2 * ⟪α i, α j⟫ = -1)
    (hfirst : e ⟨0,hn0⟩ ∈ X) :
    nMax α D (X : Set ι) v = 1 ∧ nMax α D (Y : Set ι) v = 0 ∧ (X.card : ℤ) - (Y.card : ℤ) = 1 := by
  classical
  let n := D.card
  let first : Fin n := ⟨0,hn0⟩
  have hadj (i j : Fin n) (hij : i.val+1 = j.val) : (diagram α).Adj (e i) (e j) :=
    (hedge i j (by omega)).mpr hij
  have hcol := even_nodes_of_initial_colour hn0 hfirst (alternate_membership hm hc hadj)
  obtain ⟨P, hβ, hi, hs⟩ := path_difference_model (α ∘ e)
    (path_gram (α := α) (e := e) he hm hn hedge hsimple)
  let L := P 0 - P (Fin.last n)
  have htel : ∑ k ∈ D, α k = L := sum_simple_on_path e he hm hen P hβ
  have honly {Z O : Finset ι} (hcZ : LSC31U.AreColourClasses α D Z O) (a : V)
      (ha : IsPosRootIn α D a) (hort : ∀ k ∈ D, k ∉ (Z : Set ι) → ⟪a, α k⟫ = 0) :
      a = L ∧ e first ∈ Z :=
    positive_boundary_root hn0 hm hen hcZ hli hadj hβ hi hs htel ha hort
  refine ⟨?_, ?_, odd_path_colour_difference e he hm hen hc ho hcol⟩
  · have hroot : IsPosRootIn α D L := by
      let t := Equiv.swap first.succ (Fin.last n)
      obtain ⟨g, hg, hgt⟩ := realise_path_permutation e hm P hs t
      have hleft : t first.castSucc = 0 := by
        rw [show first.castSucc = 0 from rfl]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [first]))
          (Fin.ne_of_val_ne (by simpa using hn0.ne))
      have hright : t first.succ = Fin.last n := Equiv.swap_apply_left ..
      refine ⟨⟨g,hg, e first, hm _, ?_⟩, fun _ => 1, by simpa using htel.symm, by simp⟩
      change L = g ((α ∘ e) first)
      rw [← hβ first, hgt, hleft, hright]
    have hort : ∀ k ∈ D, k ∉ (X : Set ι) → ⟪L, α k⟫ = 0 := by
      intro k hk hX
      obtain ⟨i,rfl⟩ := hen k hk
      have hodd : ¬ Even i.val := fun h => hX ((hcol i).mpr h)
      have h₀ : (0 : Fin (n+1)) ≠ i.castSucc := by
        intro h
        have hi₀ := congrArg Fin.val h
        exact hodd (by simp only [Fin.val_zero, Fin.val_castSucc] at hi₀; rw [← hi₀]; decide)
      have h₁ : Fin.last n ≠ i.succ := by
        intro h
        have heq : n = i.val+1 := congrArg Fin.val h
        apply hodd
        rw [Nat.even_iff]
        have hh : Odd n := ho
        rw [Nat.odd_iff] at hh
        omega
      have h₂ : (0 : Fin (n+1)) ≠ i.succ := Fin.ne_of_val_ne (by simp)
      have h₃ : Fin.last n ≠ i.castSucc := Fin.ne_of_val_ne (by simpa using i.isLt.ne')
      have h := hi i 0 (Fin.last n)
      simp only [h₀, h₁, h₂, h₃, ↓reduceIte, sub_zero] at h
      rw [real_inner_comm]
      change ⟪α (e i), P 0 - P (Fin.last n)⟫ = 0
      change 2 * ⟪α (e i), P 0 - P (Fin.last n)⟫ = 0 at h
      linarith only [h]
    obtain ⟨σ, hσ⟩ := perm_of_path_word e hen P hs hv
    have htrans := elliptic_path_perm_transitive e hm P hβ hi hell σ hσ
    obtain ⟨τ, hτ⟩ := conj_rotate_of_transitive hn0 σ htrans
    obtain ⟨q, hq, hqτ⟩ := realise_path_permutation e hm P hs τ
    apply nMax_one_of_unique_root L (fun a ha hor => (honly hc a ha hor).1) hroot hort q hq
    rintro z ⟨c, hcoef, hz⟩
    have hh : ∑ k ∈ D, c k • α k = ∑ k ∈ D, (1 : ℝ) • α k := by simpa using hcoef.symm.trans htel.symm
    have hc1 := linearIndependent_iff'ₛ.mp hli D c (fun _ => (1:ℝ)) hh
    have hpart : z = ∑ i : Fin n with Even i.val, (P i.castSucc - P i.succ) := by
      rw [hz, Finset.sum_filter, sum_on_path e he hm hen, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mem_coe, hcol, hc1 _ (hm i), one_smul, hβ, Function.comp_apply]
    rw [hpart]
    simp only [map_sum, hqτ, hσ, hτ]
    exact rotate_even_edges ho (P ∘ τ)
  · have hcount (w : Module.End ℝ V) : NCount α D (Y : Set ι) w = 0 := by
      by_contra h
      obtain ⟨a, ha, hort, _⟩ := Set.nonempty_of_ncard_ne_zero h
      exact Finset.disjoint_left.mp hc.2.1 hfirst (honly (colour_symm hc) a ha hort).2
    apply Nat.eq_zero_of_le_zero
    unfold nMax
    apply csSup_le'
    rintro k ⟨w, _, rfl⟩
    simp [hcount]

/-- Equality SWI on all simply laced paths, uniformly in the rank. -/
theorem equality_of_simply_laced_path [DecidableEq ι] {D X Y : Finset ι} {v : Module.End ℝ V}
    (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖ = 1) (hp : LSC31U.IsPathDiagram α D)
    (hc : LSC31U.AreColourClasses α D X Y) (hv : InW α (D : Set ι) v)
    (hell : LSC31U.IsEllipticIn α D v)
    (hsimple : ∀ i ∈ D, ∀ j ∈ D, (diagram α).Adj i j → 2 * ⟪α i, α j⟫ = -1) :
    (nMax α D (X : Set ι) v : ℤ) - (nMax α D (Y : Set ι) v : ℤ) = (X.card : ℤ) - (Y.card : ℤ) := by
  classical
  by_cases hev : Even D.card
  · rw [nMax_even_simply_laced_path hn hp hc hev hsimple,
        nMax_even_simply_laced_path hn hp (colour_symm hc) hev hsimple, card_eq_of_even_path hp hc hev]
    simp
  have ho := Nat.not_even_iff_odd.mp hev
  have hp₀ : 0 < D.card := by obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨e, he, hm, hen, hedge⟩ := path_numbering hp
  have hu : D ⊆ X ∪ Y := hc.1.ge
  have h := Finset.mem_union.mp (hu (hm ⟨0,hp₀⟩))
  rcases h with hx | hy
  · obtain ⟨hX, hY, hdiff⟩ := odd_path_oriented hli hn hc hv hell ho hp₀ e he hm hen hedge hsimple hx
    simp [hX, hY, hdiff]
  · obtain ⟨hY, hX, hdiff⟩ := odd_path_oriented hli hn (colour_symm hc) hv hell ho hp₀ e he hm hen hedge hsimple hy
    rw [hX, hY]
    omega

end OppositionCount

namespace OppositionCount.PerpendicularCount

open L65C31 Matrix

open scoped RealInnerProductSpace

variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [DecidableEq ι] {α : ι → V}

private theorem ordered_equiv (D : Finset ι) :
    ∃ e : Fin D.card ≃ ↥D, LSC31U.IsPathDiagram α D →
      ∀ i j : Fin D.card, i.val < j.val →
        (⟪α (e i), α (e j)⟫ ≠ 0 ↔ i.val + 1 = j.val) := by
  classical
  by_cases hp : LSC31U.IsPathDiagram α D
  · obtain ⟨f,hf,hm,hs,ha⟩ := path_numbering hp
    let g (i) : D := ⟨f i,hm i⟩
    have hg : Function.Bijective g := ⟨fun i j hij => hf (congrArg Subtype.val hij),
      fun j => by obtain ⟨i,hi⟩ := hs j j.property; exact ⟨i,Subtype.ext hi⟩⟩
    refine ⟨Equiv.ofBijective g hg,fun _ i j hij => ?_⟩
    change ⟪α (f i), α (f j)⟫ ≠ 0 ↔ _
    have hne : f i ≠ f j := hf.ne (Fin.ne_of_val_ne hij.ne)
    exact ⟨fun h => (ha i j hij).mp ⟨hne,h⟩,fun h => ((ha i j hij).mpr h).2⟩
  · exact ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm,fun h => (hp h).elim⟩

private theorem reindexed_colour_card {n : ℕ} {D : Finset ι} (e : Fin n ≃ ↥D) (S : Finset ι) (h : S ⊆ D) :
    (Finset.univ.filter (fun i : Fin n => (e i).val ∈ S)).card = S.card := by
  classical
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi; exact (Finset.mem_filter.mp hi).2
  · exact fun _ _ _ _ he => e.injective (Subtype.ext he)
  · intro j hj
    let i := e.symm ⟨j,h hj⟩
    have hi : (e i).val = j := by simp [i]
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi ▸ hj⟩,hi⟩

private theorem maximizing_coordinate_transport {n : ℕ} {D : Finset ι} (e : Fin n ≃ ↥D)
    (hli : LinearIndependent ℝ α) (hB : FLK.IsFinIrr (Matrix.gram ℝ (fun i => α (e i))))
    (hfin : Set.Finite {a : V | IsPosRootIn α D a}) (S : Finset ι) (v : Module.End ℝ V)
    (M : FLK.Mat n) (hM : ∀ x, Fintype.linearCombination ℝ (fun i => α (e i)) (M *ᵥ x) =
        v (Fintype.linearCombination ℝ (fun i => α (e i)) x)) :
    ∃ Q, FLK.InW (Matrix.gram ℝ (fun i => α (e i))) Q ∧
      nMax α D (S : Set ι) v = transportedCard (Matrix.gram ℝ (fun i => α (e i)))
        (Finset.univ.filter (fun i => (e i).val ∈ S)) M Q ∧
      ∀ P, FLK.InW (Matrix.gram ℝ (fun i => α (e i))) P →
        transportedCard (Matrix.gram ℝ (fun i => α (e i))) (Finset.univ.filter (fun i => (e i).val ∈ S)) M P
          ≤ nMax α D (S : Set ι) v := by
  classical
  obtain ⟨q,hq,hm,hmax⟩ := exists_maximizing_transport (S : Set ι) v hfin
  obtain ⟨Q,hQ,hqQ⟩ := coordinates_of_word e hB hq
  refine ⟨Q,hQ,hm.trans (transportedCard_eq e hli hB S M Q v q hM hqQ).symm,?_⟩
  intro P hP
  obtain ⟨p,hp,hpP⟩ := word_of_coordinates e hB hP
  rw [transportedCard_eq e hli hB S M P v p hM hpP]
  exact hmax p hp

end OppositionCount.PerpendicularCount

/-- The colour-difference theorem for paths and for groups without central negation. -/
private theorem noncentral_colour_difference : LSC31U.T9Statement := by
  classical
  intro V _ _ ι _ _ α hli hn hang D X Y hconn hcols hroute v hv hell
  by_cases hsmall : D.card ≤ 2
  · exact OppositionCount.equality_of_card_le_two hli hn hconn hcols hv hell hsmall
  by_cases hA : LSC31U.IsPathDiagram α D ∧
      ∀ i ∈ D, ∀ j ∈ D, (L65C31.diagram α).Adj i j → 2 * inner ℝ (α i) (α j) = -1
  · exact OppositionCount.equality_of_simply_laced_path hli hn hA.1 hcols hv hell hA.2
  by_cases hzero : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), v x = -x → x = 0
  · by_cases hpath : LSC31U.IsPathDiagram α D
    · exact OppositionCount.equality_on_path_of_no_neg_eigenvector hli hpath hcols hv hell hzero
    have hz (S : Set ι) : L65C31.nMax α D S v = 0 := by
      by_contra h
      obtain ⟨x, hx, hne, he⟩ := OppositionCount.exists_neg_eigenvector_of_nMax_ne_zero
        (fun i _ => hli.ne_zero i) h
      exact hne (hzero _ hx he)
    suffices X.card = Y.card by simp [hz, this]
    have heven := OppositionCount.even_card_of_no_real_eigenvectors hli hv hell hzero
    have hout := hroute.resolve_left hpath
    have hab := Finset.card_union_of_disjoint hcols.2.1
    rw [hcols.1] at hab
    have hx : ¬ X.card+2 ≤ Y.card := fun h =>
      hout (OppositionCount.PerpendicularCount.negation_of_colour_gap hli hn hang hconn hcols h)
    have hy : ¬ Y.card+2 ≤ X.card := fun h =>
      hout (OppositionCount.PerpendicularCount.negation_of_colour_gap hli hn hang hconn
        (OppositionCount.colour_symm hcols) h)
    obtain ⟨k,hk⟩ := heven
    omega
  · by_cases hfull : ∀ x ∈ Submodule.span ℝ (α '' (D : Set ι)), v x = -x
    · rw [OppositionCount.nMax_eq_card_of_negation hli hn hang hconn
          (show LSC31U.IsColourClass α D X from ⟨Y, hcols⟩) hv hfull,
        OppositionCount.nMax_eq_card_of_negation hli hn hang hconn
          (show LSC31U.IsColourClass α D Y from ⟨X, OppositionCount.colour_symm hcols⟩) hv hfull]
    · push Not at hzero hfull
      have hfin := OppositionCount.PerpendicularCount.finite_positive_roots hli hn hang hconn hcols
      obtain ⟨e,hordered⟩ := OppositionCount.PerpendicularCount.ordered_equiv (α := α) D
      have hB := OppositionCount.PerpendicularCount.connected_gram e hli hn hang hconn
      obtain ⟨M,hM,hm⟩ := OppositionCount.PerpendicularCount.coordinates_of_word e hB hv
      obtain ⟨qX,hqX,hX,hmaxX⟩ := OppositionCount.PerpendicularCount.maximizing_coordinate_transport e hli hB hfin X v M hm
      obtain ⟨qY,hqY,hY,hmaxY⟩ := OppositionCount.PerpendicularCount.maximizing_coordinate_transport e hli hB hfin Y v M hm
      rw [hX] at hmaxX ⊢
      rw [hY] at hmaxY ⊢
      let β := fun i : Fin D.card => α (e i)
      let B := Matrix.gram ℝ β
      let χ (i : Fin D.card) : ℤ := if (e i).val ∈ X then 0 else 1
      have hχ : OppositionCount.PerpendicularCount.FLK.IsBip B χ :=
        OppositionCount.PerpendicularCount.reindexed_colouring e hcols
      have hdiag (i) : B i i = 1 := by
        change inner ℝ (α (e i)) (α (e i)) = 1
        rw [real_inner_self_eq_norm_sq,hn]; norm_num
      have hxset : Finset.univ.filter (fun i => (e i).val ∈ X) =
          OppositionCount.PerpendicularCount.FLKAux.colourNodes χ 0 := by
        ext i; by_cases hi : (e i).val ∈ X <;> simp [OppositionCount.PerpendicularCount.FLKAux.colourNodes,χ,hi]
      have hyset : Finset.univ.filter (fun i => (e i).val ∈ Y) =
          OppositionCount.PerpendicularCount.FLKAux.colourNodes χ 1 := by
        ext i
        have hpart : (e i).val ∉ X ↔ (e i).val ∈ Y := by
          have h : (e i).val ∈ X ∪ Y := hcols.1 ▸ (e i).property
          exact ⟨(Finset.mem_union.mp h).resolve_left,fun hy hx => Finset.disjoint_left.mp hcols.2.1 hx hy⟩
        by_cases hi : (e i).val ∈ X <;> simp [OppositionCount.PerpendicularCount.FLKAux.colourNodes,χ,hi,← hpart]
      rw [hxset] at hmaxX ⊢
      rw [hyset] at hmaxY ⊢
      have hxcard := OppositionCount.PerpendicularCount.reindexed_colour_card e X (hcols.1 ▸ Finset.subset_union_left)
      have hycard := OppositionCount.PerpendicularCount.reindexed_colour_card e Y (hcols.1 ▸ Finset.subset_union_right)
      rw [hxset] at hxcard
      rw [hyset] at hycard
      have hell' (x : Fin D.card → ℝ) (hx : Matrix.mulVec M x = x) : x = 0 := by
        let F := Fintype.linearCombination ℝ β
        have hF : Function.Injective F := (hli.comp (fun i : Fin D.card => (e i).val)
          (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
        have hz : F x ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
          rw [show F x = ∑ i, x i • β i from Fintype.linearCombination_apply ..]
          apply Submodule.sum_mem
          exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,(e i).property,rfl⟩)
        have h := hm x
        rw [hx] at h
        apply hF
        rw [map_zero]
        exact hell _ hz h.symm
      by_cases hcentral : OppositionCount.PerpendicularCount.FLK.InW B (-1)
      · have hp := hroute.resolve_right (not_not_intro (OppositionCount.PerpendicularCount.hasNeg_of_coordinates e hB hcentral))
        rw [← hxcard,← hycard]
        exact OppositionCount.PerpendicularCount.central_path_equality hB hχ hdiag (hordered hp)
          hcentral hM hell' hqX hqY hmaxX hmaxY
      · obtain ⟨p,t,K,hK,hcol,hgraph,hkernel,k,hKK,hinv,hcoord,htone,halt⟩ :=
          OppositionCount.PerpendicularCount.FLKAux.endpoint_perm hB hχ
        by_cases hk : k % 2 = 0
        · have hkeep (i) : χ (p i) = χ i := by simpa [OppositionCount.PerpendicularCount.FLKAux.tone,hk] using htone i
          have hmove : ∃ i, p i ≠ i := by
            by_contra! h
            have hI : K = 1 := Matrix.ext_of_mulVec_single (fun i => by
              change Matrix.mulVec K (OppositionCount.PerpendicularCount.FLK.root i) = _
              rw [hcol,h,Matrix.one_mulVec]; rfl)
            exact hcentral (hI ▸ hK)
          have hbranch : ¬ LSC31U.IsPathDiagram α D := by
            intro hp
            apply hA
            refine ⟨hp,fun i hi j hj hij => ?_⟩
            let u := e.symm ⟨i,hi⟩
            let z := e.symm ⟨j,hj⟩
            have hu : (e u).val = i := by simp [u]
            have hz : (e z).val = j := by simp [z]
            have hf : Function.Injective (fun i : Fin D.card => (e i).val) := Subtype.val_injective.comp e.injective
            have he := OppositionCount.PerpendicularCount.path_simple_of_colour_preserving_opposition β
              (fun a => hn (e a)) (fun a b hab => hang _ _ (hf.ne hab)) hB hχ (hordered hp)
              p hkeep hmove hgraph u z (by
                change u ≠ z ∧ inner ℝ (α (e u)) (α (e z)) ≠ 0
                exact ⟨fun h => hij.1 (hu.symm.trans ((congrArg (fun k => (e k).val) h).trans hz)),
                  by simpa only [hu,hz] using hij.2⟩)
            simpa only [β,hu,hz] using he
          let s := (k+2)/2
          have hs (u : ℤ) (hu : u=0 ∨ u=1) : (OppositionCount.PerpendicularCount.FLK.colProd B χ (1-u) *
              OppositionCount.PerpendicularCount.FLK.colProd B χ u)^s = -K := by
            rw [← OppositionCount.PerpendicularCount.FLKAux.alt_even,show 2*s=k+2 from by dsimp [s]; omega]
            exact halt u hu
          have hf : Function.Injective (fun i : Fin D.card => (e i).val) := Subtype.val_injective.comp e.injective
          have hli' : LinearIndependent ℝ β := hli.comp _ hf
          have hadj (i j) : (L65C31.diagram β).Adj (p i) (p j) ↔ (L65C31.diagram β).Adj i j := by
            have had (a b) : OppositionCount.PerpendicularCount.FLKAux.adjacency B χ a b ≠ 0 ↔ (L65C31.diagram β).Adj a b := by
              rw [OppositionCount.PerpendicularCount.FLKAux.adjacency_entries hB hχ]
              by_cases he : a=b
              · subst b; simp
              · change _ ↔ a ≠ b ∧ B a b ≠ 0
                have hne : α (e a) ≠ 0 := hli.ne_zero _
                simp [he,B,β,hne]
            rw [← had,← had,hgraph]
          rw [← hxcard,← hycard]
          apply OppositionCount.PerpendicularCount.fixed_opposition_equality hB hχ hdiag p hK hKK hinv hcol hcoord hkeep s hs _ hM hell' hqX hqY hmaxX hmaxY
          exact OppositionCount.PerpendicularCount.twisted_support_balance β hli' (fun i => hn (e i))
            (fun i j hij => hang _ _ (hf.ne hij)) hB hχ p hinv hadj hmove hK hcol
        · let S := OppositionCount.PerpendicularCount.FLKAux.colourNodes χ 0
          let T := OppositionCount.PerpendicularCount.FLKAux.colourNodes χ 1
          have hst (i) : p i ∈ T ↔ i ∈ S := by
            have hh := htone i
            simp only [OppositionCount.PerpendicularCount.FLKAux.tone,hk,↓reduceIte] at hh
            simp [S,T,OppositionCount.PerpendicularCount.FLKAux.colourNodes,hh]
          have hts (i) : p i ∈ S ↔ i ∈ T := by simpa [hinv i] using (hst (p i)).symm
          have hcard : S.card = T.card := by
            apply Finset.card_bij (fun i _ => p i)
            · exact fun i hi => (hst i).mpr hi
            · exact fun _ _ _ _ h => p.injective h
            · intro i hi; exact ⟨p i,(hts i).mpr hi,hinv i⟩
          have hXY := OppositionCount.PerpendicularCount.opposition_transport hB p hK hcol hKK hcoord hst M qX
          have hYX := OppositionCount.PerpendicularCount.opposition_transport hB p hK hcol hKK hcoord hts M qY
          have h₁ := hmaxY _ (OppositionCount.PerpendicularCount.FLKAux.group_product hqX hK)
          have h₂ := hmaxX _ (OppositionCount.PerpendicularCount.FLKAux.group_product hqY hK)
          change S.card = X.card at hxcard
          change T.card = Y.card at hycard
          rw [← hXY] at h₁
          rw [← hYX] at h₂
          have heq := le_antisymm h₁ h₂
          rw [heq,hxcard.symm,hycard.symm,hcard]
          simp

private theorem coordinate_neg_dimension [Fintype ι] {D : Finset ι} {n : ℕ}
    (e : Fin n ≃ ↥D) (li : LinearIndependent ℝ α) {v : Module.End ℝ V}
    {M : OppositionCount.PerpendicularCount.FLK.Mat n}
    (hm : ∀ x, Fintype.linearCombination ℝ (fun i => α (e i)) (Matrix.mulVec M x) =
      v (Fintype.linearCombination ℝ (fun i => α (e i)) x)) :
    (Module.finrank ℝ (OppositionCount.PerpendicularCount.FLK.Neg M) : ℤ) = fixDim α D (-v) := by
  classical
  let F := Fintype.linearCombination ℝ (fun i => α (e i))
  have inj : Function.Injective F := (li.comp _ (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
  have range : LinearMap.range F=parSpan α D := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [show F x=∑ i, x i • α (e i) from Fintype.linearCombination_apply ..]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,(e i).2,rfl⟩))
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      refine ⟨Pi.single (e.symm ⟨i,hi⟩) 1,?_⟩
      simp [F]
  have iff (x) : x ∈ OppositionCount.PerpendicularCount.FLK.Neg M ↔ F x ∈ fixedWithin α D (-v) := by
    rw [OppositionCount.PerpendicularCount.FLKAux.mem_neg,negFixed_iff]
    have hx : F x ∈ parSpan α D := range ▸ LinearMap.mem_range_self _ _
    rw [and_iff_right hx,←hm,←map_neg]
    exact inj.eq_iff.symm
  let f := (F.comp (OppositionCount.PerpendicularCount.FLK.Neg M).subtype).codRestrict _ (fun x => (iff _).mp x.2)
  have hbij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (inj (congrArg Subtype.val eq))
    · intro y
      obtain ⟨x,hx⟩ := (range.symm ▸ y.2.1 : y.val ∈ LinearMap.range F)
      exact ⟨⟨x,(iff x).mpr (hx.symm ▸ y.2)⟩,Subtype.ext hx⟩
  exact_mod_cast (LinearEquiv.ofBijective f hbij).finrank_eq

private theorem opposition_fixes_branch (F : DiagramData α) (path : ¬ IsPathDiagram α F.D)
    {n : ℕ} (e : Fin n ≃ ↥F.D) (p : Equiv.Perm (Fin n))
    (adj : ∀ i j, (diagram (fun i => α (e i))).Adj (p i) (p j) ↔ (diagram (fun i => α (e i))).Adj i j) :
    ∃ i, p i=i := by
  classical
  obtain ⟨tree,bound,uniq⟩ := finite_diagram_tree F
  obtain ⟨b,_,single,_,_,_⟩ := (tree_path_or_triod F.D F.connected tree bound uniq).resolve_left path
  have hb : b ∈ branchNodes α F.D := single ▸ Finset.mem_singleton_self _
  let f := fun i : Fin n => (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let D := F.D
  have allImages (d : DecidableEq ι) : @Finset.image _ _ d f Finset.univ=D := by
    ext j
    exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact (e i).2,
      fun h => Finset.mem_image.mpr ⟨e.symm ⟨j,h⟩,Finset.mem_univ _,by simp [f]⟩⟩
  have im : Finset.univ.image f=F.D := allImages _
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (im.symm ▸ (Finset.mem_filter.mp hb).1)
  have image (k : Fin n) : f k ∈ branchNodes α F.D ↔ k ∈ branchNodes (fun i => α (e i)) Finset.univ := by
    have eq := image_branch_mem (β := fun i => α (e i)) (γ := α) f inj
      (fun i j => and_congr inj.ne_iff Iff.rfl) (Finset.univ : Finset (Fin n)) k
    rwa [allImages] at eq
  have m := (image i).mp (eq.symm ▸ hb)
  have hpi := (image_branch_mem _ p.injective adj Finset.univ i).mpr m
  have pu (d : DecidableEq (Fin n)) : @Finset.image _ _ d p Finset.univ=Finset.univ := by
    ext j; simp [p.surjective j]
  rw [pu] at hpi
  have h := (image (p i)).mpr hpi
  rw [single,Finset.mem_singleton] at h
  exact ⟨i,inj (h.trans eq.symm)⟩

private theorem noncentral_negative_count [Fintype ι] {D X Y : Finset ι} (F : DiagramData α)
    (hd : F.D=D) (hli : LinearIndependent ℝ α) (hn : ∀ i, ‖α i‖=1)
    (hang : ∀ i j, i ≠ j → ∃ m : ℕ, 2 ≤ m ∧
      ⟪α i,α j⟫ = -(‖α i‖ * ‖α j‖) * Real.cos (Real.pi / m))
    (hconn : Connected α (D : Set ι)) (hcols : AreColourClasses α D X Y) (path : ¬ IsPathDiagram α D)
    (noncentral : ¬ HasNegOneIn α D) (v : Module.End ℝ V) (hv : InW α (D : Set ι) v)
    (hell : IsEllipticIn α D v) :
    nMax α D (X : Set ι) v + nMax α D (Y : Set ι) v = Module.finrank ℝ (fixedWithin α D (-v)) := by
  classical
  have hfin := OppositionCount.PerpendicularCount.finite_positive_roots hli hn hang hconn hcols
  obtain ⟨e,hordered⟩ := OppositionCount.PerpendicularCount.ordered_equiv (α := α) D
  have hB := OppositionCount.PerpendicularCount.connected_gram e hli hn hang hconn
  obtain ⟨M,hM,hm⟩ := OppositionCount.PerpendicularCount.coordinates_of_word e hB hv
  obtain ⟨qX,hqX,hX,hmaxX⟩ := OppositionCount.PerpendicularCount.maximizing_coordinate_transport e hli hB hfin X v M hm
  obtain ⟨qY,hqY,hY,hmaxY⟩ := OppositionCount.PerpendicularCount.maximizing_coordinate_transport e hli hB hfin Y v M hm
  rw [hX] at hmaxX ⊢
  rw [hY] at hmaxY ⊢
  let β := fun i : Fin D.card => α (e i)
  let B := Matrix.gram ℝ β
  let χ (i : Fin D.card) : ℤ := if (e i).val ∈ X then 0 else 1
  have hχ : OppositionCount.PerpendicularCount.FLK.IsBip B χ :=
    OppositionCount.PerpendicularCount.reindexed_colouring e hcols
  have hdiag (i) : B i i = 1 := by
    change inner ℝ (α (e i)) (α (e i)) = 1
    rw [real_inner_self_eq_norm_sq,hn]; norm_num
  have hxset : Finset.univ.filter (fun i => (e i).val ∈ X) =
      OppositionCount.PerpendicularCount.FLKAux.colourNodes χ 0 := by
    ext i; by_cases hi : (e i).val ∈ X <;> simp [OppositionCount.PerpendicularCount.FLKAux.colourNodes,χ,hi]
  have hyset : Finset.univ.filter (fun i => (e i).val ∈ Y) =
      OppositionCount.PerpendicularCount.FLKAux.colourNodes χ 1 := by
    ext i
    have hpart : (e i).val ∉ X ↔ (e i).val ∈ Y := by
      have h : (e i).val ∈ X ∪ Y := hcols.1 ▸ (e i).property
      exact ⟨(Finset.mem_union.mp h).resolve_left,fun hy hx => Finset.disjoint_left.mp hcols.2.1 hx hy⟩
    by_cases hi : (e i).val ∈ X <;> simp [OppositionCount.PerpendicularCount.FLKAux.colourNodes,χ,hi,← hpart]
  rw [hxset] at hmaxX ⊢
  rw [hyset] at hmaxY ⊢
  have hell' (x : Fin D.card → ℝ) (hx : Matrix.mulVec M x = x) : x = 0 := by
    let F := Fintype.linearCombination ℝ β
    have hF : Function.Injective F := (hli.comp (fun i : Fin D.card => (e i).val)
      (Subtype.val_injective.comp e.injective)).fintypeLinearCombination_injective
    have hz : F x ∈ Submodule.span ℝ (α '' (D : Set ι)) := by
      rw [show F x = ∑ i, x i • β i from Fintype.linearCombination_apply ..]
      apply Submodule.sum_mem
      exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,(e i).property,rfl⟩)
    have h := hm x
    rw [hx] at h
    apply hF
    rw [map_zero]
    exact hell _ hz h.symm
  have hcentral : ¬ OppositionCount.PerpendicularCount.FLK.InW B (-1) := fun hm =>
    noncentral (OppositionCount.PerpendicularCount.hasNeg_of_coordinates e hB hm)
  obtain ⟨p,t,K,hK,hcol,hgraph,hkernel,k,hKK,hinv,hcoord,htone,halt⟩ :=
    OppositionCount.PerpendicularCount.FLKAux.endpoint_perm hB hχ
  have hmove : ∃ i, p i ≠ i := by
    by_contra! h
    have hI : K = 1 := Matrix.ext_of_mulVec_single (fun i => by
      change Matrix.mulVec K (OppositionCount.PerpendicularCount.FLK.root i) = _
      rw [hcol,h,Matrix.one_mulVec]; rfl)
    exact hcentral (hI ▸ hK)
  have hf : Function.Injective (fun i : Fin D.card => (e i).val) := Subtype.val_injective.comp e.injective
  have hli' : LinearIndependent ℝ β := hli.comp _ hf
  have hadj (i j) : (L65C31.diagram β).Adj (p i) (p j) ↔ (L65C31.diagram β).Adj i j := by
    have had (a b) : OppositionCount.PerpendicularCount.FLKAux.adjacency B χ a b ≠ 0 ↔ (L65C31.diagram β).Adj a b := by
      rw [OppositionCount.PerpendicularCount.FLKAux.adjacency_entries hB hχ]
      by_cases he : a=b
      · subst b; simp
      · change _ ↔ a ≠ b ∧ B a b ≠ 0
        have hne : α (e a) ≠ 0 := hli.ne_zero _
        simp [he,B,β,hne]
    rw [← had,← had,hgraph]
  have fixed : ∃ i, p i=i := by
    subst D
    exact opposition_fixes_branch F path e p hadj
  have hk : k%2=0 := by
    obtain ⟨i,hi⟩ := fixed
    have ht := htone i
    by_contra h
    simp only [hi,OppositionCount.PerpendicularCount.FLKAux.tone,if_neg h] at ht
    omega
  have hkeep (i) : χ (p i)=χ i := by simpa [OppositionCount.PerpendicularCount.FLKAux.tone,hk] using htone i
  let s := (k+2)/2
  have hs (u : ℤ) (hu : u=0 ∨ u=1) : (OppositionCount.PerpendicularCount.FLK.colProd B χ (1-u) *
      OppositionCount.PerpendicularCount.FLK.colProd B χ u)^s = -K := by
    rw [← OppositionCount.PerpendicularCount.FLKAux.alt_even,show 2*s=k+2 from by dsimp [s]; omega]
    exact halt u hu
  have count := OppositionCount.PerpendicularCount.fixed_opposition_sum hB hχ hdiag p hK hKK hinv hcol hcoord hkeep s hs
    (OppositionCount.PerpendicularCount.twisted_support_balance β hli' (fun i => hn (e i))
      (fun i j hij => hang _ _ (hf.ne hij)) hB hχ p hinv hadj hmove hK hcol) hM hell' hqX hqY hmaxX hmaxY
  rw [count]
  exact_mod_cast coordinate_neg_dimension e hli hm

open OppositionCount.PerpendicularCount OppositionCount.PerpendicularCount.FLKAux Matrix in
private theorem opposition_on_branched_subsets (F : DiagramData α) (noncentral : ¬ HasNegOneIn α F.D) :
    ∃ w, InW α (F.D : Set ι) w ∧ (∀ i ∈ F.D, ∃ j ∈ F.D, w (α i) = -α j ∧ w (α j) = -α i) ∧
      ∀ A : Finset V, (A : Set V) ⊆ α '' (F.D : Set ι) → (∀ a ∈ A, w a = -a) →
        ∀ b ∈ A, (neighborsIn id A b).card ≤ 2 := by
  classical
  let e := (Fintype.equivFin ↥F.D).symm
  let β := fun i => α (e i)
  let χ (i) : ℤ := if (e i).val ∈ F.J then 0 else 1
  have hB := connected_gram e F.independent F.unit F.angle F.connected
  have bip := reindexed_colouring e F.colours
  obtain ⟨p,_,K,hK,col,_,_,_,_,hinv,_,_,_⟩ := endpoint_perm hB bip
  obtain ⟨w,hw,rep⟩ := word_of_coordinates e hB hK
  have act (i) : w (β i) = -β (p i) := by
    have h := rep (FLK.root i)
    rw [Matrix.neg_mulVec,col,map_neg] at h
    simpa [β,FLK.root] using h.symm
  have moved : ∃ i, p i ≠ i := by
    by_contra! h
    apply noncentral
    have eq : K=1 := Matrix.ext_of_mulVec_single (fun i => by
      change K *ᵥ FLK.root i=_
      rw [col,h,Matrix.one_mulVec]; rfl)
    exact hasNeg_of_coordinates e hB (eq ▸ hK)
  have inj := Subtype.val_injective.comp e.injective
  have li : LinearIndependent ℝ β := F.independent.comp _ inj
  have pair := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) w).mp (word_norm F.unit hw)
  have adj (i j) : (diagram β).Adj (p i) (p j) ↔ (diagram β).Adj i j := by
    have wt := pair (β i) (β j)
    rw [act,act,inner_neg_left,inner_neg_right,neg_neg] at wt
    exact and_congr p.injective.ne_iff (by rw [wt])
  refine ⟨w,hw,?_,?_⟩
  · intro j hj
    let i := e.symm ⟨j,hj⟩
    refine ⟨(e (p i)).val,(e _).2,?_,?_⟩
    · simpa [β,i] using act i
    · have h := act (p i)
      rw [hinv i] at h
      simpa [β,i] using h
  · intro A axes fix b hb
    letI : Nonempty (Fin (Fintype.card ↥F.D)) := ⟨e.symm ⟨F.connected.1.choose,F.connected.1.choose_spec⟩⟩
    let r := Function.invFun β
    have left : Function.LeftInverse r β := Function.leftInverse_invFun li.injective
    have eq (a) (ha : a ∈ A) : β (r a)=a := by
      obtain ⟨j,hj,rfl⟩ := axes ha
      have hj' : β (e.symm ⟨j,hj⟩)=α j := by simp [β]
      rw [←hj',left]
    have fixed (a) (ha : a ∈ A) : p (r a)=r a := by
      apply li.injective
      apply neg_injective
      rw [←act,eq a ha,fix a ha]
    apply le_trans _ (fixed_degree_bound β li (fun i => F.unit _) (fun i j h => F.angle _ _ (inj.ne h))
      hB p adj moved (r b) (fixed b hb))
    apply Finset.card_le_card_of_injOn r
    · intro a ha
      obtain ⟨am,edge⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,fixed a am⟩
      exact ⟨fun h => edge.1 ((eq b hb).symm.trans ((congrArg β h).trans (eq a am))),
        by simpa only [eq b hb,eq a am,id_eq] using edge.2⟩
    · intro a ha k hk h
      exact (eq a (Finset.mem_filter.mp ha).1).symm.trans ((congrArg β h).trans (eq k (Finset.mem_filter.mp hk).1))

private theorem support_between_dominant (F : DiagramData α) {w : Module.End ℝ V}
    (hw : InW α (F.D : Set ι) w) (x : V) (dom : ∀ i ∈ F.D, 0 ≤ ⟪α i,x⟫)
    (dom' : ∀ i ∈ F.D, 0 ≤ ⟪α i,w x⟫) :
    InW α ((F.D.filter fun i => ⟪α i,x⟫=0 : Finset ι) : Set ι) w := by
  classical
  choose weight weights using fun i : ι => pairing_vector F (fun j => if j=i then (1/2 : ℝ) else 0)
  have wg (i) (_ : i ∈ F.D) := weights i
  have sign (g) (hg : InW α (F.D : Set ι) g) (i) (hi : i ∈ F.D) := signed_root F hg hi
  obtain ⟨l,hl,wl,pre⟩ := ParabolicCount.positive_word F.independent F.unit sign hw
  obtain ⟨k,hk,kw,_⟩ := word_inverse F.unit hw
  obtain ⟨t,ht,kt,pre'⟩ := ParabolicCount.positive_word F.independent F.unit sign hk
  have a := ParabolicCount.dominant_word_height F.unit weight wg l hl pre x dom
  have b := (ParabolicCount.dominant_word_height F.unit weight wg t ht pre' (w x) dom').1
  dsimp only at a b
  rw [←wl] at a
  rw [←kt,←Module.End.mul_apply,kw,Module.End.one_apply] at b
  refine ⟨l,fun i hi => Finset.mem_filter.mpr ⟨hl i hi,?_⟩,wl⟩
  exact le_antisymm (le_of_not_gt (fun h => (a.2 i hi h).not_ge b)) (dom _ (hl i hi))

private theorem axes_word_iff {η : Type} {β : η → V} {D : Finset η} {w : Module.End ℝ V} :
    InW id (β '' (D : Set η)) w ↔ InW β (D : Set η) w := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    induction l with
    | nil => exact word_one
    | cons a l ih =>
      obtain ⟨i,hi,rfl⟩ := hl _ List.mem_cons_self
      exact word_mul ⟨[i],by simpa using hi,by simp⟩ (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
  · exact inW_image

private theorem negation_of_odd_branch_no_real [Fintype ι] (F : DiagramData α) {w : Module.End ℝ V}
    (hw : InW α (F.D : Set ι) w) (hp : fixedWithin α F.D w=⊥) (hm : fixedWithin α F.D (-w)=⊥)
    (odd : hasOddBranch α F.D) : HasNegOneIn α F.D := by
  classical
  by_contra noncentral
  have ell : IsEllipticIn α F.D w := fun x hx e =>
    (show x ∈ (⊥ : Submodule ℝ V) from hp ▸ (show x ∈ fixedWithin α F.D w from ⟨hx,sub_eq_zero.mpr e⟩))
  have bal := noncentral_colour_difference V ι α F.independent F.unit F.angle F.D F.J F.K
    F.connected F.colours (Or.inr noncentral) w hw ell
  have j := nMax_zero_of_negFixed_eq_bot F hw hm
  have k := nMax_zero_of_negFixed_eq_bot (swapDiagram F) hw hm
  change nMax α F.D (F.K : Set ι) w=0 at k
  have law := elliptic_law_no_real_eigenspaces F hw hp hm
  rw [correction_eq_diagram_test F hw hp hm,if_pos odd,j] at law
  have d : fixDim α F.D (-w)=0 := by change (Module.finrank ℝ (fixedWithin α F.D (-w)) : ℤ)=0; rw [hm]; simp
  rw [j,k] at bal
  split at law <;> omega

open Classical in
private theorem correction_component_diagram (F : DiagramData α) (v : Module.End ℝ V) {C : Finset V}
    (cc : IsComp id (simpleRays (correctionRoots α F.D v)) (C : Set V)) :
    ∃ G : DiagramData (fun i : C => (i.val : V)), G.D=Finset.univ := by
  classical
  let R := correctionRoots α F.D v
  have fin : (simpleRays R).Finite := (InvolutionCount.finite_positive_roots
    F.independent F.unit F.angle F.connected F.colours).subset (fun _ h => h.1.1)
  have c' : IsComp id (fin.toFinset : Set V) (C : Set V) := by simpa using cc
  have con := comp_connected c'
  have incl : (C : Set V) ⊆ simpleRays R := by
    obtain ⟨o,_,desc⟩ := cc
    intro a ha
    rw [desc] at ha
    exact ha.1
  obtain ⟨M,g,k,sub,hg,_,kg,_,eq⟩ := standard_positive_slice F (fixedWithin α F.D v ⊔ fixedWithin α F.D (-v))
  change g '' R = {b | IsPosRootIn α M b} at eq
  have simpRoot (i : C) : ∃ j ∈ M, α j = g i.val :=
    extreme_parabolic_simple (map_simple_ray kg eq (incl i.2))
  choose e he matchRoot using simpRoot
  have inv (a) : k (g a)=a := congrArg (fun f : Module.End ℝ V => f a) kg
  have inj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    exact (Function.LeftInverse.injective inv) ((matchRoot i).symm.trans ((congrArg α h).trans (matchRoot j)))
  let β := fun i : C => (i.val : V)
  have pair (a b) : ⟪g a,g b⟫=⟪a,b⟫ :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) g).mp (word_norm F.unit hg) _ _
  have ip (i j : C) : ⟪α (e i),α (e j)⟫=⟪β i,β j⟫ := by rw [matchRoot,matchRoot,pair]
  have norm (i : C) : ‖β i‖=1 := posRoot_norm F.unit (incl i.2).1.1
  have adj (i j : C) : (diagram α).Adj (e i) (e j) ↔ (diagram β).Adj i j :=
    and_congr inj.ne_iff (by rw [ip])
  let val := fun i : C => (i.val : V)
  have valInj : Function.Injective val := Subtype.val_injective
  letI : Nonempty C := ⟨⟨con.1.choose,con.1.choose_spec⟩⟩
  let r := Function.invFun val
  have left : Function.LeftInverse r val := Function.leftInverse_invFun valInj
  have im : val '' ((Finset.univ : Finset C) : Set C)=(C : Set V) := by
    ext x
    exact ⟨fun ⟨i,_,e⟩ => e ▸ i.2,fun h => ⟨⟨x,h⟩,Finset.mem_univ _,rfl⟩⟩
  have graph (i j : C) : (diagram id).Adj (val i) (val j) ↔ (diagram β).Adj i j := and_congr valInj.ne_iff Iff.rfl
  let X := Finset.univ.filter fun i : C => e i ∈ F.J
  let Y := Finset.univ.filter fun i : C => e i ∈ F.K
  have jmem (i : C) : i ∈ X ↔ e i ∈ F.J := by simp [X]
  have kmem (i : C) : i ∈ Y ↔ e i ∈ F.K := by simp [Y]
  refine ⟨({ D := Finset.univ,J:=X,K:=Y,independent:=?_,unit:=norm,angle:=?_,connected:=?_,colours:=?_ } : DiagramData β),rfl⟩
  · have li := F.independent.comp e inj
    have ss : α ∘ e = g ∘ β := funext matchRoot
    rw [ss] at li
    exact li.of_comp g
  · intro i j ne
    obtain ⟨m,hm,eq⟩ := F.angle _ _ (inj.ne ne)
    exact ⟨m,hm,by simpa only [ip,F.unit,norm] using eq⟩
  · refine ⟨⟨Classical.choice inferInstance,Finset.mem_univ _⟩,fun i _ j _ => ?_⟩
    apply (image_reach_iff val r left graph).mp
    rw [im]
    exact con.2 _ i.2 _ j.2
  · refine ⟨?_,Finset.disjoint_left.mpr (fun i h m => Finset.disjoint_left.mp F.colours.2.1 (jmem i|>.mp h) (kmem i|>.mp m)),?_,?_⟩
    · apply Finset.eq_univ_iff_forall.mpr
      intro i
      have m := sub (he i)
      rw [←F.colours.1,Finset.mem_union] at m
      exact Finset.mem_union.mpr (m.imp (jmem i).mpr (kmem i).mpr)
    · intro i hi j hj h
      exact F.colours.2.2.1 _ ((jmem i).mp hi) _ ((jmem j).mp hj) ((adj i j).mpr h)
    · intro i hi j hj h
      exact F.colours.2.2.2 _ ((kmem i).mp hi) _ ((kmem j).mp hj) ((adj i j).mpr h)

private theorem negation_on_active_component (F : DiagramData α) (v : Module.End ℝ V)
    {C : Finset V} (cc : IsComp id (simpleRays (correctionRoots α F.D v)) (C : Set V))
    (odd : hasOddBranch id C) {w : Module.End ℝ V} (hw : InW id (C : Set V) w)
    (act : ∀ x ∈ Submodule.span ℝ (C : Set V), v x=w x) :
    ∃ z, InW id (C : Set V) z ∧ ∀ x ∈ Submodule.span ℝ (C : Set V), z x = -x := by
  classical
  obtain ⟨G,hG⟩ := correction_component_diagram F v cc
  let β := fun i : C => (i.val : V)
  have inj : Function.Injective β := Subtype.val_injective
  obtain ⟨b,hb,_⟩ := show hasOddBranch id C from odd
  letI : Nonempty C := ⟨⟨b,(Finset.mem_filter.mp hb).1⟩⟩
  have axes : G.D.image β=C := by
    rw [hG]
    ext x
    exact ⟨fun h => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact i.2,
      fun h => Finset.mem_image.mpr ⟨⟨x,h⟩,Finset.mem_univ _,rfl⟩⟩
  have im : β '' (G.D : Set C)=(C : Set V) := (Finset.coe_image (f := β) (s := G.D)).symm.trans
    (congrArg (fun A : Finset V => (A : Set V)) axes)
  have span : parSpan β G.D=Submodule.span ℝ (C : Set V) := congrArg (Submodule.span ℝ) im
  have newOdd : hasOddBranch β G.D := (image_oddBranch_iff (β := β) (γ := id) β _ (Function.leftInverse_invFun inj)
    (fun i j => and_congr inj.ne_iff Iff.rfl) G.D).mp (axes.symm ▸ odd)
  have cmem : (C : Set V) ⊆ correctionRoots α F.D v := by
    obtain ⟨o,_,desc⟩ := cc
    intro a h
    rw [desc] at h
    exact h.1.1
  let H := fixedWithin α F.D v ⊔ fixedWithin α F.D (-v)
  have inD : parSpan β G.D ≤ parSpan α F.D := by
    rw [span]; exact Submodule.span_le.mpr (fun _ h => root_mem_span (cmem h).1)
  have ortho : parSpan β G.D ≤ Hᗮ := by
    rw [span]; apply Submodule.span_le.mpr
    intro a h
    exact (Submodule.mem_orthogonal _ _).mpr (fun z hz => by rw [real_inner_comm]; exact (cmem h).2 z hz)
  have trivial (x : V) (hx : x ∈ parSpan β G.D) (m : x ∈ H) : x=0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp (ortho hx) _ m)
  have pos : fixedWithin β G.D w=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply trivial x hx.1 (Submodule.mem_sup_left ?_)
    exact ⟨inD hx.1,sub_eq_zero.mpr ((act _ (span ▸ hx.1)).trans (sub_eq_zero.mp hx.2))⟩
  have neg : fixedWithin β G.D (-w)=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨m,e⟩ := (negFixed_iff _ _ _).mp hx
    exact trivial x m (Submodule.mem_sup_right ((negFixed_iff _ _ _).mpr ⟨inD m,(act _ (span ▸ m)).trans e⟩))
  obtain ⟨z,zw,za⟩ := negation_of_odd_branch_no_real G (axes_word_iff.mp (im.symm ▸ hw)) pos neg newOdd
  exact ⟨z,im ▸ axes_word_iff.mpr zw,span ▸ za⟩

private theorem identity_of_positive_simple_images (F : DiagramData α) {w : Module.End ℝ V}
    (hw : InW α (F.D : Set ι) w) (g : Module.End ℝ V) (d : V)
    (height : ∀ i ∈ F.D, 0 ≤ ⟪g (α i),d⟫) (strict : ∀ i ∈ F.D, 0 < ⟪g (w (α i)),d⟫) : w=1 := by
  classical
  obtain ⟨l,sub,rep,pre⟩ := ParabolicCount.positive_word F.independent F.unit
    (fun _ hw _ hi => signed_root F hw hi) hw
  by_cases emp : l=[]
  · simpa [emp] using rep
  let i := l.getLast emp
  let t := l.dropLast
  have eq : l=t++[i] := (List.dropLast_append_getLast emp).symm
  have hi := sub i (eq ▸ (by simp : i ∈ t++[i]))
  have pos := pre t i [] eq
  obtain ⟨c,sum,nn⟩ := pos.2
  have ge : 0 ≤ ⟪g (((t.map fun j => sref (α j)).prod) (α i)),d⟫ := by
    rw [sum,map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (nn j hj) (height j hj)
  have flip : sref (α i) (α i) = -α i := by
    rw [ParabolicCount.sref_apply_unit (F.unit i),real_inner_self_eq_norm_sq,F.unit,one_pow,mul_one]; module
  have h := strict i hi
  rw [rep,eq,List.map_append,List.prod_append] at h
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Module.End.mul_apply,
    flip,map_neg,inner_neg_left] at h
  linarith

private theorem slice_component_word {R : Set V} {C : Finset V}
    (cc : IsComp id (simpleRays R) (C : Set V)) {S : Set V} (inR : S ⊆ simpleRays R)
    {w : Module.End ℝ V} (hw : InW id S w) :
    ∃ t, InW id (C : Set V) t ∧ ∀ x ∈ Submodule.span ℝ (C : Set V), w x=t x := by
  obtain ⟨l,hl,rfl⟩ := hw
  induction l with
  | nil => exact ⟨1,word_one,fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨t,ht,act⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    obtain ⟨j,hj,ja⟩ := simple_axis_component (inR (hl a List.mem_cons_self)) cc
    refine ⟨j*t,word_mul hj ht,fun x hx => ?_⟩
    have stable : t x ∈ Submodule.span ℝ (C : Set V) := by
      simpa only [parSpan,Set.image_id] using preserves_parSpan ht (by simpa only [parSpan,Set.image_id] using hx)
    change sref a (((l.map fun b => sref (id b)).prod : Module.End ℝ V) x) = j (t x)
    rw [act _ hx,ja _ stable]

theorem noncentral_elliptic_correction (F : DiagramData α) {v : Module.End ℝ V}
    (hv : InW α (F.D : Set ι) v) (ell : IsEllipticIn α F.D v) (nc : ¬ HasNegOneIn α F.D) :
    correction F v=0 := by
  classical
  rw [correction_as_test]
  apply if_neg
  rintro ⟨C,b,cc,br,arms,vc,hvc,va⟩
  let P := Submodule.span ℝ (C : Set V)
  let R := correctionRoots α F.D v
  let H := fixedWithin α F.D v ⊔ fixedWithin α F.D (-v)
  obtain ⟨M,g,k,sub,hg,hk,kg,gk,u,hu,dom,wall,eq⟩ := standard_positive_slice_with_point F H
  change g '' R={x | IsPosRootIn α M x} at eq
  have inv (x) : k (g x)=x := congrArg (fun f : Module.End ℝ V => f x) kg
  have onto (x) : g (k x)=x := congrArg (fun f : Module.End ℝ V => f x) gk
  have pair := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) k).mp (word_norm F.unit hk)
  have gp := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) g).mp (word_norm F.unit hg)
  have back : k '' {x | IsPosRootIn α M x}=R := by rw [←eq,Set.image_image]; simpa only [inv,Set.image_id']
  have incl : (C : Set V) ⊆ simpleRays R := by
    obtain ⟨o,_,desc⟩ := cc
    intro a ma
    rw [desc] at ma
    exact ma.1
  have root (a : V) (ha : a ∈ C) : ∃ i ∈ M, α i=g a :=
    extreme_parabolic_simple (map_simple_ray kg eq (incl ha))
  obtain ⟨w,hw,perm,degree⟩ := opposition_on_branched_subsets F nc
  have wp := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) w).mp (word_norm F.unit hw)
  let t := w*g*v*k
  have tw : InW α (F.D : Set ι) t := word_mul (word_mul (word_mul hw hg) hv) hk
  have zero : fixedWithin α F.D v=⊥ := eq_bot_iff.mpr (fun x hx => ell _ hx.1 (sub_eq_zero.mp hx.2))
  have vu : v u= -u := (negFixed_iff _ _ _).mp (by simpa [H,zero] using hu) |>.2
  have tx : t (g u)= -w (g u) := by simp only [t,Module.End.mul_apply,inv,vu,map_neg]
  have dom' (i) (hi : i ∈ F.D) : 0 ≤ ⟪α i,t (g u)⟫ := by
    obtain ⟨j,hj,_,e⟩ := perm i hi
    have h := wp (α j) (g u)
    rw [e,inner_neg_left] at h
    rw [tx,inner_neg_right,h]
    exact dom j hj
  have tm : InW α (M : Set ι) t := by
    rw [wall]
    exact support_between_dominant F tw (g u) dom dom'
  obtain ⟨tk,htk,inter⟩ := transport_reflection_word (inW_image tm) pair
  have inR : k '' (α '' (M : Set ι)) ⊆ simpleRays R := by
    rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    apply map_simple_ray gk back
    exact simple_axis_in_slice F (sub hj) (fun a ha => ((positive_root_restriction F sub a).mp ha).1)
      (simple_positive _ _ hj)
  obtain ⟨tc,htc,ct⟩ := slice_component_word cc inR htk
  obtain ⟨G,hG⟩ := correction_component_diagram F v cc
  let β := fun i : C => (i.val : V)
  have im : β '' (G.D : Set C)=(C : Set V) := by
    rw [hG]
    ext a
    exact ⟨fun ⟨i,_,e⟩ => e ▸ i.2,fun h => ⟨⟨a,h⟩,Finset.mem_univ _,rfl⟩⟩
  have vcw : InW β (G.D : Set C) vc := axes_word_iff.mp (im.symm ▸ hvc)
  obtain ⟨vi,hvi,_,vvi⟩ := word_inverse G.unit vcw
  have hvi' : InW id (C : Set V) vi := im ▸ axes_word_iff.mpr hvi
  obtain ⟨z,hz,actz⟩ := negation_on_active_component F v cc ⟨b,br,arms⟩ hvc va
  let a := tc*vi*z
  have ha : InW id (C : Set V) a := word_mul (word_mul htc hvi') hz
  have stay {q : Module.End ℝ V} (hh : InW id (C : Set V) q) {x : V} (hx : x ∈ P) : q x ∈ P := by
    simpa only [P,parSpan,Set.image_id] using preserves_parSpan hh (by simpa only [P,parSpan,Set.image_id] using hx)
  have action (x : V) (hx : x ∈ P) : g (a x) = -w (g x) := by
    have n := stay hz hx
    have m := stay hvi' n
    have eqv : vc (vi (z x))=z x := congrArg (fun f : Module.End ℝ V => f (z x)) vvi
    have e := inter (g (vi (z x)))
    rw [inv,ct _ m] at e
    change tc (vi (z x)) = k (w (g (v (k (g (vi (z x))))))) at e
    rw [inv,va _ m,eqv] at e
    change g (tc (vi (z x)))=_
    rw [e,onto,actz _ hx,map_neg,map_neg]
  obtain ⟨d,positive⟩ := positive_root_halfspace F
  have identity : a=1 := by
    apply identity_of_positive_simple_images G (axes_word_iff.mp (im.symm ▸ ha)) g d
    · intro i _
      obtain ⟨j,hj,h⟩ := root _ i.2
      exact (positive _ (h ▸ simple_positive (α := α) F.D j (sub hj))).le
    · intro i _
      change 0 < ⟪g (a i.val),d⟫
      rw [action _ (Submodule.subset_span i.2)]
      obtain ⟨j,hj,h⟩ := root _ i.2
      obtain ⟨k,hk,act,_⟩ := perm j (sub hj)
      rw [←h,act,neg_neg]
      exact positive _ (simple_positive _ k hk)
  let A := C.image g
  have axes : (A : Set V) ⊆ α '' (F.D : Set ι) := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,eq⟩ := root _ hc
    exact ⟨j,sub hj,eq⟩
  have fixed (x) (hx : x ∈ A) : w x= -x := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    have h := action c (Submodule.subset_span hc)
    rw [identity,Module.End.one_apply] at h
    simpa only [neg_neg] using (congrArg Neg.neg h).symm
  have adj (x y) : (diagram (id : V → V)).Adj (g x) (g y) ↔ (diagram id).Adj x y :=
    and_congr (Function.LeftInverse.injective inv).ne_iff (by change (⟪g x,g y⟫≠0) ↔ (⟪x,y⟫≠0); rw [gp])
  have br' := (image_branch_mem g (Function.LeftInverse.injective inv) adj C b).mpr br
  obtain ⟨bm,three⟩ := Finset.mem_filter.mp br'
  have le := degree A axes fixed (g b) bm
  change (neighborsIn id A (g b)).card=3 at three
  omega

theorem correction_central_product (F : DiagramData α) {z v : Module.End ℝ V}
    (hz : InW α (F.D : Set ι) z) (act : ∀ x ∈ parSpan α F.D,z x = -x)
    (hv : InW α (F.D : Set ι) v) : correction F (z*v)=correction F v := by
  classical
  let test (y : Module.End ℝ V) := hasCorrectionBranch (correctionRoots α F.D y) y
  have forward (y : Module.End ℝ V) (hy : InW α (F.D : Set ι) y) (h : test y) : test (z*y) := by
    obtain ⟨C,b,cc,br,arms,w,hw,wy⟩ := h
    obtain ⟨n,hn,nx⟩ := negation_on_active_component F y cc ⟨b,br,arms⟩ hw wy
    have sub : Submodule.span ℝ (C : Set V) ≤ parSpan α F.D := by
      apply Submodule.span_le.mpr
      obtain ⟨o,_,desc⟩ := cc
      intro a ha
      rw [desc] at ha
      exact root_mem_span ha.1.1.1
    change hasCorrectionBranch (correctionRoots α F.D (z*y)) (z*y)
    rw [roots_of_central_product F act hy]
    refine ⟨C,b,cc,br,arms,n*w,word_mul hn hw,?_⟩
    intro x hx
    have m : w x ∈ Submodule.span ℝ (C : Set V) := by
      simpa only [parSpan,Set.image_id] using preserves_parSpan hw (by simpa only [parSpan,Set.image_id] using hx)
    rw [Module.End.mul_apply,wy _ hx,act _ (sub m),Module.End.mul_apply,nx _ m]
  have sq := (central_square_commute F hz act).1
  have back (h : test (z*v)) : test v := by simpa only [←mul_assoc,sq,one_mul] using forward _ (word_mul hz hv) h
  rw [correction_as_test,correction_as_test]
  by_cases h : test v
  · exact (if_pos (forward _ hv h)).trans (if_pos h).symm
  · exact (if_neg (fun m => h (back m))).trans (if_neg h).symm

private theorem simply_laced_of_branch (F : DiagramData α) (nonpath : ¬ IsPathDiagram α F.D)
    (i : ι) (hi : i ∈ F.D) (j : ι) (hj : j ∈ F.D) (edge : (diagram α).Adj i j) :
    2 * ⟪α i,α j⟫ = -1 := by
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
  obtain ⟨tree,bound,uniq⟩ := finite_diagram_tree F
  obtain ⟨b,_,single,_,_,_⟩ := (tree_path_or_triod F.D F.connected tree bound uniq).resolve_left nonpath
  have hb : b ∈ branchNodes α F.D := single ▸ Finset.mem_singleton_self _
  obtain ⟨bm,degree⟩ := Finset.mem_filter.mp hb
  obtain ⟨a⟩ := GramTree.budget_of_fin fin
  have d3 : 3 ≤ GramTree.deg B ⟨b,bm⟩ := by rw [deg]; exact degree.ge
  have descent := GramTree.all_descend a d3 (same.symm ▸ induced_connected F.connected) ⟨i,hi⟩
  have adj : (GramTree.diagram B).Adj (⟨i,hi⟩ : F.D) ⟨j,hj⟩ := same.symm ▸ edge
  have w := (GramTree.descent_neighbor a d3 descent adj).2
  simp [GramTree.weight,B,Matrix.gram_apply,β,real_inner_self_eq_norm_sq,F.unit] at w
  linarith

open Classical in
private theorem tree_colour_edge_count {n : ℕ} (β : Fin n → V) (χ : Fin n → ℤ)
    (bip : OppositionCount.PerpendicularCount.FLK.IsBip (Matrix.gram ℝ β) χ)
    (tree : (diagram β).IsTree) :
    (∑ i ∈ Finset.univ.filter (fun i => χ i=1), (Finset.univ.filter ((diagram β).Adj i)).card) + 1 = n := by
  classical
  let X := Finset.univ.filter (fun i => χ i=1)
  let Y := Finset.univ.filter (fun i => χ i=0)
  have colours : (diagram β).IsBipartiteWith (X : Set (Fin n)) (Y : Set (Fin n)) := by
    constructor
    · apply Set.disjoint_left.mpr
      intro i a b
      have m := (Finset.mem_filter.mp a).2
      have t := (Finset.mem_filter.mp b).2
      omega
    · intro i j adj
      have ne := bip.2 i j adj.1 adj.2
      rcases bip.1 i with h|h <;> rcases bip.1 j with k|k <;> simp_all [X,Y]
  have count := tree.card_edgeFinset
  rw [←SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges colours] at count
  simpa only [←SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter,
    Fintype.card_fin,X] using count

open OppositionCount.PerpendicularCount OppositionCount.PerpendicularCount.FLKAux Matrix in
private theorem rational_coxeter_trace {n : ℕ} (β : Fin n → V) (χ : Fin n → ℤ)
    (hχ : FLK.IsBip (Matrix.gram ℝ β) χ) (unit : ∀ i, ‖β i‖=1)
    (simple : ∀ i j, (diagram β).Adj i j → 2*⟪β i,β j⟫ = -1)
    (tree : (diagram β).IsTree) :
    ∃ A : Matrix (Fin n) (Fin n) ℚ, A.trace = -1 ∧ A.map (algebraMap ℚ ℝ) =
      FLK.colProd (Matrix.gram ℝ β) χ 1 * FLK.colProd (Matrix.gram ℝ β) χ 0 := by
  classical
  let B := Matrix.gram ℝ β
  let H (i j : Fin n) : ℚ := if i=j then 2 else if (diagram β).Adj i j then -1 else 0
  let T (i : Fin n) := Matrix.vecMulVec (Pi.single i (1 : ℚ)) (H i)
  let S (a : ℤ) := colourNodes χ a
  let P (a : ℤ) := 1 - ∑ i ∈ S a, T i
  have gij (i j : Fin n) : (H i j : ℝ) = 2*B j i := by
    change _=2*⟪β j,β i⟫
    rw [show ⟪β j,β i⟫=⟪β i,β j⟫ from real_inner_comm _ _]
    by_cases eq : i=j
    · subst j; simp [H,real_inner_self_eq_norm_sq,unit]
    · by_cases adj : (diagram β).Adj i j
      · simp [H,eq,adj,simple _ _ adj]
      · have zero : ⟪β i,β j⟫=0 := by_contra (fun ne => adj ⟨eq,ne⟩)
        simp [H,eq,adj,zero]
  have diag (i) : B i i=1 := by simp [B,Matrix.gram_apply,real_inner_self_eq_norm_sq,unit]
  let f := (algebraMap ℚ ℝ).mapMatrix (m := Fin n)
  have ct (i : Fin n) : f (T i)=OppositionCount.PerpendicularCount.FLKAux.correction B i := by
    ext j k
    by_cases eq : j=i
    · subst j
      simpa [f,T,OppositionCount.PerpendicularCount.FLKAux.correction,FLK.root,diag,
        Matrix.vecMulVec_apply,Matrix.smul_apply] using gij i k
    · simp [f,T,OppositionCount.PerpendicularCount.FLKAux.correction,FLK.root,
        Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.single_eq_of_ne eq]
  have colour (l : ℤ) : f (P l) = FLK.colProd B χ l := by
    rw [colour_sum,show P l = 1-∑ i ∈ S l, T i from rfl,map_sub,map_one,map_sum]
    simp only [ct,S]
  refine ⟨P 1 * P 0,?_,(map_mul f _ _).trans (by rw [colour,colour])⟩
  have traceT (i) : (T i).trace=2 := by simp [T,Matrix.trace_vecMulVec,single_dotProduct,H]
  have edge (i) (hi : i ∈ S 1) (j) (hj : j ∈ S 0) :
      (T i * T j).trace = if (diagram β).Adj i j then (1 : ℚ) else 0 := by
    have ne : i≠j := by
      rintro rfl
      have a := (Finset.mem_filter.mp hi).2
      have b := (Finset.mem_filter.mp hj).2
      omega
    by_cases adj : (diagram β).Adj i j <;>
      simp_all [T,H,Matrix.vecMulVec_mul_vecMulVec,single_dotProduct,dotProduct_single,
        ne.symm,(diagram β).adj_comm j i]
  have row (i) (hi : i ∈ S 1) : ∑ j ∈ S 0, (T i*T j).trace =
      ((Finset.univ.filter ((diagram β).Adj i)).card : ℚ) := by
    rw [Finset.sum_congr rfl (edge i hi),←Finset.sum_filter]
    have eq : (S 0).filter ((diagram β).Adj i)=Finset.univ.filter ((diagram β).Adj i) := by
      ext j
      simp only [S,colourNodes,Finset.mem_filter,Finset.mem_univ,true_and,and_iff_right_iff_imp]
      intro a
      have h := hχ.2 i j a.1 a.2
      have b := (Finset.mem_filter.mp hi).2
      rcases hχ.1 j with k|k <;> omega
    simp [eq]
  have edgeSum := tree_colour_edge_count β χ hχ tree
  have part : S 0 ∪ S 1 = Finset.univ := by ext i; simp [S,colourNodes,hχ.1 i]
  have disj : Disjoint (S 0) (S 1) := Finset.disjoint_left.mpr (fun i hi hj => by
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    omega)
  have nsum := Finset.card_union_of_disjoint disj
  rw [part,Finset.card_univ,Fintype.card_fin] at nsum
  have ecount : ((∑ i ∈ S 1, (Finset.univ.filter ((diagram β).Adj i)).card : ℕ) : ℚ) + 1 = n := by
    exact_mod_cast edgeSum
  have nc : (n : ℚ) = ((S 0).card : ℚ)+(S 1).card := by exact_mod_cast nsum
  simp only [P,sub_mul,mul_sub,one_mul,mul_one,Matrix.trace_sub,Finset.sum_mul,Finset.mul_sum,
    Matrix.trace_sum,traceT,Matrix.trace_one,Fintype.card_fin]
  rw [Finset.sum_sub_distrib,show (∑ j ∈ S 0, ∑ i ∈ S 1, (T i*T j).trace) =
    ∑ i ∈ S 1, ∑ j ∈ S 0, (T i*T j).trace from Finset.sum_comm,Finset.sum_congr rfl row]
  push_cast at ecount
  simp only [Finset.sum_const,nsmul_eq_mul]
  linarith

open OppositionCount.PerpendicularCount OppositionCount.PerpendicularCount.FLKAux in
private theorem colour_list_matrix {n : ℕ} {B : FLK.Mat n} {χ : Fin n → ℤ}
    (bip : FLK.IsBip B χ) (a : ℤ) :
    ((colourNodes χ a).toList.map (FLK.sref B)).prod = FLK.colProd B χ a := by
  classical
  have step (l : List (Fin n)) (nd : l.Nodup) (sub : ∀ i ∈ l, χ i=a) :
      (l.map (FLK.sref B)).prod = 1 - ∑ i ∈ l.toFinset, OppositionCount.PerpendicularCount.FLKAux.correction B i := by
    induction l with
    | nil => simp
    | cons i t ih =>
      obtain ⟨none,nt⟩ := List.nodup_cons.mp nd
      have hi := sub i List.mem_cons_self
      have tail : ∀ j ∈ t, χ j=a := fun j hj => sub j (List.mem_cons_of_mem i hj)
      have zero : ∑ j ∈ t.toFinset, OppositionCount.PerpendicularCount.FLKAux.correction B i *
          OppositionCount.PerpendicularCount.FLKAux.correction B j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have m := List.mem_toFinset.mp hj
        exact correction_mul (same_colour_orthogonal bip (fun h => none (h ▸ m)) ((tail j m).trans hi.symm))
      simp only [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.sum_insert (List.mem_toFinset.not.mpr none),
        ih nt tail,sref_eq,sub_mul,one_mul,mul_sub,mul_one,Finset.mul_sum,Finset.sum_sub_distrib,zero,sub_zero]
      abel
  rw [step _ (Finset.nodup_toList _) (by intro i hi; exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2),
    Finset.toList_toFinset,colour_sum]

set_option maxHeartbeats 1600000 in
private theorem trace_zero_of_even_negative_power {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    {m : ℕ} (hm : 0 < m) (hA : A^(2*m) = -1) : A.trace = 0 := by
  classical
  cases isEmpty_or_nonempty (Fin n) with
  | inl h => simp [Matrix.trace]
  | inr h =>
    let N := 4*m
    have positive : 0 < N := by dsimp [N]; omega
    letI : NeZero N := ⟨positive.ne'⟩
    let L := CyclotomicField N ℚ
    haveI : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr positive.ne'⟩
    haveI : IsCyclotomicExtension {N} ℚ L := CyclotomicField.isCyclotomicExtension N ℚ
    let E := AlgebraicClosure L
    let A' := A.map (algebraMap ℚ L)
    have pow' : A'^(2*m) = -1 := by
      have e := congrArg ((algebraMap ℚ L).mapMatrix (m := Fin n)) hA
      simp only [map_pow,map_neg,map_one] at e
      exact e
    have root {K : Type} [Field K] {M : Matrix (Fin n) (Fin n) K}
        (neg : M^(2*m) = -1) {x : K} (hx : x ∈ M.charpoly.roots) : x^(2*m)= -1 := by
      have e := spectrum.pow_mem_pow M (2*m) ((M.mem_spectrum_iff_isRoot_charpoly).mpr
        ((Polynomial.mem_roots (M.charpoly_monic.ne_zero)).mp hx))
      rw [neg,show (-1 : Matrix (Fin n) (Fin n) K) = algebraMap K _ (-1) by simp,
        spectrum.scalar_eq] at e
      exact e
    have full {K : Type} [Field K] {x : K} (small : x^(2*m) = -1) : x^N=1 := by
      rw [show N=2*m+2*m by dsimp [N]; omega,pow_add,small,neg_one_mul,neg_neg]
    let f := algebraMap L E
    have split : A'.charpoly.Splits := by
      apply Polynomial.Splits.of_splits_map f (IsAlgClosed.splits _)
      intro x hx
      rw [←Matrix.charpoly_map] at hx
      have ep : (A'.map f)^(2*m) = -1 := by
        have e := congrArg (f.mapMatrix (m := Fin n)) pow'
        simp only [map_pow,map_neg,map_one] at e
        exact e
      have prim := (IsCyclotomicExtension.zeta_spec N ℚ L).map_of_injective (f := f) f.injective
      have xp : x^(2*m)= -1 := root (K := E) ep hx
      obtain ⟨k,_,e⟩ := prim.eq_pow_of_pow_eq_one (full (K := E) xp)
      exact ⟨_,(map_pow f _ k).trans e⟩
    have cp : Nat.Coprime (2*m+1) N := by
      rw [show N=2*(2*m) by dsimp [N]; omega,Nat.coprime_mul_iff_right]
      exact ⟨Nat.coprime_two_right.mpr ⟨m,rfl⟩,by simp [Nat.Coprime]⟩
    let u := ZMod.unitOfCoprime (2*m+1) cp
    have ir := Polynomial.cyclotomic.irreducible_rat positive
    let σ := (IsCyclotomicExtension.autEquivPow L ir).symm u
    have sign (x : L) (hx : x ∈ A'.charpoly.roots) : σ x = -x := by
      have neg : x^(2*m)= -1 := root (K := L) pow' hx
      rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one L ir σ (full (K := L) neg)]
      simp only [σ,MulEquiv.apply_symm_apply,u,ZMod.coe_unitOfCoprime,
        ZMod.val_natCast_of_lt (show 2*m+1<N by dsimp [N]; omega),pow_succ,neg,neg_one_mul]
    have tr : σ A'.trace=A'.trace := by
      rw [show A'.trace=algebraMap ℚ L A.trace from (AddMonoidHom.map_trace _ _).symm]
      exact σ.commutes _
    rw [A'.trace_eq_sum_roots_charpoly_of_splits split] at tr
    rw [map_multiset_sum] at tr
    have eq : A'.charpoly.roots.map σ = A'.charpoly.roots.map Neg.neg := Multiset.map_congr rfl sign
    rw [eq,Multiset.sum_map_neg'] at tr
    have hz : A'.trace=0 := (A'.trace_eq_sum_roots_charpoly_of_splits split).trans
      (CharZero.neg_eq_self_iff.mp tr)
    apply (algebraMap ℚ L).injective
    rwa [map_zero,AddMonoidHom.map_trace]

open OppositionCount.PerpendicularCount OppositionCount.PerpendicularCount.FLKAux Matrix in
theorem central_branched_order [Fintype ι] (F : DiagramData α) (path : ¬ IsPathDiagram α F.D)
    (central : HasNegOneIn α F.D) : orderOf (colourWord α F.K * colourWord α F.J) % 4 ≠ 0 := by
  classical
  let n := F.D.card
  let e : Fin n ≃ F.D := (Fintype.equivFinOfCardEq (Fintype.card_coe F.D)).symm
  let f := fun i : Fin n => (e i).val
  let β := fun i : Fin n => α (f i)
  let B := Matrix.gram ℝ β
  let χ (i : Fin n) : ℤ := if f i ∈ F.J then 0 else 1
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have bip : FLK.IsBip B χ := reindexed_colouring e F.colours
  have hB : FLK.IsFinIrr B := connected_gram e F.independent F.unit F.angle F.connected
  let G := (diagram α).induce (F.D : Set ι)
  let iso : (diagram β) ≃g G := { toEquiv := e, map_rel_iff' := and_congr inj.ne_iff Iff.rfl }
  have tree := iso.isTree_iff.mpr (finite_diagram_tree F).1
  have simple (i j) (adj : (diagram β).Adj i j) : 2*⟪β i,β j⟫ = -1 :=
    simply_laced_of_branch F path _ (e i).2 _ (e j).2 ⟨inj.ne adj.1,adj.2⟩
  obtain ⟨A,trace,rep⟩ := rational_coxeter_trace β χ bip (fun i => F.unit _) simple tree
  obtain ⟨s,half⟩ := central_half_power hB bip (negation_coordinates e F.independent hB central)
  let C := FLK.colProd B χ 1 * FLK.colProd B χ 0
  have powC : C^s= -1 := by simpa only [sub_zero] using half 0 (Or.inl rfl)
  have pos : 0<s := by
    by_contra! zero
    have e0 : s=0 := by omega
    have i : Fin n := ⟨0,(show F.D.Nonempty from F.connected.1).card_pos⟩
    have eq := congrArg (fun M : FLK.Mat n => M i i) powC
    norm_num [e0] at eq
  have odd : ¬ Even s := by
    rintro ⟨m,hm⟩
    have ms : s=2*m := by omega
    have rpow : A^(2*m)= -1 := by
      have hh : Function.Injective (algebraMap ℚ ℝ) := Rat.cast_injective
      ext i j
      apply hh
      have eq := congrArg (fun M : FLK.Mat n => M i j) powC
      rw [show C=A.map (algebraMap ℚ ℝ) from rep.symm,ms] at eq
      have mp := map_pow ((algebraMap ℚ ℝ).mapMatrix (m := Fin n)) A (2*m)
      change (A^(2*m)).map (algebraMap ℚ ℝ) = (A.map (algebraMap ℚ ℝ))^(2*m) at mp
      rw [←mp] at eq
      by_cases ij : i=j <;> simpa [Matrix.one_apply,ij] using eq
    have mp : 0 < m := by omega
    have tr := trace_zero_of_even_negative_power A mp rpow
    linarith
  let l := (colourNodes χ 1).toList ++ (colourNodes χ 0).toList
  have nd : l.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro i h k
    have a := (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
    have b := (Finset.mem_filter.mp (Finset.mem_toList.mp k)).2
    omega
  have all (i : Fin n) : i ∈ l := by rcases bip.1 i with h|h <;> simp [l,colourNodes,h]
  let w := (l.map (fun i => sref (β i))).prod
  have cox : IsCoxeterElement α F.D w := by
    refine ⟨l.map f,nd.map inj,fun i => ?_,by simp [w,β,List.map_map,Function.comp_def]⟩
    exact ⟨fun h => by obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact (e j).2,
      fun h => List.mem_map.mpr ⟨e.symm ⟨i,h⟩,all _,by simp [f]⟩⟩
  have hw : InW α (F.D : Set ι) w := by
    obtain ⟨t,_,h,ht⟩ := cox
    exact ⟨t,fun i hi => (h i).mp hi,ht⟩
  have eq : (l.map (FLK.sref B)).prod = C := by simp [l,C,colour_list_matrix bip]
  let T := Fintype.linearCombination ℝ β
  have action (x) : T (C *ᵥ x)=w (T x) := eq ▸ word_coordinates β hB l x
  have powers (k : ℕ) (x : FLK.Vec n) : T ((C^k) *ᵥ x) = (w^k) (T x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ,←Matrix.mulVec_mulVec,ih,action,Module.End.mul_apply]
  have ret : C^(s+s)=1 := by rw [pow_add,powC,neg_mul_neg,one_mul]
  have group : w^(s+s)=1 := by
    apply inW_ext_on_span (ParabolicCount.inW_pow hw _) word_one
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      let j := e.symm ⟨i,hi⟩
      have h := powers (s+s) (FLK.root j)
      rw [ret,Matrix.one_mulVec] at h
      simpa [T,β,f,FLK.root,j] using h.symm
    | zero => simp
    | add a b _ _ h k => rw [map_add,map_add,h,k]
    | smul a b _ h => rw [map_smul,map_smul,h]
  have ord := ParabolicCount.coxeter_elements_same_order F.independent F.unit F.angle (ParabolicCount.bipartite_is_coxeter F.colours) cox
  change orderOf (colourWord α F.K * colourWord α F.J) = orderOf w at ord
  rw [ord]
  intro zero
  have div : 4 ∣ s+s := (Nat.dvd_of_mod_eq_zero zero).trans (orderOf_dvd_of_pow_eq_one group)
  obtain ⟨k,hk⟩ := div
  exact odd ⟨k,by omega⟩

private theorem branchLaw :
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : Type) [Fintype ι] [DecidableEq ι] (α : ι → V)
    (F : DiagramData α) (y : Module.End ℝ V), InW α (F.D : Set ι) y → ∀ r ∈ values α F.D F.J y,
      2 * (r : ℤ) = fixDim α F.D y + fixDim α F.D (-y) + (F.J.card : ℤ) - (F.K.card : ℤ) - correction F y := by
  classical
  intro V _ _ ι _ _ α F y hy r hr
  by_cases involution : y*y=1
  · exact branchlaw_involution F hy involution hr
  by_cases missing : LSSUMID.fixedWithin α F.D (-y) = ⊥
  · exact branchlaw_of_no_negative_eigenspace F missing hr
  by_cases path : LSC31U.IsPathDiagram α F.D
  · exact branchlaw_path F path hr
  obtain ⟨L,t,hn,hr⟩ := hr
  apply branchlaw_from_proper_support F hn hr hy
  case elliptic =>
    intro G v hv he
    have hp : LSSUMID.fixedWithin α G.D v = ⊥ :=
      eq_bot_iff.mpr fun x hx => he x hx.1 (sub_eq_zero.mp hx.2)
    by_cases h : LSSUMID.fixedWithin α G.D (-v) = ⊥
    case pos => exact elliptic_law_no_real_eigenspaces G hv hp h
    case neg =>
      by_cases small : G.D.card ≤ 2
      case pos => exact elliptic_law_rank_le_two G hv he hp small
      case neg =>
        by_cases inv : v*v=1
        case pos => exact elliptic_law_involution G hv he inv
        case neg =>
          by_cases componentPath : LSC31U.IsPathDiagram α G.D
          case pos => exact elliptic_law_path G hv he componentPath
          case neg =>
            by_cases central : LSC31U.HasNegOneIn α G.D
            case pos =>
              by_cases odd : oddCorrectionComponent G v
              case neg => exact elliptic_law_central_without_odd_component G hv he central odd
              case pos =>
                obtain ⟨z,hz,act⟩ := central
                rw [central_elliptic_count G hz act hv he,sub_right_inj]
                rw [correction_central_product G hz act hv,
                  correction_central_product (swapDiagram G) hz act hv]
                rw [if_neg (central_branched_order G componentPath ⟨z,hz,act⟩)]
            case neg =>
              have counts := noncentral_negative_count G rfl G.independent G.unit G.angle
                G.connected G.colours componentPath central v hv he
              have diff := noncentral_colour_difference V ι α G.independent G.unit G.angle
                G.D G.J G.K G.connected G.colours (Or.inr central) v hv he
              suffices zero : LSSUMID.correction G v = 0 by
                rw [zero,sub_zero]
                change 2 * _ = (Module.finrank ℝ (LSSUMID.fixedWithin α G.D (-v)) : ℤ) + _ - _
                omega
              exact noncentral_elliptic_correction G hv he central
  case split =>
    intro _ comps v hc hv
    exact (correction_conj F hn.2.1).trans
      (correction_split_at_representative F hn comps v hc hv)

/-- Swapping colours reverses the sign at the unique trivalent vertex whenever the
correction is active. -/
private theorem correction_add_swap (F : DiagramData α) (y : Module.End ℝ V) :
    correction F y + correction (swapDiagram F) y = 0 := by
  classical
  rw [correction_as_test F y, correction_as_test (swapDiagram F) y]
  simp only [swapDiagram]
  by_cases h : hasCorrectionBranch (correctionRoots α F.D y) y
  · obtain ⟨b, hb⟩ := correction_branch_location F y h
    obtain ⟨hbD, db⟩ := Finset.mem_filter.mp hb
    have colour (S : Finset ι) : (S ∩ branchNodes α F.D).Nonempty ↔ b ∈ S := by
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨haS, haB⟩ := Finset.mem_inter.mp ha
        obtain ⟨haD, da⟩ := Finset.mem_filter.mp haB
        have eq : a = b := (finite_diagram_tree F).2.2 a haD b hbD da db
        exact eq ▸ haS
      · intro hs
        exact ⟨b, Finset.mem_inter.mpr ⟨hs, hb⟩⟩
    simp only [colour]
    rw [← F.colours.1] at hbD
    rcases Finset.mem_union.mp hbD with hj | hk
    · have hk : b ∉ F.K := Finset.disjoint_left.mp F.colours.2.1 hj
      norm_num [hj, hk, h]
    · have hj : b ∉ F.J := fun hj => Finset.disjoint_left.mp F.colours.2.1 hj hk
      norm_num [hj, hk, h]
  · simp [h]

/-- On the kernel of the square minus one, the two real eigenspaces give
a direct sum inside the parabolic span. -/
private theorem squareFixed_finrank (F : DiagramData α) {y : Module.End ℝ V}
    (hy : InW α (F.D : Set ι) y) :
    Module.finrank ℝ (parSpan α F.D ⊓ LinearMap.ker (y * y - 1) : Submodule ℝ V) =
      Module.finrank ℝ (fixedWithin α F.D y) + Module.finrank ℝ (fixedWithin α F.D (-y)) := by
  let P := parSpan α F.D
  let A := fixedWithin α F.D y
  let B := fixedWithin α F.D (-y)
  let T := P ⊓ LinearMap.ker (y * y - 1)
  let : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (F.D.finite_toSet.image α)
  let : FiniteDimensional ℝ A := Submodule.finiteDimensional_of_le (show A ≤ P from inf_le_left)
  let : FiniteDimensional ℝ B := Submodule.finiteDimensional_of_le (show B ≤ P from inf_le_left)
  have span_eq : A ⊔ B = T := by
    apply le_antisymm
    · apply sup_le
      · intro x hx
        have hp : y x = x := sub_eq_zero.mp hx.2
        refine ⟨hx.1, ?_⟩
        change y (y x) - x = 0
        simp only [hp, sub_self]
      · intro x hx
        obtain ⟨hxP, hm⟩ := (negFixed_iff F.D y x).mp hx
        refine ⟨hxP, ?_⟩
        change y (y x) - x = 0
        simp only [hm, map_neg, neg_neg, sub_self]
    · intro x hx
      have hxP : x ∈ P := hx.1
      have hyP : y x ∈ P := preserves_parSpan hy hxP
      have sq : y (y x) = x := sub_eq_zero.mp hx.2
      have plus : x + y x ∈ A := by
        refine ⟨P.add_mem hxP hyP, ?_⟩
        change y (x + y x) - (x + y x) = 0
        rw [map_add, sq, add_comm, sub_self]
      have minus : x - y x ∈ B :=
        (negFixed_iff F.D y _).mpr ⟨P.sub_mem hxP hyP, by rw [map_sub, sq, neg_sub]⟩
      have twice : (2 : ℝ) • x ∈ A ⊔ B := by
        rw [two_smul, ← show (x + y x) + (x - y x) = x + x by abel]
        exact (A ⊔ B).add_mem (Submodule.mem_sup_left plus) (Submodule.mem_sup_right minus)
      have half := (A ⊔ B).smul_mem (2 : ℝ)⁻¹ twice
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using half
  have trivial : A ⊓ B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have pos : y x = x := sub_eq_zero.mp hx.1.2
    have neg := ((negFixed_iff F.D y x).mp hx.2).2
    have zero : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact (congrArg (x + ·) (pos.symm.trans neg)).trans (add_neg_cancel _)
    exact (smul_eq_zero.mp zero).resolve_left (by norm_num)
  have ranks := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [span_eq, trivial, finrank_bot, add_zero] at ranks
  exact ranks

end HXSUMIDAux

theorem LSSUMID.unitProof_SUMID : LSSUMID.UNIT_SUMID := by
  classical
  intro V _ _ ι _ _ α F y hy L t hn r s hr hs
  let G := HXSUMIDAux.swapDiagram F
  have first := HXSUMIDAux.branchLaw V ι α F y hy r ⟨L, t, hn, hr⟩
  have second := HXSUMIDAux.branchLaw V ι α G y hy s ⟨L, t, hn, hs⟩
  change 2 * (s : ℤ) = LSSUMID.fixDim α F.D y + LSSUMID.fixDim α F.D (-y) +
    (F.K.card : ℤ) - F.J.card - LSSUMID.correction G y at second
  have cancel : LSSUMID.correction F y + LSSUMID.correction G y = 0 := HXSUMIDAux.correction_add_swap F y
  have sum : (r : ℤ) + s = LSSUMID.fixDim α F.D y + LSSUMID.fixDim α F.D (-y) := by omega
  rw [HXSUMIDAux.squareFixed_finrank F hy]
  exact_mod_cast sum

namespace LSSUMFR

open F1 F16 F18 HXRF

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- The sum identity (claim C3) on the frame's `rhoL`: for every finite irreducible factor `Q` with a bicolouring and every normal form
`(L, u)`, the two face-size bounds at `(L, u)` add up to `dim ker (u² - 1)`. -/
def SUMRHO : Prop :=
  ∀ (Q : CoxFactor) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    rhoL Q Refl.S L u + rhoL Q Refl.SR L u =
      Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (u * u) - 1))

def UNIT_SUMFR : Prop := LSSUMID.SUMID → SUMRHO

end LSSUMFR

namespace HXSUMFRAux

open F1 F16 F18 HXRF L65C31

open scoped RealInnerProductSpace

attribute [local instance] CoxFactor.instFintype CoxFactor.instDecEq CoxFactor.instGroup CoxFactor.instFinite

noncomputable section

abbrev Space (Q : CoxFactor) := Q.B →₀ ℝ

def geomCore (Q : CoxFactor) : InnerProductSpace.Core ℝ (Space Q) where
  inner := fun x y => CoxeterMatrix.geometricForm Q.M x y
  conj_inner_symm x y := by
    change (starRingEnd ℝ) _ = _
    rw [conj_trivial]
    exact F16.Glue.geometricForm_comm y x
  re_inner_nonneg x := by
    change 0 ≤ RCLike.re (CoxeterMatrix.geometricForm Q.M x x)
    rw [RCLike.re_to_real]
    by_cases h : x = 0
    · simp [h]
    · exact (F16.Glue.geometricForm_pos Q.cs x h).le
  add_left x y z := LinearMap.map_add₂ _ x y z
  smul_left x y r := by
    change CoxeterMatrix.geometricForm Q.M (r • x) y = (starRingEnd ℝ) r * _
    rw [conj_trivial]
    exact LinearMap.map_smul₂ _ r x y
  definite x hx := by
    by_contra h
    exact (F16.Glue.geometricForm_pos Q.cs x h).ne' hx

local instance geomNorm (Q : CoxFactor) : NormedAddCommGroup (Space Q) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Space Q) _ _ _ (geomCore Q)

local instance geomInner (Q : CoxFactor) : InnerProductSpace ℝ (Space Q) :=
  InnerProductSpace.ofCore (geomCore Q).toCore

abbrev α (Q : CoxFactor) : Q.B → Space Q := simpleRoot

theorem gram (Q : CoxFactor) (i j : Q.B) :
    ⟪α Q i, α Q j⟫ = -Real.cos (Real.pi / Q.M i j) :=
  F16.Glue.geometricForm_simpleRoot_simpleRoot i j

theorem unitRoot (Q : CoxFactor) (i : Q.B) : ‖α Q i‖ = 1 := by
  have h : ⟪α Q i, α Q i⟫ = 1 := F16.Glue.geometricForm_simpleRoot_self i
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (α Q i)]

theorem adj_iff (Q : CoxFactor) (i j : Q.B) :
    (diagram (α Q)).Adj i j ↔ i ≠ j ∧ Q.M i j ≠ 2 := by
  change (i ≠ j ∧ ⟪α Q i, α Q j⟫ ≠ 0) ↔ _
  rw [gram]
  constructor
  · rintro ⟨hne,h⟩
    exact ⟨hne, fun he => h (by simp [he,Real.cos_pi_div_two])⟩
  · rintro ⟨hne,hm⟩
    refine ⟨hne,neg_ne_zero.mpr (ne_of_gt (Real.cos_pos_of_mem_Ioo ?_))⟩
    have h₀ := F16.Glue.coxeterMatrix_ne_zero Q.cs i j
    have h₁ := Q.M.off_diagonal i j hne
    have h₃ : 3 ≤ Q.M i j := by omega
    have hr : (3 : ℝ) ≤ Q.M i j := by exact_mod_cast h₃
    have hp := Real.pi_pos
    have hu := div_le_div_of_nonneg_left hp.le (by norm_num : (0 : ℝ) < 3) hr
    have hl : 0 < Real.pi / (Q.M i j : ℝ) := by positivity
    constructor <;> linarith

theorem path_of_irr (Q : CoxFactor) {B : Type} {R : B → B → Prop}
    (f : Q.B → B) (step : ∀ i j, i ≠ j → Q.M i j ≠ 2 → R (f i) (f j))
    (i j : Q.B) : Relation.ReflTransGen R (f i) (f j) := by
  obtain ⟨w⟩ := Q.irr.2.preconnected i j
  induction w with
  | nil => exact .refl
  | @cons i k j e w ih =>
    obtain ⟨hne,h | h⟩ := (SimpleGraph.fromRel_adj _ i k).1 e
    · exact ih.head (step _ _ hne h)
    · exact ih.head (step _ _ hne (by rwa [Q.M.symmetric i k]))

open Classical in
def col (Q : CoxFactor) (F : Refl) : Finset Q.B := Finset.univ.filter (InJ Q F)

@[simp] theorem mem_col (Q : CoxFactor) (F : Refl) (i : Q.B) :
    i ∈ col Q F ↔ InJ Q F i := by classical simp [col]

def frameDiagram (Q : CoxFactor) : LSSUMID.DiagramData (α Q) where
  D := Finset.univ
  J := col Q .S
  K := col Q .SR
  independent := (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).linearIndependent
  unit := unitRoot Q
  angle i j h := by
    refine ⟨Q.M i j, ?_, ?_⟩
    · have h₀ := F16.Glue.coxeterMatrix_ne_zero Q.cs i j
      have h₁ := Q.M.off_diagonal i j h
      omega
    · simp [gram,unitRoot]
  connected := by
    obtain ⟨i⟩ := Q.irr.1
    refine ⟨⟨i,Finset.mem_univ _⟩,fun a _ b _ => ?_⟩
    apply path_of_irr Q id _ a b
    exact fun x y h h' => ⟨Finset.mem_univ _,Finset.mem_univ _,(adj_iff Q x y).2 ⟨h,h'⟩⟩
  colours := by
    classical
    have same (F : Refl) : ∀ i ∈ col Q F, ∀ j ∈ col Q F, ¬ (diagram (α Q)).Adj i j := by
      intro i hi j hj h
      exact h.2 (F16.Glue.geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi h.1
        (((mem_col Q F i).1 hi).trans ((mem_col Q F j).1 hj).symm))
    refine ⟨?_,Finset.disjoint_left.mpr ?_,same .S,same .SR⟩
    · ext i
      cases h : Q.chi.colour i <;> simp [InJ,h]
    · intro i h k
      have h' : Q.chi.colour i = false := (mem_col Q .S _).1 h
      have k' : Q.chi.colour i = true := (mem_col Q .SR _).1 k
      simp_all

theorem sref_eq (Q : CoxFactor) (i : Q.B) :
    sref (α Q i) = grp Q (Q.cs.simple i) := by
  apply LinearMap.ext
  intro x
  change x - (2 * CoxeterMatrix.geometricForm Q.M (simpleRoot i) x /
    CoxeterMatrix.geometricForm Q.M (simpleRoot i) (simpleRoot i)) • simpleRoot i = _
  rw [F16.Glue.geometricForm_simpleRoot_self, div_one]
  exact (F16.Glue.geometricRepresentation_simple_apply Q.cs i x).symm

theorem word_eq (Q : CoxFactor) (l : List Q.B) :
    (l.map (fun i => sref (α Q i))).prod = grp Q (Q.cs.wordProd l) := by
  induction l with
  | nil => simp [grp]
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,sref_eq,ih,Q.cs.wordProd_cons]
    exact (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) _ _).symm

theorem inW_iff (Q : CoxFactor) (S : Set Q.B) (T : Module.End ℝ (Space Q)) :
    InW (α Q) S T ↔ ∃ g ∈ parabolic Q.cs S, T = grp Q g := by
  constructor
  · rintro ⟨l,hl,rfl⟩
    exact ⟨_,(F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).2 ⟨l,hl,rfl⟩,word_eq Q l⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨l,hl,rfl⟩ := (F16.Glue.mem_parabolic_iff_exists_wordProd_eq Q.cs).1 hg
    exact ⟨l,hl,(word_eq Q l).symm⟩

theorem conj_iff (Q : CoxFactor) (S : Set Q.B) (u : Q.G) (T : Module.End ℝ (Space Q)) :
    ConjIn (α Q) S (grp Q u) T ↔ ∃ g ∈ parabolic Q.cs S, T = grp Q (g*u*g⁻¹) := by
  constructor
  · rintro ⟨A,hA,h⟩
    obtain ⟨g,hg,rfl⟩ := (inW_iff Q S A).1 hA
    refine ⟨g,hg,?_⟩
    calc
      T = T * grp Q g * grp Q g⁻¹ := by
        simp only [grp,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = grp Q (g*u*g⁻¹) := by rw [h]; simp only [grp,map_mul]
  · rintro ⟨g,hg,rfl⟩
    refine ⟨_,(inW_iff Q S _).2 ⟨g,hg,rfl⟩,?_⟩
    simp only [grp,← map_mul,inv_mul_cancel_right]

theorem normal (Q : CoxFactor) (L : Finset Q.B) (u : Q.G) (h : IsNF Q L u 1) :
    IsNormalForm (α Q) Finset.univ L (grp Q u) (grp Q u) := by
  refine ⟨Finset.subset_univ _,(conj_iff Q _ _ _).2 ⟨1,(parabolic Q.cs _).one_mem,by simp⟩,
    (inW_iff Q _ _).2 ⟨u,h.2.1,rfl⟩,?_⟩
  intro x
  have hd : dlin Q 1 x = x := by
    change Finsupp.mapDomain id x = x
    rw [Finsupp.mapDomain_id]
  have hh := h.2.2 x
  simp only [pLin,LinearMap.comp_apply,hd,and_true] at hh
  rw [hh]
  apply forall_congr' (fun i => forall_congr' fun _ => ?_)
  change F16.CoxeterSystem.geometricRepresentation Q.cs _ x = x ↔
    CoxeterMatrix.geometricForm Q.M (simpleRoot i) x = 0
  rw [F16.Glue.geometricRepresentation_simple_apply,sub_eq_self,smul_eq_zero]
  have hn : (simpleRoot i : Q.B →₀ ℝ) ≠ 0 :=
    F16.Glue.root_ne_zero Q.cs (F8.Inv.simpleRoot_mem_positiveRoots Q.cs i).1
  constructor
  · rintro (h0 | h0)
    · linarith
    · exact absurd h0 hn
  · intro h0
    left
    rw [h0, mul_zero]

theorem span_all (Q : CoxFactor) : LSSUMID.parSpan (α Q) Finset.univ = ⊤ := by
  have h := (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)).span_eq
  have hr : α Q '' ((Finset.univ : Finset Q.B) : Set Q.B) =
      Set.range (Finsupp.basisSingleOne (R := ℝ) (ι := Q.B)) := by
    rw [Finset.coe_univ, Set.image_univ]
    congr 1
  change Submodule.span ℝ (α Q '' _) = ⊤
  rw [hr]
  exact h

section Copies

private theorem nestedDomains {B C D : Type} (f : B → C) (g : C → D) (x : B →₀ ℝ) :
    Finsupp.mapDomain g (Finsupp.mapDomain f x) = Finsupp.mapDomain (g ∘ f) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add,ha,hb]
  | single i c => simp

private theorem link_prod_one_except {G : Type} [Group G] {n : ℕ} (f : Fin n → G) (i : Fin n)
    (hf : ∀ j, j ≠ i → f j = 1) : (List.ofFn f).prod = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have ht : (fun j : Fin n => f j.succ) = fun _ => 1 := funext fun j => hf _ j.succ_ne_zero
      simp [ht]
    | succ k =>
      rw [hf 0 (Ne.symm k.succ_ne_zero),one_mul]
      apply ih
      intro j hj
      exact hf _ (fun h => hj (Fin.succ_injective _ h))

private def link_peltHom {B G : Type} [Fintype B] [Group G] [Finite G] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M G) (χ : Bicolouring cs) (P : ParaPres B G)
    (hP : F49.ProdApiAuxBlock.PD cs χ P) : ((j : Fin P.r) → (P.Q j).G) →* G where
  toFun := pelt P
  map_one' := by classical simp [pelt]
  map_mul' f g := by
    classical
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro x
    conv_lhs => rw [← Finsupp.sum_single x]
    conv_rhs => rw [← Finsupp.sum_single x]
    unfold Finsupp.sum
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨j,k,rfl⟩ := hP.cov i
    rw [← Finsupp.mapDomain_single (f := P.e j)]
    rw [F16.Glue.geometricRepresentation_mul_apply cs,
      F49.ProdApiAuxBlock.pelt_act hP (f*g) j,
      F49.ProdApiAuxBlock.pelt_act hP g j,
      F49.ProdApiAuxBlock.pelt_act hP f j]
    exact congrArg (Finsupp.mapDomain (P.e j))
      (F16.Glue.geometricRepresentation_mul_apply (P.Q j).cs (f j) (g j) _)

private theorem link_peltSingle {B G : Type} [Group G] (P : ParaPres B G)
    (j : Fin P.r) (a : (P.Q j).G) : pelt P (Pi.mulSingle j a) = P.iota j a := by
  classical
  unfold pelt
  rw [link_prod_one_except _ j]
  · simp
  · intro k hk
    simp [Pi.mulSingle, hk, Ne.symm hk]

private theorem positive_supported_parabolic_orbit (Q : CoxFactor) (S : Finset Q.B)
    (a : Q.B →₀ ℝ) (ha : a ∈ positiveRoots Q.cs) (hs : ∀ i, i ∉ S → a i = 0) :
    ∃ g ∈ parabolic Q.cs ↑S, ∃ i ∈ S, grp Q g (simpleRoot i) = a := by
  classical
  letI : Fintype Q.G := Fintype.ofFinite _
  let P := parabolic Q.cs ↑S
  let b (g : Q.G) := grp Q g a
  let E := Finset.univ.filter (fun g : Q.G =>
    g ∈ P ∧ b g ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → b g i = 0)
  have mem (g : Q.G) : g ∈ E ↔ g ∈ P ∧ b g ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ S → b g i = 0 := by
    simp [E]
  have h1 : (1 : Q.G) ∈ E := (mem _).2 ⟨P.one_mem, by simpa [b,grp] using ha, by simpa [b,grp] using hs⟩
  obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image E (fun g => ∑ i, b g i) ⟨1,h1⟩
  obtain ⟨hwP,hp,hsub⟩ := (mem _).1 hw
  have hpos := F8.geometricForm_pos Q.cs (b w) (F16.Glue.root_ne_zero Q.cs hp.1)
  rw [F8.CH.form_eq_sum] at hpos
  obtain ⟨i,hi,hform⟩ : ∃ i ∈ S, 0 < F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (b w) := by
    by_contra! h
    apply (not_lt_of_ge (Finset.sum_nonpos fun j _ => ?_)) hpos
    by_cases hjs : j ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hp.2 j) (h j hjs)
    · rw [hsub j hjs,zero_mul]
  by_cases he : b w = simpleRoot i
  · refine ⟨w⁻¹,P.inv_mem hwP,i,hi,?_⟩
    rw [← he]
    exact F16.Glue.geometricRepresentation_inv_apply_apply Q.cs w a
  have ht : F8.TitsFacts Q.cs :=
    ⟨fun g j h => F8.nonneg_of_length_lt Q.cs g j h,
      fun g j h => F8.nonpos_of_length_gt Q.cs g j h,F8.root_nonneg_or_nonpos Q.cs⟩
  let w' := Q.cs.simple i * w
  have hstep : b w' = grp Q (Q.cs.simple i) (b w) := F16.Glue.geometricRepresentation_mul_apply _ _ _ _
  let c := 2 * F16.CoxeterMatrix.geometricForm Q.M (simpleRoot i) (b w)
  have hb' : b w' = b w - c • simpleRoot i := hstep.trans (F16.Glue.geometricRepresentation_simple_apply _ _ _)
  have hsimple : Q.cs.simple i ∈ P := Subgroup.subset_closure ⟨i,hi,rfl⟩
  have hw' : w' ∈ E := (mem _).2 ⟨P.mul_mem hsimple hwP,
    hstep ▸ (F8.Inv.simple_apply_mem_positiveRoots Q.cs ht i hp he).1, by
      intro k hk
      have hki : i ≠ k := fun heq => hk (heq ▸ hi)
      simp [hb',Finsupp.sub_apply,Finsupp.smul_apply,simpleRoot,hki,hsub k hk]⟩
  have hh := hmin w' hw'
  change (∑ k, b w k) ≤ ∑ k, (b w' k) at hh
  simp only [hb',Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,
    simpleRoot,Finsupp.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] at hh
  dsimp only [c] at hh
  linarith

end Copies

/-- The components of a node set as a family of factors (the construction inside the frame's `link_components`). -/
theorem exists_components (Q : CoxFactor) (L : Finset Q.B) :
    ∃ D : HXRF.U22lAux.Components Q, ∀ i, i ∈ L ↔ ∃ j k, D.e j k = i := by
  classical
  let I := Finset.univ \ L
  let J := Finset.univ \ I
  obtain ⟨G,inst,M,cs,χ,ι,hM,hc,hi,hin,_⟩ := HXRF.U22lAux.restrict_types Q I
  letI : Group G := inst
  letI : Finite G := Finite.of_injective ι hin
  let e : J → Q.B := Subtype.val
  have hr (i) : i ∈ L ↔ ∃ j : J, e j = i := by
    constructor
    · intro hj; exact ⟨⟨i, by simp [J, I, hj]⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      have := j.property
      simpa [J, I] using this
  obtain ⟨P,hP,hbij,_,_⟩ := HXRF.U22lAux.component_presentation cs χ
  let D : HXRF.U22lAux.Components Q := {
    r := P.r, C := P.Q, e := fun j => e ∘ P.e j
    inj := Subtype.val_injective.comp hP.inj
    mat := fun j a b => (hP.mat j a b).trans (hM _ _)
    colour := fun j a => (hP.col j a).trans (hc _)
    cross := fun j k hjk a d => (hM _ _).symm.trans (hP.cross j k a d hjk)
    incl := ι.comp (link_peltHom cs χ P hP)
    gen := by
      intro j i
      change ι (pelt P (Pi.mulSingle j _)) = _
      rw [link_peltSingle,hP.gen,hi]
      rfl
    act := by
      intro t j a
      change grp Q (ι (pelt P t)) (Finsupp.mapDomain (e ∘ P.e j) a) =
        Finsupp.mapDomain (e ∘ P.e j) (grp (P.Q j) (t j) a)
      rw [← nestedDomains,← nestedDomains]
      exact (F49.BaseApi.transport_apply Q.cs cs e hM ι hi (pelt P t) _).trans
        (congrArg (Finsupp.mapDomain e) (F49.ProdApiAuxBlock.pelt_act hP t j a)) }
  refine ⟨D, fun i => ?_⟩
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := (hr i).1 h
    obtain ⟨j,k,hk⟩ := hP.cov p
    exact ⟨j,k,congrArg e hk⟩
  · rintro ⟨j,k,rfl⟩
    exact (hr _).2 ⟨P.e j k,rfl⟩

theorem sum_apply (Q : CoxFactor) (C : Finset Q.B) (c : Q.B → ℝ) (i : Q.B) :
    (∑ k ∈ C, c k • α Q k) i = if i ∈ C then c i else 0 := by
  classical
  change (∑ k ∈ C, c k • (Finsupp.single k (1 : ℝ) : Q.B →₀ ℝ)) i = _
  change Finsupp.lapply (R := ℝ) i (∑ k ∈ C, c k • (Finsupp.single k (1 : ℝ) : Q.B →₀ ℝ)) = _
  rw [map_sum]
  simp only [Finsupp.lapply_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' C i c]

theorem posRoot_iff (Q : CoxFactor) (C : Finset Q.B) (a : Space Q) :
    IsPosRootIn (α Q) C a ↔ a ∈ positiveRoots Q.cs ∧ ∀ i, i ∉ C → a i = 0 := by
  classical
  constructor
  · rintro ⟨⟨g, hg, i, hi, rfl⟩, c, hc, hpos⟩
    obtain ⟨x, hx, rfl⟩ := (inW_iff Q _ _).1 hg
    refine ⟨⟨⟨x, i, rfl⟩, fun k => ?_⟩, fun k hk => ?_⟩
    · rw [hc, sum_apply]
      split_ifs with hk
      · exact hpos k hk
      · exact le_rfl
    · rw [hc, sum_apply, if_neg hk]
  · rintro ⟨ha, hs⟩
    obtain ⟨g, hg, i, hi, he⟩ := positive_supported_parabolic_orbit Q C a ha hs
    refine ⟨⟨grp Q g, (inW_iff Q _ _).2 ⟨g, hg, rfl⟩, i, hi, he.symm⟩, fun k => a k, ?_, fun k _ => ha.2 k⟩
    ext k
    rw [sum_apply]
    split_ifs with hk
    · rfl
    · exact hs k hk

theorem partOn_iff (Q : CoxFactor) (F : Refl) (C : Finset Q.B) (a b : Space Q) (hs : ∀ i, i ∉ C → a i = 0) :
    IsPartOn (α Q) C ((col Q F ∩ C : Finset Q.B) : Set Q.B) a b ↔ b = partJ Q F a := by
  classical
  have key : ∀ c : Q.B → ℝ, a = ∑ i ∈ C, c i • α Q i →
      ∑ i ∈ C with i ∈ ((col Q F ∩ C : Finset Q.B) : Set Q.B), c i • α Q i = partJ Q F a := by
    intro c hc
    ext k
    rw [sum_apply]
    unfold partJ
    rw [Finsupp.filter_apply]
    have hk := congrArg (fun f : Space Q => f k) hc
    simp only [sum_apply] at hk
    by_cases h1 : k ∈ C <;> by_cases h2 : InJ Q F k <;> simp [h1, h2, hk]
  constructor
  · rintro ⟨c, hc, rfl⟩
    convert key c hc
  · rintro rfl
    have hc : a = ∑ i ∈ C, a i • α Q i := by
      ext k
      rw [sum_apply]
      split_ifs with hk
      · rfl
      · exact hs k hk
    refine ⟨fun i => a i, hc, ?_⟩
    convert (key _ hc).symm

theorem ncount_eq (Q : CoxFactor) (F : Refl) (C : Finset Q.B) (y : Q.G) :
    NCount (α Q) C ((col Q F ∩ C : Finset Q.B) : Set Q.B) (grp Q y) = NL Q F C y := by
  classical
  unfold NCount NL
  congr 1
  ext a
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hp, hs⟩ := (posRoot_iff Q C a).1 h1
    refine ⟨⟨hp, hs, fun k hk hJ => h2 k hk ?_⟩, h3 _ ((partOn_iff Q F C a _ hs).2 rfl)⟩
    intro hk'
    exact hJ ((mem_col Q F k).1 (Finset.mem_inter.1 hk').1)
  · rintro ⟨⟨hp, hs, h2⟩, h3⟩
    refine ⟨(posRoot_iff Q C a).2 ⟨hp, hs⟩, fun k hk hJ => h2 k hk fun h => hJ ?_, fun b hb => ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨(mem_col Q F k).2 h, hk⟩)
    · rw [(partOn_iff Q F C a b hs).1 hb]
      exact h3

theorem nmax_eq (Q : CoxFactor) (F : Refl) (C : Finset Q.B) (y : Q.G) :
    nMax (α Q) C ((col Q F ∩ C : Finset Q.B) : Set Q.B) (grp Q y) = NstarL Q F C y := by
  unfold nMax NstarL
  congr 1
  ext n
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (conj_iff Q _ _ _).1 hw
    exact ⟨g, hg, (ncount_eq Q F C _).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, (conj_iff Q _ _ _).2 ⟨g, hg, rfl⟩, (ncount_eq Q F C _).symm⟩

theorem nstar_empty (Q : CoxFactor) (F : Refl) (y : Q.G) : NstarL Q F ∅ y = 0 := by
  have h : ∀ z : Q.G, NL Q F ∅ z = 0 := by
    intro z
    unfold NL
    have he : {a | a ∈ PhiKL Q F ∅ ∧ grp Q z (partJ Q F a) = -partJ Q F a} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro a ⟨⟨hp, hs, -⟩, -⟩
      exact F16.Glue.root_ne_zero Q.cs hp.1 (Finsupp.ext fun i => hs i (Finset.notMem_empty i))
    rw [he, Set.ncard_empty]
  unfold NstarL
  have hs : {n | ∃ g ∈ parabolic Q.cs ↑(∅ : Finset Q.B), NL Q F ∅ (g * y * g⁻¹) = n} = {0} := by
    ext n
    constructor
    · rintro ⟨g, -, rfl⟩
      exact h _
    · rintro rfl
      exact ⟨1, (parabolic Q.cs _).one_mem, h _⟩
  rw [hs, csSup_singleton]

/-- The frame's bound is the value of the coordinates at the normal form `(L, u)`. -/
theorem rvalue (Q : CoxFactor) (F : Refl) (L : Finset Q.B) (u : Q.G) (hu : u ∈ parabolic Q.cs ↑L) :
    RValueAt (α Q) (col Q F) L (grp Q u) (rhoL Q F L u) := by
  classical
  obtain ⟨D, hD⟩ := exists_components Q L
  let S : (j : Fin D.r) → Finset (D.C j).B := fun j => Finset.univ
  have hsup : D.support S = L := by
    ext i
    rw [hD i]
    simp [HXRF.U22lAux.Components.support, S]
  obtain ⟨v, -, hv⟩ := (HXRF.U22lAux.parabolic_tuple D S u).1 (by rw [hsup]; exact hu)
  let N : Fin D.r → Finset Q.B := fun j => (Finset.univ : Finset (D.C j).B).image (D.e j)
  have memN : ∀ j i, i ∈ N j ↔ ∃ k, D.e j k = i := by
    intro j i; simp [N]
  have hne : ∀ j, (N j).Nonempty := by
    intro j
    obtain ⟨b⟩ := (D.C j).irr.1
    exact ⟨D.e j b, (memN j _).2 ⟨b, rfl⟩⟩
  have hdis : ∀ j k i, i ∈ N j → i ∈ N k → j = k := by
    intro j k i hj hk
    obtain ⟨a, rfl⟩ := (memN j i).1 hj
    obtain ⟨b, hb⟩ := (memN k _).1 hk
    exact (congrArg Sigma.fst (D.inj (a₁ := ⟨k, b⟩) (a₂ := ⟨j, a⟩) hb)).symm
  have hinj : Function.Injective N := by
    intro j k h
    obtain ⟨i, hi⟩ := hne j
    exact hdis j k i hi (h ▸ hi)
  let w : Fin D.r → Q.G := fun j => D.incl (Pi.mulSingle j (v j))
  let T (j : Fin D.r) : (k : Fin D.r) → Finset (D.C k).B := fun k => if k = j then Finset.univ else ∅
  have hT : ∀ j, D.support (T j) = N j := by
    intro j
    ext i
    rw [memN]
    simp only [HXRF.U22lAux.Components.support, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, T]
    constructor
    · rintro ⟨k, a, ha, rfl⟩
      by_cases hk : k = j
      · subst hk; exact ⟨a, rfl⟩
      · simp [hk] at ha
    · rintro ⟨a, rfl⟩
      exact ⟨j, a, by simp, rfl⟩
  have hwmem : ∀ j, w j ∈ parabolic Q.cs ↑(N j) := by
    intro j
    rw [← hT j]
    refine (HXRF.U22lAux.parabolic_tuple D (T j) _).2 ⟨Pi.mulSingle j (v j), fun k => ?_, rfl⟩
    by_cases hk : k = j
    · subst hk
      simp only [T, if_true, Finset.coe_univ]
      rw [F16.Glue.parabolic_univ]
      exact Subgroup.mem_top _
    · rw [Pi.mulSingle_eq_of_ne hk]
      exact Subgroup.one_mem _
  have hstar : ∀ j, NstarL Q F (N j) (w j) = NstarL (D.C j) F Finset.univ (v j) := by
    intro j
    rw [← hT j]
    change NstarL Q F _ (D.incl _) = _
    rw [HXRF.U22lAux.component_nstar D F (T j) (Pi.mulSingle j (v j)), Finset.sum_eq_single j]
    · simp only [T, if_true, Pi.mulSingle_eq_same]
    · intro k _ hk
      simp only [T, if_neg hk]
      exact nstar_empty _ _ _
    · intro h; exact absurd (Finset.mem_univ j) h
  have hL : NstarL Q F L u = ∑ j, NstarL Q F (N j) (w j) := by
    rw [← hv, ← hsup, HXRF.U22lAux.component_nstar D F S v]
    exact Finset.sum_congr rfl fun j _ => (hstar j).symm
  have hadj : ∀ j a b, a ≠ b → (D.C j).M a b ≠ 2 → (diagram (α Q)).Adj (D.e j a) (D.e j b) := by
    intro j a b hab hm
    exact (adj_iff Q _ _).2 ⟨fun h => hab (D.e_inj j h), by rw [← D.mat]; exact hm⟩
  have hNL : ∀ j i, i ∈ N j → i ∈ L := by
    intro j i hi
    obtain ⟨k, hk⟩ := (memN j i).1 hi
    exact (hD i).2 ⟨j, k, hk⟩
  have hstay : ∀ j i k, i ∈ N j → Relation.ReflTransGen (AdjIn (α Q) (L : Set Q.B)) i k → k ∈ N j := by
    intro j i k hi h
    induction h with
    | refl => exact hi
    | tail _ e ih =>
      obtain ⟨a, rfl⟩ := (memN j _).1 ih
      obtain ⟨j', b, rfl⟩ := (hD _).1 e.2.1
      by_cases hj : j = j'
      · subst hj; exact (memN j _).2 ⟨b, rfl⟩
      · exact absurd (D.cross j j' hj a b) ((adj_iff Q _ _).1 e.2.2).2
  have hconn : ∀ j a b, Relation.ReflTransGen (AdjIn (α Q) (L : Set Q.B)) (D.e j a) (D.e j b) := by
    intro j a b
    apply path_of_irr (D.C j) (D.e j) _ a b
    intro x y hxy hm
    exact ⟨hNL j _ ((memN j _).2 ⟨x, rfl⟩), hNL j _ ((memN j _).2 ⟨y, rfl⟩), hadj j x y hxy hm⟩
  have hset : ∀ j i, i ∈ N j →
      ((N j : Finset Q.B) : Set Q.B) = {k | k ∈ (L : Set Q.B) ∧ Relation.ReflTransGen (AdjIn (α Q) (L : Set Q.B)) i k} := by
    intro j i hi
    ext k
    constructor
    · intro hk
      obtain ⟨a, rfl⟩ := (memN j i).1 hi
      obtain ⟨b, rfl⟩ := (memN j k).1 hk
      exact ⟨hNL j _ hk, hconn j a b⟩
    · rintro ⟨-, h⟩
      exact hstay j i k hi h
  have hcomps : ∀ C : Finset Q.B, C ∈ Finset.univ.image N ↔ IsComp (α Q) (L : Set Q.B) (C : Set Q.B) := by
    intro C
    constructor
    · intro hC
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hC
      obtain ⟨i, hi⟩ := hne j
      exact ⟨i, hNL j i hi, hset j i hi⟩
    · rintro ⟨i, hi, hC⟩
      obtain ⟨j, k, hk⟩ := (hD i).1 hi
      have hij : i ∈ N j := (memN j i).2 ⟨k, hk⟩
      refine Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩
      exact Finset.coe_injective ((hset j i hij).trans hC.symm)
  let tD : Finset Q.B → Module.End ℝ (Space Q) := fun C => if h : ∃ j, N j = C then grp Q (w h.choose) else 1
  have htD : ∀ j, tD (N j) = grp Q (w j) := by
    intro j
    have h : ∃ k, N k = N j := ⟨j, rfl⟩
    have : h.choose = j := hinj h.choose_spec
    simp only [tD, dif_pos h, this]
  refine ⟨Finset.univ.image N, tD, hcomps, ?_, ?_⟩
  · intro C hC
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hC
    rw [htD j]
    refine ⟨(inW_iff Q _ _).2 ⟨w j, hwmem j, rfl⟩, fun x hx => ?_⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨k, rfl⟩ := (memN j i).1 hi
      have hm : (α Q (D.e j k) : Space Q) = Finsupp.mapDomain (D.e j) (simpleRoot k) :=
        (Finsupp.mapDomain_single).symm
      rw [hm, ← hv]
      change grp Q (D.incl (Pi.mulSingle j (v j))) _ = grp Q (D.incl v) _
      rw [D.act, D.act, Pi.mulSingle_eq_same]
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, map_smul, hx]
  · rw [Finset.sum_image fun j _ k _ h => hinj h]
    unfold rhoL
    rw [hL]
    congr 1
    · apply congrArg Finset.card
      ext i
      rw [Finset.mem_filter, Finset.mem_sdiff, mem_col]
      simp only [Finset.mem_univ, true_and]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [htD j, nmax_eq]

theorem sumrho_of_sumid (h : LSSUMID.SUMID) : LSSUMFR.SUMRHO := by
  intro Q u L hn
  have hu : u ∈ parabolic Q.cs ↑L := hn.2.1
  have hw : InW (α Q) ((frameDiagram Q).D : Set Q.B) (grp Q u) :=
    (inW_iff Q _ _).2 ⟨u, by
      change u ∈ parabolic Q.cs ↑(Finset.univ : Finset Q.B)
      rw [Finset.coe_univ, F16.Glue.parabolic_univ]
      exact Subgroup.mem_top _, rfl⟩
  have e := h (Space Q) Q.B (α Q) (frameDiagram Q) (grp Q u) hw L (grp Q u) (normal Q L u hn)
    (rhoL Q .S L u) (rhoL Q .SR L u) (rvalue Q .S L u hu) (rvalue Q .SR L u hu)
  rw [e]
  have hs : LSSUMID.parSpan (α Q) (frameDiagram Q).D = ⊤ := span_all Q
  rw [hs, top_inf_eq]
  have hm : grp Q u * grp Q u = F16.CoxeterSystem.geometricRepresentation Q.cs (u * u) :=
    (map_mul (F16.CoxeterSystem.geometricRepresentation Q.cs) u u).symm
  rw [hm]

end

end HXSUMFRAux

theorem LSSUMFR.unitProof_SUMFR : LSSUMFR.UNIT_SUMFR := by
  exact HXSUMFRAux.sumrho_of_sumid

namespace L65CT

open F1 F16 F18 HXRF LSSUMFR

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

/-- Claims C5 and C6 of the colour-transfer replies on the frame: for every finite irreducible Coxeter system with a bicolouring, both colour
choices, every `u` and every normal form `(L, u)`, every face of `K(F, u)` has at most `ρ_F(u)` atoms, `dim K(F, u) + 1 = ρ_F(u)`, and some face
has exactly `ρ_F(u)` atoms. -/
def C6FR : Prop :=
  ∀ (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B), IsNF Q L u 1 →
    (∀ φ ∈ piece Q (some F) u 1, φ.card ≤ rhoL Q F L u) ∧
    dim (piece Q (some F) u 1) + 1 = (rhoL Q F L u : ℤ) ∧
    ∃ φ ∈ piece Q (some F) u 1, φ.card = rhoL Q F L u

theorem dim_upper_all (Q : CoxFactor) (w : Q.G) :
    (dim (Kfw Q.cs Q.chi Refl.S w) + 1) + (dim (Kfw Q.cs Q.chi Refl.SR w) + 1) ≤
      (Module.finrank ℝ (LinearMap.ker (F16.CoxeterSystem.geometricRepresentation Q.cs (w * w) - 1)) : ℤ) :=
  F77.dim_upper_rel Q.cs Q.irr Q.chi w
    (fun Q w => F77.gd2_all F77.t52_nonreal_top_le F77.t52_orbit_bound F81.multiAFace_in Q w)
    (fun Q w => F77.frame_comp F77.t55_sat_component F77.t55_intrinsic_comp F77.t56_fix_conj F77.t56_conj_component
      F77.t56_frame_conj F77.t56_exact_zero F77.t52_nonreal_top_le F77.t52_orbit_sum F77.t52_orbit_bound
      F81.multiAFace_in F81.r1Tripod_in F81.r2Inner_in F81.r3Bipart_in Q w)

/-- An untwisted member is `K(F, u)`. -/
theorem piece_eq_Kfw (Q : CoxFactor) (F : F16.Refl) (u : Q.G) : piece Q (some F) u 1 = Kfw Q.cs Q.chi F u := by
  have h : pieceT Q (some F) u 1 = Tmap Q.chi F u := by
    funext v
    change Fx Q.chi F (act Q.cs u (dact 1 v)) = Fx Q.chi F (act Q.cs u v)
    rw [U22sAux.dact_id]
  unfold piece Kfw
  rw [h]

/-- Attainment in dimension form: `ρ ≤ dim K + 1` at rank `n` from the face-size equality below rank `n`. -/
theorem lower_step {n : ℕ} (hlink : NFaceDimBelow n) (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B)
    (hr : Fintype.card Q.B < n) (hn : IsNF Q L u 1) :
    (rhoL Q F L u : ℤ) ≤ dim (piece Q (some F) u 1) + 1 := by
  by_cases h : ∀ k, InJ Q F k → k ∈ L
  · exact unitProof_DimLowerJL Q F u L hn h
  · push Not at h
    obtain ⟨k, hk, hout⟩ := h
    obtain ⟨v, hv, ha⟩ := U22sAux.exists_n_vertex hn hk hout
    have h1 := hlink Q F u L hr hn {v} hv (U22sAux.singleton_isNFace ha)
    have h2 := U22sAux.singleton_link_le hv
    rw [Finset.card_singleton, Nat.cast_one] at h1
    omega

/-- `dim K + 1 = ρ` in every rank. -/
theorem dimRho_all (hsum : SUMRHO) : ∀ n, DimRhoBelow n := by
  intro n
  induction n with
  | zero => intro Q F u L h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    have hlink : NFaceDimBelow (n + 1) := unitProof_NLinkStep unitProof_RhoInv n ih
    intro Q F u L hr hn
    have hS := lower_step hlink Q Refl.S u L hr hn
    have hR := lower_step hlink Q Refl.SR u L hr hn
    have hD := hsum Q u L hn
    have hU := dim_upper_all Q u
    rw [piece_eq_Kfw] at hS hR
    rw [← hD] at hU
    push_cast at hU
    rw [piece_eq_Kfw]
    cases F <;> omega

/-- Claim C6 on the frame: every face of `K(F, u)` has at most `ρ_F(u)` atoms (both colours, every `u`, every normal form). -/
theorem face_card_le (hsum : SUMRHO) (Q : CoxFactor) (F : F16.Refl) (u : Q.G) (L : Finset Q.B) (hn : IsNF Q L u 1) :
    ∀ φ ∈ piece Q (some F) u 1, φ.card ≤ rhoL Q F L u := by
  intro φ hφ
  have h := dimRho_all hsum (Fintype.card Q.B + 1) Q F u L (Nat.lt_succ_self _) hn
  have hc := Finset.le_sup (f := Finset.card) hφ
  unfold dim at h
  omega

/-- **UB0** of the level-3 frame from the sum identity alone. -/
theorem ub0_of_sumrho (hsum : SUMRHO) : HXRF.UB0 := fun Q F u L hn φ hφ _ => face_card_le hsum Q F u L hn φ hφ

theorem c6_of_sumrho (hsum : SUMRHO) : C6FR := by
  intro Q F u L hn
  have h := dimRho_all hsum (Fintype.card Q.B + 1) Q F u L (Nat.lt_succ_self _) hn
  refine ⟨face_card_le hsum Q F u L hn, h, ?_⟩
  have hK : IsComplex (piece Q (some F) u 1) := U22sAux.piece_complex Q F u 1
  obtain ⟨φ, hφ, hc⟩ := Finset.exists_mem_eq_sup (piece Q (some F) u 1) ⟨∅, hK.1⟩ Finset.card
  refine ⟨φ, hφ, ?_⟩
  unfold dim at h
  omega

/-- The sum identity on the frame, no named input. -/
theorem sumrho : SUMRHO := unitProof_SUMFR LSSUMID.unitProof_SUMID

/-- Claims C5 and C6 on the frame, no named input. -/
theorem c6_frame : C6FR := c6_of_sumrho sumrho

/-- **UB0** of the level-3 frame, no named input. -/
theorem ub0 : HXRF.UB0 := ub0_of_sumrho sumrho

/-- Claims C5 and C6, and UB0, on the frame. -/
theorem closed : C6FR ∧ HXRF.UB0 := ⟨c6_frame, ub0⟩

end L65CT
