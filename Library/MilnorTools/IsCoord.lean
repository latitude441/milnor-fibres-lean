/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TriZeroRight
public import Library.MilnorTools.IsIsoOfNe

@[expose] public section

set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace SKEL

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open VIII10C.CatStab (Cond HN dst mass Carries IsTwist Br Quo)

open VIII10C.DG (DQ IsSimpleAt Stab StabBr)

open SMCD

open KTWIST (TwGen Perf)

open CLCHART (TropAtlas mutM mutT Hhalf)

universe v u w

section General

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (B : Type w)

variable {C} in
/-- the class of the objects with all HN phases in `[a, a+1)`; `Hw σ 0` is `SMCD.Hc σ` -/
def Hw (σ : Cond C) (a : ℝ) (E : C) : Prop := ∃ l, HN σ.P E l ∧ ∀ p ∈ l, a ≤ p.1 ∧ p.1 < a + 1

variable [Linear ℂ C]

/-- **S1, heart and charges give one stability condition**: let `K_0(C)` be free of rank `|B|`, `X` a simple-minded collection, `z i ∈ ℍ` (the half-plane `0 ≤ arg z < π`). There is exactly one stability condition `σ` with `Z_σ(X i) = z i`
and `U_σ = Up X 0`. -/
def S1 : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∀ z : B → ℂ, (∀ i, z i ∈ Hhalf) → ∃! σ : Cond C, (∀ i, σ.Z (X i) = z i) ∧ ∀ E, Uc σ E ↔ Up X 0 E

/-- **S4 (b), the metric estimate**: let `X` be a simple-minded collection and let `Hrt X` be the class of the phases in `[a, a+1)` for `σ`. For each `ε > 0` there is `δ > 0`: each `σ'` for which `Hrt X` is also the class of the phases in `[a, a+1)`,
and with `|Z_σ'(X i) - Z_σ(X i)| < δ` for all `i`, has `dst σ σ' < ε`. (The plan has `a = -α`.) -/
def S4b : Prop := ∀ [Finite B] (X : B → C), SMC X → ∀ (a : ℝ) (σ : Cond C), (∀ E, Hrt X E ↔ Hw σ a E) → ∀ ε : ENNReal, 0 < ε →
  ∃ δ : ℝ, 0 < δ ∧ ∀ σ' : Cond C, (∀ E, Hrt X E ↔ Hw σ' a E) → (∀ i, ‖σ'.Z (X i) - σ.Z (X i)‖ < δ) → dst σ σ' < ε

/-- **S5, the charges of the simple objects are local coordinates**: let `K_0(C)` be free of rank `|B|`, `X` a simple-minded collection, `U_σ = Up X 0`. There are `0 < α < 1` and a homeomorphism `e` from an open neighbourhood of `σ` to an open set of `ℂ^B`,
with `e τ = (Z_τ(X i))_i`, such that for each `τ` in this neighbourhood `Hrt X` is the class of the phases in `[-α, 1-α)`. (The section `s` of the plan is `e⁻¹`.) -/
def S5 : Prop := ∀ [Finite B] (_ : Module.Basis B ℤ (K0 C)) (X : B → C), SMC X → ∀ σ : Cond C, (∀ E, Uc σ E ↔ Up X 0 E) →
  ∃ (α : ℝ) (e : OpenPartialHomeomorph (Cond C) (B → ℂ)), 0 < α ∧ α < 1 ∧ σ ∈ e.source ∧ (∀ τ ∈ e.source, ∀ i, e τ i = τ.Z (X i)) ∧ ∀ τ ∈ e.source, ∀ E, Hrt X E ↔ Hw τ (-α) E

end General

section Quiv

variable (B : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)]

/-- the shift functors of `DQ B` are `ℂ`-linear; this is `KTWIST.dq_shift_linear`, made an instance here -/
instance dqLin (n : ℤ) : (shiftFunctor (DQ B) n).Linear ℂ := KTWIST.dq_shift_linear B n

/-- **The standing hypothesis `Dyn`**: the quiver on `B` is an orientation of the diagram of a finite irreducible simply laced Coxeter group (types A, D, E). -/
def Dyn : Prop := ∃ (M : CoxeterMatrix B) (W : Type) (_ : Group W) (_ : Finite W) (_ : CoxeterSystem M W), F16.IsIrreducible M ∧ (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) ∧ VIII10C.IsOrient M

def K2 : Prop := (∃ S : B → DQ B, ∀ i, IsSimpleAt i (S i)) ∧ ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) →
  (∀ S' : B → DQ B, (∀ i, IsSimpleAt i (S' i)) → ∀ i, Nonempty (S i ≅ S' i)) ∧ (∃ b : Module.Basis B ℤ (K0 (DQ B)), ∀ i, b i = cls (S i)) ∧ ∀ E, ∃ m, Up S m E

/-- **K3 (b), the Hom spaces**: all Hom spaces are finite-dimensional; `Hom(E, F[m])` is 0 for all but finitely many `m`; `Hom(S i, S j[m])` has the dimension `δ_ij`, `#(j → i)`, `#(i → j)`, `δ_ij` for `m = 0, 1, 2, 3`, and 0 for the other `m`. -/
def K3b : Prop := (∀ E F : DQ B, Module.Finite ℂ (E ⟶ F)) ∧ (∀ E F : DQ B, {m : ℤ | ∃ f : E ⟶ F⟦m⟧, f ≠ 0}.Finite) ∧
  ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (i j : B) (m : ℤ), Module.finrank ℂ (S i ⟶ (S j)⟦m⟧) =
    if m = 0 then (if i = j then 1 else 0) else if m = 1 then Fintype.card (j ⟶ i) else if m = 2 then Fintype.card (i ⟶ j) else if m = 3 then (if i = j then 1 else 0) else 0

variable {B}

def eul (x y : B → ℤ) : ℤ := ∑ i, x i * y i - ∑ i, ∑ j, (Fintype.card (j ⟶ i) : ℤ) * x i * y j

/-- `e` is the class vector of `E` for the family `S`: `[E] = ∑ e_i [S i]` in `K_0` -/
def IsVec (S : B → DQ B) (E : DQ B) (e : B → ℤ) : Prop := cls E = ∑ i, e i • cls (S i)

/-- the class `𝒢` of the functors that are made from the twists in the simple objects by composition and quasi-inverse -/
abbrev Tw : (DQ B ⥤ DQ B) → Prop := TwGen fun S : DQ B => ∃ i : B, IsSimpleAt i S

/-- the matrix `vM Y` with real entries -/
noncomputable def vR (Y : B → DQ B) : Matrix B B ℝ := fun i j => (vM Y i j : ℝ)

variable (B)

/-- **K3 (c), the Ringel formula**: for `E`, `F` in the heart of the simple objects with the class vectors `e`, `f`: `dim Hom(E, F) - dim Hom(E, F[1]) = ⟨e, f⟩`. -/
def K3c : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ E F : DQ B, Hrt S E → Hrt S F → ∀ e f : B → ℤ, IsVec S E e → IsVec S F f →
  (Module.finrank ℂ (E ⟶ F) : ℤ) - Module.finrank ℂ (E ⟶ F⟦(1:ℤ)⟧) = eul e f

/-- **K3 (d), no second extensions inside the heart**: for a distinguished triangle `F' → F → F''` with the three objects in `Hrt S` and `N` in `Hrt S`, the maps `Hom(F, N[1]) → Hom(F', N[1])` and `Hom(N, F[1]) → Hom(N, F''[1])` are onto. -/
def K3d : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (F' F F'' N : DQ B) (a : F' ⟶ F) (b : F ⟶ F'') (c : F'' ⟶ F'⟦(1:ℤ)⟧), Triangle.mk a b c ∈ distTriang (DQ B) →
  Hrt S F' → Hrt S F → Hrt S F'' → Hrt S N → (∀ y : F' ⟶ N⟦(1:ℤ)⟧, ∃ z : F ⟶ N⟦(1:ℤ)⟧, a ≫ z = y) ∧ ∀ y : N ⟶ F''⟦(1:ℤ)⟧, ∃ z : N ⟶ F⟦(1:ℤ)⟧, z ≫ b⟦(1:ℤ)⟧' = y

/-- **K4, the perfect pairing**: for a simple object `S` and each `E` the composition `Hom(S, E) × Hom(E, S[3]) → Hom(S, S[3])` is non-degenerate on both sides. (`Hom(S, S[3])` has dimension 1 and the spaces are finite-dimensional by K3 (b), so the pairing is perfect.) -/
def K4 : Prop := ∀ (i : B) (S : DQ B), IsSimpleAt i S → Perf S

/-- **K8 (a)**: the spherical twist in each simple object exists. (The text of ob-lean-twist.) -/
def K8a : Prop := ∀ (i : B) (S : DQ B), IsSimpleAt i S → ∃ Φ : DQ B ⥤ DQ B, IsTwist S Φ

/-- **K9, the form is positive**: `1 ≤ ⟨x, x⟩` for `x ≠ 0` in `ℤ^B`. -/
def K9 : Prop := ∀ x : B → ℤ, x ≠ 0 → 1 ≤ eul x x

variable {B} in
/-- `Chn P Y Z φ`: a chain of forward tilts `Y = Z_0, Z_1, ..., Z_n = Z` in the class `P` of collections (each `Z_r`, also `Z_0`, is in `P`); `φ` is the composition of the tropical mutations `mutT (vM Z_r) k_r` along it. (Each chain has exactly one `φ` for its steps.) -/
inductive Chn (P : (B → DQ B) → Prop) (Y : B → DQ B) : (B → DQ B) → ((B → ℝ) → (B → ℝ)) → Prop
  | refl : P Y → Chn P Y Y id
  | step {Z Z' : B → DQ B} {φ : (B → ℝ) → (B → ℝ)} {k : B} : Chn P Y Z φ → Fwd Z k Z' → P Z' → Chn P Y Z' (mutT (vR Z) k ∘ φ)

/-- **G1, no 2-cycles**: a simple-minded collection in the interval of `S`, whose members are images of shifts of simple objects under functors of `𝒢` (the functor may depend on the member), is `Good`. -/
def G1 : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ Y : B → DQ B, SMC Y → Itv S Y → (∀ i, ∃ (Θ : DQ B ⥤ DQ B) (a : B) (m : ℤ), Tw Θ ∧ Nonempty (Y i ≅ Θ.obj ((S a)⟦m⟧))) → Good Y

/-- **G2 (a), reachable collections**: a collection `Y` that is reachable from `S` is `Good`; it is the image under one functor of `𝒢` of a reachable collection `Y₀` in the interval of `S`; each member is the image of a shift of a simple object under a functor of `𝒢`. -/
def G2a : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ Y : B → DQ B, Rch S Y →
  Good Y ∧ (∃ (Θ : DQ B ⥤ DQ B) (Y₀ : B → DQ B), Tw Θ ∧ Rch S Y₀ ∧ Itv S Y₀ ∧ ∀ i, Nonempty (Y i ≅ Θ.obj (Y₀ i))) ∧
    ∀ i, ∃ (Θ : DQ B ⥤ DQ B) (a : B) (m : ℤ), Tw Θ ∧ Nonempty (Y i ≅ Θ.obj ((S a)⟦m⟧))

/-- **G2 (b), forward and backward tilt differ by a twist**: let `Y` be reachable, `Yp` a forward and `Ym` a backward tilt of `Y` at `k`. Each twist `Φ` in an object `T` with `Y k ≅ T[m]` sends `Yp i` to `Ym i`, for all `i`; and there is such a functor in `𝒢`. -/
def G2b : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (Y Yp Ym : B → DQ B) (k : B), Rch S Y → Fwd Y k Yp → Bwd Y k Ym →
  (∀ (T : DQ B) (Φ : DQ B ⥤ DQ B) (m : ℤ), IsTwist T Φ → Nonempty (Y k ≅ T⟦m⟧) → ∀ i, Nonempty (Φ.obj (Yp i) ≅ Ym i)) ∧
  ∃ Ψ : DQ B ⥤ DQ B, Tw Ψ ∧ ∀ i, Nonempty (Ψ.obj (Yp i) ≅ Ym i)

/-- **G3 (a), the dictionary for the classes and the matrix**: let `Y` be reachable. For a forward tilt `Y'` at `k`: `[Y' k] = -[Y k]`, `[Y' j] = [Y j] + max(0, v_kj) [Y k]` for `j ≠ k`, and `vM Y' = mutM (vM Y) k`. For a backward tilt the same with `max(0, -v_kj)`. -/
def G3a : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (Y Y' : B → DQ B) (k : B), Rch S Y →
  (Fwd Y k Y' → cls (Y' k) = -cls (Y k) ∧ (∀ j ≠ k, cls (Y' j) = cls (Y j) + max 0 (vM Y k j) • cls (Y k)) ∧ vR Y' = mutM (vR Y) k) ∧
  (Bwd Y k Y' → cls (Y' k) = -cls (Y k) ∧ (∀ j ≠ k, cls (Y' j) = cls (Y j) + max 0 (-vM Y k j) • cls (Y k)) ∧ vR Y' = mutM (vR Y) k)

/-- **G3 (b), the dictionary for the coordinates**: for an additive function `ξ` with `ξ(Y k) ≥ 0` the values on a forward tilt at `k` are `mutT (vM Y) k` of the values on `Y`; for `ξ(Y k) ≤ 0` the same for a backward tilt. -/
def G3b : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (Y Y' : B → DQ B) (k : B), Rch S Y → ∀ ξ : DQ B → ℝ, Addv ξ →
  (Fwd Y k Y' → 0 ≤ ξ (Y k) → (fun j => ξ (Y' j)) = mutT (vR Y) k fun j => ξ (Y j)) ∧ (Bwd Y k Y' → ξ (Y k) ≤ 0 → (fun j => ξ (Y' j)) = mutT (vR Y) k fun j => ξ (Y j))

/-- **G3 (c), along a chain in the interval**: for a chain of forward tilts from a reachable `Y` to `Z` inside the interval of `Y`, and an additive `ξ` with `ξ(Y i) ≥ 0` for all `i`: the values on `Z` are `φ` of the values on `Y`. -/
def G3c : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ Y : B → DQ B, Rch S Y → ∀ Z φ, Chn (Itv Y) Y Z φ → ∀ ξ : DQ B → ℝ, Addv ξ → (∀ i, 0 ≤ ξ (Y i)) →
  (fun i => ξ (Z i)) = φ fun i => ξ (Y i)

/-- **G4 (a), the interval is finite**: for a reachable `Y` the classes `Up Z 0`, for the chains of forward tilts from `Y` to `Z` inside the interval of `Y`, are finitely many. -/
def G4a : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ Y : B → DQ B, Rch S Y → {U : DQ B → Prop | ∃ Z φ, Chn (Itv Y) Y Z φ ∧ U = Up Z 0}.Finite

/-- **G4 (b), each class in the interval is reached**: for a reachable `Y`, each extension class `U` with `Up Y 1 ⊆ U ⊆ Up Y 0` is `Up Z 0` for a chain of forward tilts from `Y` to `Z` inside the interval of `Y`, with `U ⊆ Up Z' 0` for each member `Z'` of the chain. -/
def G4b : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ Y : B → DQ B, Rch S Y → ∀ U : DQ B → Prop, IsExtCl U → (∀ E, Up Y 1 E → U E) → (∀ E, U E → Up Y 0 E) →
  ∃ Z φ, Chn (fun Z' => Itv Y Z' ∧ ∀ E, U E → Up Z' 0 E) Y Z φ ∧ ∀ E, U E ↔ Up Z 0 E

/-- **G5 (a)**: let `Y` be reachable, `m ≥ 0`, `U` an extension class with `U[1] ⊆ U` and `Up Y m ⊆ U ⊆ Up Y 0`. Then `U = Up Z 0` for a chain of forward tilts from `Y` to `Z` with `U ⊆ Up Z' 0` for each member `Z'` of the chain. -/
def G5a : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ Y : B → DQ B, Rch S Y → ∀ m : ℤ, 0 ≤ m → ∀ U : DQ B → Prop, IsExtCl U → (∀ E, U E → U (E⟦(1:ℤ)⟧)) → (∀ E, Up Y m E → U E) → (∀ E, U E → Up Y 0 E) →
  ∃ Z φ, Chn (fun Z' => ∀ E, U E → Up Z' 0 E) Y Z φ ∧ ∀ E, U E ↔ Up Z 0 E

/-- **G5 (b), all hearts are reachable**: for each stability condition `σ` there is a reachable `Y` with `U_σ = Up Y 0`. -/
def G5b : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ σ : Stab B, ∃ Y : B → DQ B, Rch S Y ∧ ∀ E, Uc σ E ↔ Up Y 0 E

/-- **G5 (c)**: for each `N` the classes `Up Y 0` with `Y` reachable and `Up S N ⊆ Up Y 0 ⊆ Up S (-N)` are finitely many. -/
def G5c : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ N : ℤ, {U : DQ B → Prop | ∃ Y : B → DQ B, Rch S Y ∧ U = Up Y 0 ∧ (∀ E, Up S N E → Up Y 0 E) ∧ ∀ E, Up Y 0 E → Up S (-N) E}.Finite

variable {B} in
/-- the rules (a), (b), (c) of G6 for a family of coordinates `q Y : A.X → ℝ^B` on the reachable `Y`: (a) at `S` it is the chart of `A.X` at `s₀`, with the names `e₀`; (b) a forward tilt at `k` acts by `mutT (vM Y) k`; (c) an isomorphism of collections with a change `π` of the names moves the names.
(The values of `q Y` for `Y` not reachable have no meaning.) -/
def IsCoord (S : B → DQ B) (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀) (q : (B → DQ B) → A.X → B → ℝ) : Prop :=
  (∀ x i, q S x i = x.1 s₀ (e₀ i)) ∧ (∀ (Y Y' : B → DQ B) (k : B), Rch S Y → Fwd Y k Y' → ∀ x, q Y' x = mutT (vR Y) k (q Y x)) ∧
    ∀ (Y Y' : B → DQ B) (π : B ≃ B), Rch S Y → Rch S Y' → (∀ i, Nonempty (Y i ≅ Y' (π i))) → ∀ x i, q Y x i = q Y' x (π i)

/-- **G6, confluence** (it replaces Theorem 9.1 of the source): let `A` have the matrix of the quiver at `s₀`, with the names `e₀`. There is a family `q` with the rules (a), (b), (c); it is unique on the reachable collections; and each `q Y` is a chart of `A.X`:
there are a vertex `s` and names `o : B ≃ I(s)` with `q Y x i = x.1 s (o i)` and `vM Y i j = v_s (o i) (o j)`. -/
def G6 : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
  ∃ q, IsCoord S A s₀ e₀ q ∧ (∀ q', IsCoord S A s₀ e₀ q' → ∀ Y, Rch S Y → q' Y = q Y) ∧
    ∀ Y, Rch S Y → ∃ (s : A.V) (o : B ≃ A.I s), (∀ x i, q Y x i = x.1 s (o i)) ∧ ∀ i j, vR Y i j = A.v s (o i) (o j)

/-- **G7, the twists keep the coordinates**: for `Θ` in `𝒢` and `Y` reachable, `Θ Y` is reachable and `q (Θ Y) = q Y`. -/
def G7 : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
  ∀ q, IsCoord S A s₀ e₀ q → ∀ Θ : DQ B ⥤ DQ B, Tw Θ → ∀ Y, Rch S Y → Rch S (fun i => Θ.obj (Y i)) ∧ q (fun i => Θ.obj (Y i)) = q Y

variable {B} in
/-- `Ω` has the central charges as its coordinates: for `U_σ = Up Y 0` with `Y` reachable, and `(x, y) = Ω[σ]`: `q Y x i = Re Z_σ(Y i)` and `q Y y i = Im Z_σ(Y i)`. (`Quotient.mk'' σ` is `STABZ.cl σ`, the class of `σ` in `Stab(D)/Br(D)`.) -/
def IsOm (S : B → DQ B) (A : TropAtlas) (q : (B → DQ B) → A.X → B → ℝ) (Ω : StabBr B → A.S) : Prop :=
  ∀ (σ : Stab B) (Y : B → DQ B), Rch S Y → (∀ E, Uc σ E ↔ Up Y 0 E) → ∀ i, q Y (Ω (Quotient.mk'' σ)).1.1 i = (σ.Z (Y i)).re ∧ q Y (Ω (Quotient.mk'' σ)).1.2 i = (σ.Z (Y i)).im

/-- **G8, `Ω` is a bijection**: there is a bijection `Ω : Stab(D)/Br(D) → 𝒮` with the central charges as its coordinates. (By G5 (b) it is unique.) -/
def G8 : Prop := ∀ S : B → DQ B, (∀ i, IsSimpleAt i (S i)) → ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) →
  ∀ q, IsCoord S A s₀ e₀ q → ∃ Ω : StabBr B ≃ A.S, IsOm S A q Ω

/-- **G11** (`STABUC.StabConn B`): `Stab(D)` is connected. -/
def G11 : Prop := ConnectedSpace (Stab B)

end Quiv

end SKEL
