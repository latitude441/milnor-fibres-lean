/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step1.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace F1

attribute [local instance high] Finset.decidableDforallFinset

section Generic

variable {M : Type*} [AddCommGroup M]

/-- `GH D G E n`: the homology in degree `n` of the chains `E` (a submodule of `M`) for the differential
`D` and the grading `G` (`D` maps `G (n + 1)` into `G n`): the `n`-cycles of `E`, `E ⊓ G n ⊓ ker D`, modulo
the boundaries of the `(n + 1)`-chains of `E`, `D (E ⊓ G (n + 1))` (intersected with the cycles). -/
abbrev GH (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M) (E : Submodule ℤ M) (n : ℤ) : Type _ :=
  ↥(E ⊓ G n ⊓ LinearMap.ker D) ⧸
    (Submodule.map D (E ⊓ G (n + 1))).comap (E ⊓ G n ⊓ LinearMap.ker D).subtype

/-- Relative acyclicity of `E ≤ F` in degree `n` ("`H_n(F/E) = 0`" without forming `F/E`): every
`n`-chain of `F` whose boundary lies in `E` is, modulo `E`, the boundary of an `(n + 1)`-chain of `F`. -/
def RelAcyclic (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M) (E F : Submodule ℤ M) (n : ℤ) : Prop :=
  ∀ x ∈ F ⊓ G n, D x ∈ E → ∃ y ∈ F ⊓ G (n + 1), x - D y ∈ E

def Transport {M' : Type*} [AddCommGroup M'] (D' : M' →ₗ[ℤ] M')
    (G' : ℤ → Submodule ℤ M') (E' : Submodule ℤ M') (D : M →ₗ[ℤ] M) (G : ℤ → Submodule ℤ M)
    (E : Submodule ℤ M) (k : ℤ) : Prop :=
  ∃ Φ : M' →ₗ[ℤ] M, (∀ x ∈ E', D' x ∈ E') ∧ (∀ x ∈ E', Φ (D' x) = D (Φ x)) ∧
    (∀ n : ℤ, (E' ⊓ G' n).map Φ = E ⊓ G (n + k)) ∧ (∀ x ∈ E', Φ x = 0 → x = 0)

end Generic

section Global

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- The chains supported on (the faces of) `K`. -/
def supp (K : Finset (Finset V)) : Submodule ℤ (Finset V → ℤ) where
  carrier := {c | ∀ s, s ∉ K → c s = 0}
  add_mem' {a b} ha hb s hs := by simp [ha s hs, hb s hs]
  zero_mem' _ _ := rfl
  smul_mem' r a ha s hs := by simp [ha s hs]

variable (V) in
/-- The chains of dimension `n`: supported on the sets with `n + 1` elements. -/
def gradeC (n : ℤ) : Submodule ℤ (Finset V → ℤ) where
  carrier := {c | ∀ s : Finset V, (s.card : ℤ) ≠ n + 1 → c s = 0}
  add_mem' {a b} ha hb s hs := by simp [ha s hs, hb s hs]
  zero_mem' _ _ := rfl
  smul_mem' r a ha s hs := by simp [ha s hs]

variable (V) in
/-- The backwards grading used for cochains: index `n` holds the cochains of dimension `-n`, so that the
coboundary lowers the index by one. -/
def gradeRev (n : ℤ) : Submodule ℤ (Finset V → ℤ) :=
  gradeC V (-n)

/-- The global boundary: `(gbd c) t = ∑_{v ∉ t} sign (insert v t) v * c (insert v t)`, i.e.
`∂[s] = ∑_{v ∈ s} sign s v · [s.erase v]` on every finite subset `s` (the statement's `bdMatrix`
formula, on all of `Finset V`). -/
def gbd : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun c t := ∑ v ∈ tᶜ, sign (insert v t) v * c (insert v t)
  map_add' a b := by ext t; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext t; simp [Finset.mul_sum, mul_left_comm]

/-- The global coboundary of `K`: `(gcobd K c) s = [s ∈ K] ∑_{v ∈ s} sign s v * c (s.erase v)`; on chains
supported on `K` this is the statement's `cobd` (the dual of `bd`) under `Dual ℤ (faces → ℤ) ≅ (faces → ℤ)`. -/
def gcobd (K : Finset (Finset V)) : (Finset V → ℤ) →ₗ[ℤ] (Finset V → ℤ) where
  toFun c s := if s ∈ K then ∑ v ∈ s, sign s v * c (s.erase v) else 0
  map_add' a b := by ext s; by_cases h : s ∈ K <;> simp [h, mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext s; by_cases h : s ∈ K <;> simp [h, Finset.mul_sum, mul_left_comm]

/-- The row differential: the boundary in the unmarked part, `(idcH c) σ = gbd (c σ)`. -/
def idcH : (Finset V → Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) :=
  LinearMap.pi (fun σ => gbd ∘ₗ LinearMap.proj σ)

/-- The column differential (mark a vertex of `B`):
`(idcU B c) σ ρ = ∑_{v ∈ (σ ∩ B) \ ρ} sign (insert v ρ) v * c (σ.erase v) (insert v ρ)`; on cells,
`u(σ₀, ρ₀) = ∑_{w ∈ ρ₀ ∩ B, w ∉ σ₀} sign ρ₀ w · (insert w σ₀, ρ₀.erase w)`. -/
def idcU (B : Finset V) : (Finset V → Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) where
  toFun c σ ρ := ∑ v ∈ (σ ∩ B) \ ρ, sign (insert v ρ) v * c (σ.erase v) (insert v ρ)
  map_add' a b := by ext σ ρ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext σ ρ; simp [Finset.mul_sum, mul_left_comm]

/-- The total differential of the IDC. -/
def idcD (B : Finset V) : (Finset V → Finset V → ℤ) →ₗ[ℤ] (Finset V → Finset V → ℤ) :=
  idcH + idcU B

variable (V) in
/-- The IDC grading: the degree of a cell `(σ, ρ)` is `|ρ|`. -/
def gradeT (n : ℤ) : Submodule ℤ (Finset V → Finset V → ℤ) where
  carrier := {c | ∀ σ ρ : Finset V, (ρ.card : ℤ) ≠ n → c σ ρ = 0}
  add_mem' {a b} ha hb σ ρ h := by simp [ha σ ρ h, hb σ ρ h]
  zero_mem' _ _ _ := rfl
  smul_mem' r a ha σ ρ h := by simp [ha σ ρ h]

/-- The IDC of `(Δ, B)`: chains supported on the cells `(σ, ρ)` with `σ ⊆ B`, `σ ∩ ρ = ∅`, `σ ∪ ρ ∈ Δ`. -/
def cellsT (Δ : Finset (Finset V)) (B : Finset V) : Submodule ℤ (Finset V → Finset V → ℤ) where
  carrier := {c | ∀ σ ρ : Finset V, ¬ (σ ⊆ B ∧ Disjoint σ ρ ∧ σ ∪ ρ ∈ Δ) → c σ ρ = 0}
  add_mem' {a b} ha hb σ ρ h := by simp [ha σ ρ h, hb σ ρ h]
  zero_mem' _ _ _ := rfl
  smul_mem' r a ha σ ρ h := by simp [ha σ ρ h]

/-- The column subcomplex: chains supported on the cells `(∅, ρ)`, `ρ ∈ Δ[A]` (a copy of `C~(Δ[A])`
shifted up by one). -/
def colSub (Δ : Finset (Finset V)) (A : Finset V) : Submodule ℤ (Finset V → Finset V → ℤ) where
  carrier := {c | ∀ σ ρ : Finset V, ¬ (σ = ∅ ∧ ρ ∈ induced Δ A) → c σ ρ = 0}
  add_mem' {a b} ha hb σ ρ h := by simp [ha σ ρ h, hb σ ρ h]
  zero_mem' _ _ _ := rfl
  smul_mem' r a ha σ ρ h := by simp [ha σ ρ h]

/-- `theta σ ρ = (-1)^#{(x, y) ∈ σ × ρ : y < x}`: the sign of the shuffle of `σ` past `ρ`. -/
def theta (σ ρ : Finset V) : ℤ :=
  (-1) ^ ((σ ×ˢ ρ).filter (fun p => p.2 < p.1)).card

def slant (ζ : Finset V → ℤ) (σ : Finset V) : Finset V → Finset V → ℤ :=
  fun σ' ρ => if σ' = σ ∧ Disjoint σ ρ then theta σ ρ * ζ (σ ∪ ρ) else 0

/-- The row subcomplex: spanned by the slants of `ζ` at the faces of `Δ[B]`. -/
def rowSub (Δ : Finset (Finset V)) (B : Finset V) (ζ : Finset V → ℤ) :
    Submodule ℤ (Finset V → Finset V → ℤ) :=
  Submodule.span ℤ (slant ζ '' {σ | σ ∈ induced Δ B})

/-- `ζ` is an orientation of the homology `d`-sphere `Δ`: a `d`-cycle supported on `Δ` with
coefficient `±1` on every face with `d + 1` vertices (every facet). -/
def IsOrient (Δ : Finset (Finset V)) (d : ℤ) (ζ : Finset V → ℤ) : Prop :=
  ζ ∈ supp Δ ⊓ gradeC V d ∧ gbd ζ = 0 ∧ ∀ F ∈ Δ, (F.card : ℤ) = d + 1 → ζ F = 1 ∨ ζ F = -1

end Global

section Interfaces

variable (V : Type*) [LinearOrder V] [Fintype V]

structure ChainFacts : Prop where
  gbd_gbd : ∀ c : Finset V → ℤ, gbd (gbd c) = 0
  gbd_grade : ∀ (n : ℤ) (c : Finset V → ℤ), c ∈ gradeC V (n + 1) → gbd c ∈ gradeC V n
  gbd_supp : ∀ K : Finset (Finset V), IsComplex K → ∀ c ∈ supp K, gbd c ∈ supp K
  gcobd_gcobd : ∀ K : Finset (Finset V), IsComplex K → ∀ c : Finset V → ℤ, gcobd K (gcobd K c) = 0
  gcobd_grade : ∀ (K : Finset (Finset V)) (n : ℤ) (c : Finset V → ℤ),
    c ∈ gradeRev V (n + 1) → gcobd K c ∈ gradeRev V n
  gcobd_supp : ∀ (K : Finset (Finset V)) (c : Finset V → ℤ), gcobd K c ∈ supp K
  idcD_idcD : ∀ (B : Finset V) (c : Finset V → Finset V → ℤ), idcD B (idcD B c) = 0
  idcD_grade : ∀ (B : Finset V) (n : ℤ) (c : Finset V → Finset V → ℤ),
    c ∈ gradeT V (n + 1) → idcD B c ∈ gradeT V n
  idcD_cells : ∀ (Δ : Finset (Finset V)) (B : Finset V), IsComplex Δ →
    ∀ c ∈ cellsT Δ B, idcD B c ∈ cellsT Δ B
  slant_cycle : ∀ (ζ : Finset V → ℤ) (σ : Finset V), gbd ζ = 0 → idcH (slant ζ σ) = 0
  slant_u : ∀ (B : Finset V) (ζ : Finset V → ℤ) (σ : Finset V),
    idcU B (slant ζ σ) =
      ∑ v ∈ B \ σ, ((-1 : ℤ) ^ (σ.filter (fun x => v < x)).card) • slant ζ (insert v σ)

structure BridgeFacts : Prop where
  homology_equiv : ∀ (K : Finset (Finset V)) (n : ℤ), IsComplex K →
    Nonempty (homology K n ≃ₗ[ℤ] GH gbd (gradeC V) (supp K) n)
  cohomology_equiv : ∀ (K : Finset (Finset V)) (n : ℤ), IsComplex K →
    Nonempty (cohomology K n ≃ₗ[ℤ] GH (gcobd K) (gradeRev V) (supp K) (-n))
  vanish_iff : ∀ (K : Finset (Finset V)) (n : ℤ), IsComplex K →
    (Subsingleton (homology K n) ↔
      ∀ z ∈ supp K ⊓ gradeC V n, gbd z = 0 → ∃ y ∈ supp K ⊓ gradeC V (n + 1), gbd y = z)
  top_cyclic : ∀ (K : Finset (Finset V)) (e : ℤ), IsComplex K → (∀ s ∈ K, (s.card : ℤ) ≤ e + 1) →
    Nonempty (homology K e ≃ₗ[ℤ] ℤ) →
    ∃ γ ∈ supp K ⊓ gradeC V e, gbd γ = 0 ∧ γ ≠ 0 ∧
      ∀ z ∈ supp K ⊓ gradeC V e, gbd z = 0 → ∃ c : ℤ, z = c • γ

structure SphereFacts : Prop where
  isComplex_link : ∀ (Δ : Finset (Finset V)) (s : Finset V), IsComplex Δ → s ∈ Δ →
    IsComplex (link Δ s)
  isComplex_induced : ∀ (Δ : Finset (Finset V)) (A : Finset V), IsComplex Δ → IsComplex (induced Δ A)
  link_empty : ∀ Δ : Finset (Finset V), link Δ ∅ = Δ
  link_link : ∀ (Δ : Finset (Finset V)) (s t : Finset V), IsComplex Δ → t ∈ link Δ s →
    link (link Δ s) t = link Δ (s ∪ t)
  link_induced : ∀ (Δ : Finset (Finset V)) (W s : Finset V), s ⊆ W →
    link (induced Δ W) s = induced (link Δ s) W
  sphere_link : ∀ (Δ : Finset (Finset V)) (d : ℤ) (s : Finset V), IsHomologySphere Δ d → s ∈ Δ →
    IsHomologySphere (link Δ s) (d - s.card)
  sphere_card_le : ∀ (Δ : Finset (Finset V)) (d : ℤ), IsHomologySphere Δ d →
    ∀ s ∈ Δ, (s.card : ℤ) ≤ d + 1
  sphere_facet : ∀ (Δ : Finset (Finset V)) (d : ℤ), IsHomologySphere Δ d →
    ∀ s ∈ Δ, ∃ F ∈ Δ, s ⊆ F ∧ (F.card : ℤ) = d + 1

def ColFacts : Prop :=
  ∀ (Δ : Finset (Finset V)) (A : Finset V), IsComplex Δ →
    Transport gbd (gradeC V) (supp (induced Δ A)) (idcD Aᶜ) (gradeT V) (colSub Δ A) 1 ∧
    colSub Δ A ≤ cellsT Δ Aᶜ ∧
    ∀ n : ℤ, RelAcyclic (idcD Aᶜ) (gradeT V) (colSub Δ A) (cellsT Δ Aᶜ) n

def OrientExists : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ), IsHomologySphere Δ d → ∃ ζ : Finset V → ℤ, IsOrient Δ d ζ

def RowFacts : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ) (ζ : Finset V → ℤ) (B : Finset V),
    IsHomologySphere Δ d → IsOrient Δ d ζ →
      rowSub Δ B ζ ≤ cellsT Δ B ∧ ∀ n : ℤ, RelAcyclic (idcD B) (gradeT V) (rowSub Δ B ζ) (cellsT Δ B) n

def DualFacts : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ) (ζ : Finset V → ℤ) (B : Finset V),
    IsHomologySphere Δ d → IsOrient Δ d ζ →
      Transport (gcobd (induced Δ B)) (gradeRev V) (supp (induced Δ B)) (idcD B) (gradeT V)
        (rowSub Δ B ζ) d

def ADProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ), IsHomologySphere Δ d → ∀ (A : Finset V) (i : ℤ),
    Nonempty (homology (induced Δ A) i ≃ₗ[ℤ] cohomology (induced Δ Aᶜ) (d - 1 - i))

def RSJProp : Prop :=
  ∀ (Δ : Finset (Finset V)) (d : ℤ) (W : Finset V) (k : ℕ),
    IsHomologySphere Δ d → (∀ F ∈ facets Δ, (F ∩ W).card = k) → IsCM (induced Δ W)

end Interfaces

end F1
