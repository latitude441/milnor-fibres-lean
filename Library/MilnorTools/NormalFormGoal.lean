/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PlanCloses
public import Library.MilnorTools.ShWinInj

@[expose] public section

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace EVEN

open Topology Filter

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

/-- the phase of the point `r_1(v_i)`: `1` for a node of the colour `0`, `e^(-πi m/(mh + 2))` for a node of the colour `1` (`e` = the colour) -/
noncomputable def fz {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (e : Bool) : ℂ := if e then Complex.exp (((-(Real.pi * (m : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I) else 1

/-- the inclusion of the span of the simple roots of `K`, over `ℂ` -/
noncomputable def emC (K : Set B) (z : K → ℂ) : B → ℂ := ∑ k, z k • cv (simpleRoot (k : B))

/-- **THE NORMAL FORM AT A VERTEX** `v_i`. `P c` are the components of the diagram without `i`, `Qc c` an equivariant flat map of `W_(P c)` at the same level `m`. The point `z_1 = s fz ω_i`, `s > 0`, is on the ray of `r_1(v_i)`, with `Q(z_1) = ω_i`.
Near `z_1` there is a chart `Θ = (λ, (u_c)_c)` (a homeomorphism of open sets of `V_ℂ` and `ℂ × Π_c V_(c,ℂ)`) with `λ(z_1) = 1`, `u_c(z_1) = 0`, such that
(1) `Q = λ ω_i + Σ_c Q_c(u_c)`; (2) the mirrors are the mirrors of the `W_(P c)`; (3) `Θ` commutes with `W_(I - i)` (`u c` = the part of `w` in `W_(P c)`);
(4) the points of `fz C` (`C` the open chamber of `W`) go to points of `fz_c C_c` (`C_c` the open chamber of `W_(P c)`). -/
def NFV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (i : B) {r : ℕ} (P : Fin r → Set B) (Qc : ∀ c, (P c → ℂ) → P c → ℂ) : Prop :=
  ∃ (s : ℝ) (Θ : OpenPartialHomeomorph (B → ℂ) (ℂ × (∀ c, P c → ℂ))), 0 < s ∧
    ((s : ℂ) * fz χ m (χ.colour i)) • cv (TWM.fundW M i) ∈ Θ.source ∧ Θ (((s : ℂ) * fz χ m (χ.colour i)) • cv (TWM.fundW M i)) = (1, 0) ∧
    (∀ z ∈ Θ.source, Q z = (Θ z).1 • cv (TWM.fundW M i) + ∑ c, emC (P c) (Qc c ((Θ z).2 c))) ∧
    (∀ z ∈ Θ.source, z ∈ Rg cs ↔ ∀ c, (Θ z).2 c ∈ Rg (pcs cs (P c))) ∧
    (∀ w u, w ∈ F16.parabolic cs {j | j ≠ i} → LINKM.Pts cs w u → ∀ z ∈ Θ.source, wC cs w z ∈ Θ.source ∧ (Θ (wC cs w z)).1 = (Θ z).1 ∧ ∀ c, (Θ (wC cs w z)).2 c = wC (pcs cs (P c)) (u c) ((Θ z).2 c)) ∧
    ∀ z ∈ Θ.source, z ∈ (fun z => fz χ m (χ.colour i) • z) '' Cham M → ∀ c, (Θ z).2 c ∈ (fun z => fz (pchi χ (P c)) m (χ.colour i) • z) '' Cham (F13.restrictMatrix M (P c))

/-- **CLAUSE (7) of LABELS**: each cell has a vertex -/
def HASV (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop := ∀ Z, IsCell cs Q Z → ∃ v ∈ Vtx χ st m, r1 cs χ m v ∈ closure Z

end Defs

/-- **E5 (ii)** the normal form at each vertex `v_i`, for every irreducible `W` of rank at least two, `m` even -/
def UNIT_NFV : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  2 ≤ Fintype.card B → ∀ Q, IsQ cs χ m Q → ∀ (i : B) (r : ℕ) (P : Fin r → Set B), Comps M {i} P → ∀ Qc : ∀ c, (P c → ℂ) → P c → ℂ, (∀ c, IsQ (pcs cs (P c)) (pchi χ (P c)) m (Qc c)) → NFV cs χ m Q i P Qc

/-- **E5 (iii)** each cell has a vertex -/
def UNIT_HASV : Prop := ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → Even m →
  ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) → 2 ≤ Fintype.card B → ∀ Q, IsQ cs χ m Q → CELLS cs Q → NOLINE cs Q → HASV cs χ st m Q

end EVEN

end
