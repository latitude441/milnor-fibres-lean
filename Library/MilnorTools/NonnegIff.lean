/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.MulAp
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.MemFacFalse
public import Library.MilnorTools.ImageEraseOfInjOn
public import Library.MilnorTools.ZpwImageZero
public import Library.ParkingComplex.Step49.C1Api

@[expose] public section

/-!
# Places, frames and canonical decompositions

HAND PROOF. A place `x = (t, i)` is a time `t ∈ ℤ` and a node `i` whose colour agrees with the parity of `t`. `F_t` is the alternating product of the two colour classes, `d_x = F_t α_i` and `l_x = F_t ω_i`; `h` is the Coxeter number, `γ = c_0 c_1`.
(1) Notation (`nota`). `F_(t+2) = γ F_t`, and `F_(t+h) = F_t w₀` because `h` alternating classes give the longest element `w₀`. As `w₀ α_i = -α_(i*)`, `d` and `l` change the sign under the shift `(t, i) ↦ (t + h, i*)`.
(2) The rules for `⟨d_x, l_y⟩` (`lemN`). They are the rules of the general model of frames (`gal`), read at the places (`ipdl`): the value is `≥ 0` for `0 ≤ t_x - t_y ≤ h - 1`, it is `1` or `0` for `t_x = t_y`, it is `≤ 0` for `1 ≤ t_y - t_x ≤ h + 1`, and it is `0` at the distances `1`, `h - 1` and `h + 1` of `n3`. Moreover `d_x = l_x - γ l_x`, `⟨d_x, l_(y⁺)⟩ = -⟨d_y, l_x⟩`, and `d_(x⁺) + d_x` is the sum of the neighbours at the time between.
(3) `frame`: the weights of frame `s` are the `l_y` with `t_y ∈ {s, s+1}`; so the coordinates in frame `s` are the products with these `l_y`, and they determine a vector (`coord_ext`).
(4) `roots`: the map `x ↦ c_0 d_x` is a bijection from the places with `0 ≤ t_x ≤ h + 1` onto the almost positive roots, because the levels of the roots are the frames at these times.
(5) Triangular rule (`tri1`, `tri2`): for `v = ∑ e_z d_z` over a compatible family in a window, the product with `l_a` kills all terms at times before `a` and gives `e_a` if all terms after `a` are `0`; the product with `l_(a⁺)` gives the same from the other side. So the family is linearly independent (`tri`).
(6) `canon`: each vector has a decomposition with positive coefficients in the window of each frame, because the cones of the compatible families cover the space (`canon_ex`). If `v ≥ 0` in frame `s`, a term at the first time of the window or at the last time would give, by (5), a negative coordinate (`canon1`). So the times are between `s` and `s + h - 1`.
(7) `remove`: let `d'` have the coordinates of `d_x` in frame `s`, but `0` at `y₀`. By (3), `d' = d_x - c d_(y₀)` if `t_(y₀) = s`, and `d' = d_x + c d_(y₀ - 2)` if `t_(y₀) = s + 1`, with `c = ⟨d_x, l_(y₀)⟩ ≥ 0`. By (2) the products of `d'` with the `l_y` have a known sign up to the time `x`. So the decomposition of `d'` for a suitable frame has, by the rule (5), all its places in the window that the statement gives.

FIDELITY. This is a support file. It states no printed result of the paper.  The comments in the file give the numbers of the lemmas of the text on places from which the statements were taken.
-/

namespace FANPLACE

open F1 F16 F74

open HXT41 (levIdx)

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The inner product of the printed text, `⟨α, α⟩ = 2` for the roots. -/
noncomputable def ip (M : CoxeterMatrix B) (u v : B →₀ ℝ) : ℝ := 2 * F16.CoxeterMatrix.geometricForm M u v

noncomputable def Fs (χ : Bicolouring cs) (t : ℤ) : W := χ.prod false * HXT190.gT χ t

/-- The Coxeter element `γ = c_0 c_1`. -/
noncomputable def gam (χ : Bicolouring cs) : W := χ.prod false * χ.prod true

/-- A place `x = (t, i)`: the node `i` is in the class `I_t`. -/
def Pl (χ : Bicolouring cs) (x : ℤ × B) : Prop := χ.colour x.2 = decide (x.1 % 2 = 1)

/-- The root `d_x = F_t α_i`. -/
noncomputable def dd (χ : Bicolouring cs) (x : ℤ × B) : B →₀ ℝ := F16.CoxeterSystem.geometricRepresentation cs (Fs χ x.1) (simpleRoot x.2)

/-- The vector `l_x = F_t ω_i`. (`ω` is the dual basis for the form with `⟨α, α⟩ = 1`, so `ω_i / 2` is the printed weight.) -/
noncomputable def ll (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (x : ℤ × B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (Fs χ x.1) ((1 / 2 : ℝ) • ω x.2)

/-- The numbers `Γ_ij = -⟨α_i, α_j⟩` for `i ≠ j` and `Γ_ii = 0`. -/
noncomputable def Gm [DecidableEq B] (M : CoxeterMatrix B) (i j : B) : ℝ := if i = j then 0 else -ip M (simpleRoot i) (simpleRoot j)

/-- `v ≥ 0` in frame `s`: all coordinates `⟨v, F_s ω_i⟩` are `≥ 0`. -/
def Nonneg (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (v : B →₀ ℝ) : Prop :=
  ∀ i, 0 ≤ ip M v (F16.CoxeterSystem.geometricRepresentation cs (Fs χ s) ((1 / 2 : ℝ) • ω i))

/-- `Z` is a set of lifts of pairwise compatible labels, one for each label, in the window `[s, s + h + 1]` of `h + 2` consecutive times. (Different places of
such a window are lifts of different labels, and two labels with lifts `x`, `y`, `0 ≤ t_x - t_y ≤ h + 1`, are compatible if `⟨d_y, l_x⟩ = 0`.) -/
def Fam (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (Z : Finset (ℤ × B)) : Prop :=
  (∀ x ∈ Z, Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order + 1) ∧ ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → y.1 ≤ x.1 → ip M (dd χ y) (ll χ ω x) = 0

end Defs

/-- The notation of the introduction: the recursion of `F_t`, the shift by `h` (with the longest element `w_0` and the permutation `i ↦ i*`), places. -/
def NOTA : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      Fs χ 0 = 1 ∧ (∀ t, Fs χ (t + 1) = Fs χ t * χ.prod (decide (t % 2 = 1))) ∧ (∀ t, Fs χ (t + 2) = gam χ * Fs χ t) ∧
      (∀ t, Fs χ (t + χ.order) = Fs χ t * F16.longest cs Set.univ) ∧ Function.Involutive st ∧
      (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (ω i) = -ω (st i)) ∧
      ∀ (t : ℤ) (i : B), Pl χ (t, i) → Pl χ (t + 2, i) ∧ Pl χ (t + χ.order, st i) ∧ Pl χ (t + χ.order + 2, st i)

/-- Lemma 2.1 (the five parts), for places `x` and `y`; `(t + h, i*)` is `x[1]`, `(t + 2, i)` is `x⁺`, `(t + h + 2, i*)` is the shift of `x`. -/
def LEMN : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ x y : ℤ × B, Pl χ x → Pl χ y →
        ((0 ≤ x.1 - y.1 → x.1 - y.1 ≤ χ.order - 1 → 0 ≤ ip M (dd χ x) (ll χ ω y)) ∧ (x.1 = y.1 → ip M (dd χ x) (ll χ ω y) = if x = y then 1 else 0)) ∧
        ((dd χ (x.1 + χ.order, st x.2) = -dd χ x ∧ ll χ ω (x.1 + χ.order, st x.2) = -ll χ ω x ∧
            dd χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (gam χ) (dd χ x) ∧
            ll χ ω (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x) ∧
            dd χ (x.1 + χ.order + 2, st x.2) = -F16.CoxeterSystem.geometricRepresentation cs (gam χ) (dd χ x) ∧
            ll χ ω (x.1 + χ.order + 2, st x.2) = -F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x)) ∧
          (1 ≤ y.1 - x.1 → y.1 - x.1 ≤ χ.order → ip M (dd χ x) (ll χ ω y) ≤ 0)) ∧
        ((y.1 - x.1 = 1 ∨ x.1 - y.1 = χ.order - 1 ∨ y.1 - x.1 = χ.order + 1) → ip M (dd χ x) (ll χ ω y) = 0) ∧
        (dd χ x = ll χ ω x - ll χ ω (x.1 + 2, x.2) ∧ dd χ x = ll χ ω x - F16.CoxeterSystem.geometricRepresentation cs (gam χ) (ll χ ω x) ∧
          ip M (dd χ x) (ll χ ω y) = -ip M (dd χ y) (ll χ ω (x.1 + 2, x.2)) ∧ (x.1 = y.1 → ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = if x = y then -1 else 0)) ∧
        dd χ (x.1 + 2, x.2) + dd χ x = ∑ j, Gm M x.2 j • dd χ (x.1 + 1, j)

/-- The text after Definition 2.2: the vectors of frame `s` in terms of places, and the positive roots of frame `s`. -/
def FRAME : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ s : ℤ,
      (∀ j, χ.colour j = decide ((s + 1) % 2 = 1) → F16.CoxeterSystem.geometricRepresentation cs (Fs χ s) (simpleRoot j) = -dd χ (s - 1, j) ∧
        F16.CoxeterSystem.geometricRepresentation cs (Fs χ s) ((1 / 2 : ℝ) • ω j) = ll χ ω (s + 1, j)) ∧
      (∀ v, Nonneg χ ω s v ↔ ∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) → 0 ≤ ip M v (ll χ ω y)) ∧
      (∀ v, (∃ b ∈ positiveRoots cs, v = F16.CoxeterSystem.geometricRepresentation cs (Fs χ s) b) ↔ ∃ x, Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1 ∧ v = dd χ x) ∧
      ∀ x y, Pl χ x → Pl χ y → s ≤ x.1 → x.1 ≤ s + χ.order - 1 → s ≤ y.1 → y.1 ≤ s + χ.order - 1 → dd χ x = dd χ y → x = y

/-- Lemma 2.4: `β(x) = c_0 d_x` is a bijection from the places with `0 ≤ t_x ≤ h + 1` onto the almost positive roots, `t_x` is the position (level) of `β(x)`,
`l_x = λ_{β(x)}` (`λ` is linear with `α_i ↦ -ω_i` on the white class and `α_j ↦ ω_j` on the black class), compatibility is the compatibility of the cluster
complex, and `x ↦ x⁺` is the product `Rphi` of the two involutions: `β(x)` goes to `β(x⁺)` if `t_x ≤ h - 1`, and to `β(y)` with the shift of `y` equal to
`x⁺` if `t_x ≥ h`. -/
def ROOTS : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ β : ℤ × B → B →₀ ℝ, (∀ x, β x = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dd χ x)) →
        Set.BijOn β {x | Pl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ χ.order + 1} (aPos cs) ∧
        (∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → (levIdx χ (β x) : ℤ) = x.1 ∧
          (∀ lam : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ), (∀ i, lam (simpleRoot i) = if χ.colour i = false then -((1 / 2 : ℝ) • ω i) else (1 / 2 : ℝ) • ω i) → ll χ ω x = lam (β x)) ∧
          (x.1 ≤ χ.order - 1 → Rphi χ (β x) = β (x.1 + 2, x.2)) ∧
          (χ.order ≤ x.1 → Rphi χ (β x) = β (x.1 - χ.order, st x.2) ∧ (x.1 - χ.order + χ.order + 2, st (st x.2)) = (x.1 + 2, x.2))) ∧
        ∀ x y, Pl χ x → Pl χ y → 0 ≤ y.1 → y.1 ≤ x.1 → x.1 ≤ χ.order + 1 → x ≠ y → (Compat χ (β x) (β y) ↔ ip M (dd χ y) (ll χ ω x) = 0)

/-- Lemma 2.6: the triangular rule for the coefficients of an expansion in a window, and linear independence. -/
def TRI : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (Z : Finset (ℤ × B)), Fam χ ω s Z →
      (∀ (g : ℤ × B → ℝ) (v : B →₀ ℝ), v = ∑ z ∈ Z, g z • dd χ z → ∀ a ∈ Z, ((∀ z ∈ Z, a.1 < z.1 → g z = 0) → g a = ip M v (ll χ ω a)) ∧
        ((∀ z ∈ Z, z.1 < a.1 → g z = 0) → g a = -ip M v (ll χ ω (a.1 + 2, a.2)))) ∧
      LinearIndependent ℝ (fun z : Z => dd χ z) ∧ LinearIndependent ℝ (fun z : Z => ll χ ω z)

/-- Lemma 4.1, with the existence of a canonical decomposition in the window of each frame. -/
def CANON : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (v : B →₀ ℝ),
      (∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • dd χ z) ∧
      ∀ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Fam χ ω (s - 1) Z → (∀ z ∈ Z, 0 < e z) → v = ∑ z ∈ Z, e z • dd χ z → Nonneg χ ω s v →
        (∀ z ∈ Z, s ≤ z.1 ∧ z.1 ≤ s + χ.order - 1) ∧ (Nonneg χ ω (s + 1) v → (∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ s + χ.order - 1) ∧ Fam χ ω s Z)

/-- Lemma 4.12: `d'` has the coordinates of `d_x` in frame `s`, except that the coordinate at the place `y₀` is `0`. -/
def REMOVE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ (s : ℤ) (x y₀ : ℤ × B) (d' : B →₀ ℝ), Pl χ x → Pl χ y₀ → s ≤ x.1 → x.1 ≤ s + χ.order - 1 →
      (∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) → ip M d' (ll χ ω y) = if y = y₀ then 0 else ip M (dd χ x) (ll χ ω y)) →
      (y₀.1 = s → s + 1 ≤ x.1 → ∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), (∀ z ∈ Z, Pl χ z ∧ x.1 ≤ z.1 ∧ z.1 ≤ s + χ.order - 1 ∧ 0 ≤ e z) ∧ d' = ∑ z ∈ Z, e z • dd χ z) ∧
      (y₀.1 = s + 1 → x.1 ≤ s + χ.order - 2 → ∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), (∀ z ∈ Z, Pl χ z ∧ s ≤ z.1 ∧ z.1 ≤ x.1 ∧ 0 ≤ e z) ∧ d' = ∑ z ∈ Z, e z • dd χ z)

def UNIT_FANPLACE : Prop := NOTA ∧ LEMN ∧ FRAME ∧ ROOTS ∧ TRI ∧ CANON ∧ REMOVE

end FANPLACE

namespace FANPLACE

open F1 F16 F74

open HXT41 (levIdx)

open SGINST (rt gal Frm)

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "gf" => F16.CoxeterMatrix.geometricForm M

theorem ip_symm (u v : B →₀ ℝ) : ip M u v = ip M v u := by unfold ip; rw [F16.Glue.geometricForm_comm]

theorem ip_rep (w : W) (u v : B →₀ ℝ) : ip M (ρ w u) (ρ w v) = ip M u v := by unfold ip; rw [F16.Glue.geometricForm_geometricRepresentation]

theorem ip_neg (u v : B →₀ ℝ) : ip M (-u) v = -ip M u v := by unfold ip; rw [map_neg, LinearMap.neg_apply]; ring

theorem ip_neg' (u v : B →₀ ℝ) : ip M u (-v) = -ip M u v := by unfold ip; rw [map_neg]; ring

theorem ip_add (u u' v : B →₀ ℝ) : ip M (u + u') v = ip M u v + ip M u' v := by unfold ip; rw [map_add, LinearMap.add_apply]; ring

theorem ip_sub (u u' v : B →₀ ℝ) : ip M (u - u') v = ip M u v - ip M u' v := by unfold ip; rw [map_sub, LinearMap.sub_apply]; ring

theorem ip_smul (r : ℝ) (u v : B →₀ ℝ) : ip M (r • u) v = r * ip M u v := by unfold ip; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

theorem ip_sum {ι : Type*} (S : Finset ι) (f : ι → B →₀ ℝ) (v : B →₀ ℝ) : ip M (∑ i ∈ S, f i) v = ∑ i ∈ S, ip M (f i) v := by
  unfold ip; rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]

theorem mulA (a b : W) (v : B →₀ ℝ) : ρ (a * b) v = ρ a (ρ b v) := F16.Glue.geometricRepresentation_mul_apply cs a b v

theorem dd_rt (x : ℤ × B) : dd χ x = ρ (χ.prod false) (rt cs χ x.1 x.2) := by unfold dd Fs rt; rw [mulA]

include hω in
theorem ll_xv {x : ℤ × B} (hx : Pl χ x) : ll χ ω x = ρ (χ.prod false) (xv χ (rt cs χ x.1 x.2)) := by
  unfold ll Fs rt
  rw [HXT190.xv_frame cs χ ω hω x.1 x.2 hx, mulA, map_smul]

theorem mem_fr {x : ℤ × B} (hx : Pl χ x) : rt cs χ x.1 x.2 ∈ (gal cs χ hM).Fr x.1 := (SGINST.mem_Frm cs χ).mpr ⟨x.2, hx, rfl⟩

include hω in
theorem ipdl {x y : ℤ × B} (hy : Pl χ y) : ip M (dd χ x) (ll χ ω y) = (gal cs χ hM).B ((gal cs χ hM).X (rt cs χ y.1 y.2)) (rt cs χ x.1 x.2) := by
  rw [dd_rt, ll_xv cs χ hω hy, ip_rep, ip_symm]; rfl

theorem Fs_zero : Fs χ 0 = 1 := by
  have h := HXT190.gT_succ χ 0
  unfold Fs
  rw [show HXT190.gT χ 0 = χ.prod false by
    have h1 : HXT190.gT χ (0 + 1) = 1 := by simp [HXT190.gT]
    rw [h1] at h
    have h2 := HXT190.colour_prod_sq cs χ false
    have h3 : HXT190.gT χ 0 * χ.prod false = 1 := h.symm
    calc HXT190.gT χ 0 = HXT190.gT χ 0 * (χ.prod false * χ.prod false) := by rw [h2, mul_one]
      _ = χ.prod false := by rw [← mul_assoc, h3, one_mul]]
  exact HXT190.colour_prod_sq cs χ false

theorem Fs_succ (t : ℤ) : Fs χ (t + 1) = Fs χ t * χ.prod (decide (t % 2 = 1)) := by unfold Fs; rw [HXT190.gT_succ, mul_assoc]

theorem Fs_two (t : ℤ) : Fs χ (t + 2) = gam χ * Fs χ t := by
  unfold Fs gam; rw [HXT190.gT_add_two]
  simp only [mul_assoc]

include hM in
theorem Fs_h (t : ℤ) : Fs χ (t + χ.order) = Fs χ t * F16.longest cs Set.univ := by
  unfold Fs; rw [HXT190.gallery_order cs χ (F84.Plugs.hST cs hM χ), mul_assoc]

theorem w0sq : F16.longest cs Set.univ * F16.longest cs Set.univ = 1 := (F9.Glue.longest_univ_spec cs).2.2.1

theorem sinj {i j : B} (h : (simpleRoot i : B →₀ ℝ) = simpleRoot j) : i = j := HXT190.simpleRoot_inj h

variable {st : B → B} (hst : ∀ i : B, (F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs (Set.univ : Set B)) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (simpleRoot i : B →₀ ℝ) = (-simpleRoot (st i) : B →₀ ℝ))

include hst in
theorem st_inv : Function.Involutive st := fun i => by
  have h : ρ (F16.longest cs Set.univ) (ρ (F16.longest cs Set.univ) (simpleRoot i)) = simpleRoot i := by
    rw [← mulA, w0sq, F16.Glue.geometricRepresentation_one_apply]
  rw [hst, map_neg, hst, neg_neg] at h
  exact sinj h

include cs hω in
theorem om_ext {u v : B →₀ ℝ} (h : ∀ i, gf (simpleRoot i) u = gf (simpleRoot i) v) : u = v := by
  rw [FANREAL.expand cs hω u, FANREAL.expand cs hω v]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

include hst hω in
theorem st_om (i : B) : ρ (F16.longest cs Set.univ) (ω i) = -ω (st i) := by
  refine om_ext cs hω fun j => ?_
  have e : gf (simpleRoot j) (ρ (F16.longest cs Set.univ) (ω i)) = gf (ρ (F16.longest cs Set.univ) (simpleRoot j)) (ω i) := by
    rw [← F16.Glue.geometricForm_geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot j), ← mulA, w0sq, F16.Glue.geometricRepresentation_one_apply]
  rw [e, hst, map_neg, map_neg, LinearMap.neg_apply, hω, hω]
  have hi := st_inv cs hst
  by_cases h : st j = i
  · rw [ite_eq_left h, ite_eq_left (by rw [← h, hi])]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (by rw [h', hi]))]

include hM hst in
theorem rt_h (t : ℤ) (i : B) : rt cs χ (t + χ.order) (st i) = -rt cs χ t i := by
  unfold rt
  rw [HXT190.gallery_order cs χ (F84.Plugs.hST cs hM χ), mulA, hst, st_inv cs hst, map_neg]

include hM hst in
theorem pl_h {t : ℤ} {i : B} (h : Pl χ (t, i)) : Pl χ (t + χ.order, st i) := by
  have h1 : -rt cs χ t i ∈ HXT190.frameB cs χ (t + χ.order) :=
    (HXT190.frameB_add_order cs χ (F84.Plugs.hST cs hM χ) t _).2 (by rw [neg_neg]; exact ⟨i, h, rfl⟩)
  obtain ⟨j, hj, he⟩ := h1
  have : st i = j := SGINST.rt_inj cs χ _ ((rt_h cs χ hM hst t i).trans he)
  rw [this]; exact hj

include hM hst in
theorem pl_hb {t : ℤ} {i : B} (h : Pl χ (t, i)) : Pl χ (t - χ.order, st i) := by
  have := pl_h cs χ hM hst h
  unfold Pl at this ⊢
  rw [this]; simp only
  rw [show (t + (χ.order : ℤ)) % 2 = (t - χ.order) % 2 by omega]

theorem pl_2 {x : ℤ × B} (h : Pl χ x) : Pl χ (x.1 + 2, x.2) := by
  unfold Pl at h ⊢
  rw [h]; simp only [Int.add_emod_right]

theorem nota : NOTA := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst
  exact ⟨Fs_zero cs χ, Fs_succ cs χ, Fs_two cs χ, Fs_h cs χ hM, st_inv cs hst, st_om cs hω hst,
    fun t i h => ⟨pl_2 cs χ h, pl_h cs χ hM hst h, pl_2 cs χ (pl_h cs χ hM hst h)⟩⟩

theorem dd_2 (x : ℤ × B) : dd χ (x.1 + 2, x.2) = ρ (gam χ) (dd χ x) := by unfold dd; rw [Fs_two, mulA]

theorem ll_2 (x : ℤ × B) : ll χ ω (x.1 + 2, x.2) = ρ (gam χ) (ll χ ω x) := by unfold ll; rw [Fs_two, mulA]

include hM hst in
theorem dd_h (x : ℤ × B) : dd χ (x.1 + χ.order, st x.2) = -dd χ x := by
  unfold dd
  simp only
  rw [Fs_h cs χ hM, mulA, hst, st_inv cs hst, map_neg]

include hM hω hst in
theorem ll_h (x : ℤ × B) : ll χ ω (x.1 + χ.order, st x.2) = -ll χ ω x := by
  unfold ll
  simp only
  rw [Fs_h cs χ hM, mulA, map_smul, st_om cs hω hst, st_inv cs hst, smul_neg, map_neg]

theorem gam_c0 (v : B →₀ ℝ) : ρ (gam χ) (ρ (χ.prod false) v) = ρ (χ.prod false) (ρ (χ.prod true * χ.prod false) v) := by
  unfold gam; rw [← mulA, ← mulA, mul_assoc]

include hM hω in
theorem n4a {x : ℤ × B} (hx : Pl χ x) : dd χ x = ll χ ω x - ρ (gam χ) (ll χ ω x) := by
  rw [dd_rt, ll_xv cs χ hω hx, gam_c0, ← map_sub]
  congr 1
  exact ((gal cs χ hM).X_sub _).symm

include hM hω in
theorem n4b {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) : ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = -ip M (dd χ y) (ll χ ω x) := by
  rw [ipdl cs χ hM hω (pl_2 cs χ hy), ipdl cs χ hM hω hx]
  rw [SGINST.rt_two]
  change (gal cs χ hM).B ((gal cs χ hM).X ((gal cs χ hM).c (rt cs χ y.1 y.2))) _ = _
  rw [(gal cs χ hM).cX, (gal cs χ hM).euler']

theorem place_eq {x y : ℤ × B} (h : x.1 = y.1) (h' : rt cs χ x.1 x.2 = rt cs χ y.1 y.2) : x = y :=
  Prod.ext h (SGINST.rt_inj cs χ x.1 (by rw [h'] ; rw [h]))

include hM hω in
theorem n1 {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : 0 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ χ.order - 1) : 0 ≤ ip M (dd χ x) (ll χ ω y) := by
  rw [ipdl cs χ hM hω hy]
  exact (gal cs χ hM).wt_pos (mem_fr cs χ hM hy) (by omega) (by rw [SGINST.gal_h]; omega) (mem_fr cs χ hM hx)

include hM hω in
theorem n1e {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h : x.1 = y.1) : ip M (dd χ x) (ll χ ω y) = if x = y then 1 else 0 := by
  rw [ipdl cs χ hM hω hy]
  by_cases e : x = y
  · subst e; rw [ite_eq_left rfl]; exact (gal cs χ hM).wt_self (mem_fr cs χ hM hx)
  · rw [ite_eq_right e]
    exact (gal cs χ hM).wt_orth (mem_fr cs χ hM hy) (h ▸ mem_fr cs χ hM hx) (fun h' => e (place_eq cs χ h h'.symm))

include hM hω in
theorem n2 {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : 1 ≤ y.1 - x.1) (h1 : y.1 - x.1 ≤ χ.order + 1) : ip M (dd χ x) (ll χ ω y) ≤ 0 := by
  rw [ipdl cs χ hM hω hy]
  exact (gal cs χ hM).wt_nonpos (mem_fr cs χ hM hy) (by rw [SGINST.gal_h]; omega) (by omega) (mem_fr cs χ hM hx)

include hM hω in
theorem n3 {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h : y.1 - x.1 = 1 ∨ x.1 - y.1 = χ.order - 1 ∨ y.1 - x.1 = χ.order + 1) : ip M (dd χ x) (ll χ ω y) = 0 := by
  rw [ipdl cs χ hM hω hy]
  have a := mem_fr cs χ hM hx
  have b := mem_fr cs χ hM hy
  rcases h with h | h | h
  · exact (gal cs χ hM).wt_adj (t := x.1) (by rw [← h, add_sub_cancel]; exact b) a
  · have h2 : -rt cs χ x.1 x.2 ∈ (gal cs χ hM).Fr (y.1 - 1) := (gal cs χ hM).neg_mem.mp (by rw [SGINST.gal_h, show y.1 - 1 + (χ.order : ℤ) = x.1 by omega]; exact a)
    have := (gal cs χ hM).wt_adj (t := y.1 - 1) (by rw [sub_add_cancel]; exact b) h2
    rw [map_neg] at this; linarith
  · have h2 : -rt cs χ x.1 x.2 ∈ (gal cs χ hM).Fr (y.1 - 1) := by
      rw [show y.1 - 1 = x.1 + ((gal cs χ hM).h : ℤ) by rw [SGINST.gal_h]; omega]
      exact (gal cs χ hM).neg_mem.mpr (by rw [neg_neg]; exact a)
    have := (gal cs χ hM).wt_adj (t := y.1 - 1) (by rw [sub_add_cancel]; exact b) h2
    rw [map_neg] at this; linarith

theorem dd_succ {t : ℤ} {i : B} (h : Pl χ (t, i)) : ρ (Fs χ (t + 1)) (simpleRoot i) = -dd χ (t, i) := by
  unfold dd; rw [Fs_succ, mulA, HXT190.colour_prod_simple cs χ h, map_neg]

theorem n5 {x : ℤ × B} (hx : Pl χ x) : dd χ (x.1 + 2, x.2) + dd χ x = ∑ j, Gm M x.2 j • dd χ (x.1 + 1, j) := by
  have h1 : dd χ (x.1 + 2, x.2) = ρ (Fs χ (x.1 + 1)) (ρ (χ.prod (decide ((x.1 + 1) % 2 = 1))) (simpleRoot x.2)) := by
    unfold dd; rw [← mulA, ← Fs_succ]; simp only [add_assoc]; norm_num
  have h2 : dd χ x = -ρ (Fs χ (x.1 + 1)) (simpleRoot x.2) := by rw [dd_succ cs χ (t := x.1) (i := x.2) hx, neg_neg]
  rw [h1, h2, HXT190.colour_prod_apply, map_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub, map_sum, ← Finset.sum_neg_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne : χ.colour x.2 ≠ decide ((x.1 + 1) % 2 = 1) := by
    have := SGINST.tc_succ x.1
    unfold SGINST.tc at this
    unfold Pl at hx
    rw [this, hx]; cases decide (x.1 % 2 = 1) <;> decide
  unfold dd Gm ip
  by_cases hj : χ.colour j = decide ((x.1 + 1) % 2 = 1)
  · rw [ite_eq_left hj, ite_eq_right (by rintro e; exact hne (by rw [e]; exact hj)), map_smul, neg_smul, F16.Glue.geometricForm_comm]
  · rw [ite_eq_right hj]
    by_cases e : x.2 = j
    · rw [ite_eq_left e, zero_smul]
    · have hc : χ.colour x.2 = χ.colour j := by
        revert hne hj; cases χ.colour x.2 <;> cases χ.colour j <;> cases decide ((x.1 + 1) % 2 = 1) <;> decide
      rw [ite_eq_right e, SGINST.form_same cs χ e hc]; simp

theorem lemN : LEMN := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst x y hx hy
  refine ⟨⟨n1 cs χ hM hω hx hy, n1e cs χ hM hω hx hy⟩, ⟨⟨dd_h cs χ hM hst x, ll_h cs χ hM hω hst x, dd_2 cs χ x, ll_2 cs χ x, ?_, ?_⟩, fun h h' => n2 cs χ hM hω hx hy h (by omega)⟩,
    n3 cs χ hM hω hx hy, ⟨?_, n4a cs χ hM hω hx, ?_, fun h => ?_⟩, n5 cs χ hx⟩
  · rw [← map_neg, ← dd_h cs χ hM hst x]; exact dd_2 cs χ (x.1 + χ.order, st x.2)
  · rw [← map_neg, ← ll_h cs χ hM hω hst x]; exact ll_2 cs χ (x.1 + χ.order, st x.2)
  · rw [ll_2]; exact n4a cs χ hM hω hx
  · rw [n4b cs χ hM hω hy hx, neg_neg]
  · rw [n4b cs χ hM hω hx hy, n1e cs χ hM hω hy hx h.symm]
    by_cases e : x = y
    · rw [ite_eq_left e, ite_eq_left e.symm]
    · rw [ite_eq_right e, ite_eq_right (Ne.symm e), neg_zero]

theorem par (s : ℤ) (j : B) : χ.colour j = decide (s % 2 = 1) ∨ χ.colour j = decide ((s + 1) % 2 = 1) := by
  have := SGINST.tc_succ s
  unfold SGINST.tc at this
  rw [this]; cases χ.colour j <;> cases decide (s % 2 = 1) <;> decide

include hω in
theorem Fw {s : ℤ} {j : B} (h : χ.colour j = decide ((s + 1) % 2 = 1)) : ρ (Fs χ s) ((1 / 2 : ℝ) • ω j) = ll χ ω (s + 1, j) := by
  have hne : χ.colour j ≠ decide (s % 2 = 1) := by
    have := SGINST.tc_succ s
    unfold SGINST.tc at this
    rw [h, this]; cases decide (s % 2 = 1) <;> decide
  unfold ll
  simp only
  rw [Fs_succ, mulA, map_smul (ρ (χ.prod (decide (s % 2 = 1)))), HXT190.colour_prod_weight cs χ ω hω, ite_eq_right hne, sub_zero]

include hω in
theorem nonneg_iff (s : ℤ) (v : B →₀ ℝ) : Nonneg χ ω s v ↔ ∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) → 0 ≤ ip M v (ll χ ω y) := by
  constructor
  · rintro h ⟨t, j⟩ hy (rfl | rfl)
    · exact h j
    · rw [← Fw cs χ hω hy]; exact h j
  · intro h i
    rcases par cs χ s i with hi | hi
    · exact h (s, i) hi (Or.inl rfl)
    · rw [Fw cs χ hω hi]; exact h (s + 1, i) hi (Or.inr rfl)

include hω in
theorem coord_ext (s : ℤ) {u v : B →₀ ℝ} (h : ∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) → ip M u (ll χ ω y) = ip M v (ll χ ω y)) : u = v := by
  have h1 : ∀ i, ip M (u - v) (ρ (Fs χ s) ((1 / 2 : ℝ) • ω i)) = 0 := fun i => by
    rw [ip_sub]
    rcases par cs χ s i with hi | hi
    · have := h (s, i) hi (Or.inl rfl); unfold ll at this; rw [this, sub_self]
    · rw [Fw cs χ hω hi, h (s + 1, i) hi (Or.inr rfl), sub_self]
  have h2 : ∀ z, gf (u - v) (ρ (Fs χ s) z) = 0 := fun z => by
    rw [FANREAL.expand cs hω z, map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := h1 i
    unfold ip at this
    rw [map_smul, map_smul, smul_eq_mul] at this
    rw [map_smul, map_smul, smul_eq_mul, show gf (u - v) (ρ (Fs χ s) (ω i)) = 0 by linarith, mul_zero]
  by_contra hne
  have h3 := h2 (ρ (Fs χ s)⁻¹ (u - v))
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at h3
  exact (F16.Glue.geometricForm_pos cs (u - v) (sub_ne_zero.2 hne)).ne' h3

include hM in
theorem dd_inj {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h : (x.1 - y.1) < 2 * χ.order) (h' : -(2 * (χ.order : ℤ)) < x.1 - y.1) (e : dd χ x = dd χ y) : x = y := by
  rw [dd_rt, dd_rt] at e
  have e1 := F16.Glue.geometricRepresentation_apply_injective cs _ e
  have e2 := HXT190.frameB_time_unique cs χ (F84.Plugs.hST cs hM χ) (t := x.1) (t' := y.1) (v := rt cs χ x.1 x.2) ⟨x.2, hx, rfl⟩ ⟨y.2, hy, e1⟩
  have e3 : x.1 = y.1 := by
    obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero e2
    have hpos : (0 : ℤ) < 2 * χ.order := by omega
    have c1 : c < 1 := by nlinarith
    have c2 : -1 < c := by nlinarith
    obtain rfl : c = 0 := by omega
    rw [mul_zero] at hc; omega
  exact place_eq cs χ e3 e1

theorem frame : FRAME := by
  intro B W _ _ M _ _ cs hM χ ω hω s
  refine ⟨fun j hj => ⟨?_, Fw cs χ hω hj⟩, nonneg_iff cs χ hω s, fun v => ?_, fun x y hx hy h1 h2 h3 h4 e => dd_inj cs χ hM hx hy (by omega) (by omega) e⟩
  · have := dd_succ cs χ (t := s - 1) (i := j) (by unfold Pl; rw [hj]; simp only; congr 1; rw [eq_iff_iff]; omega)
    rwa [sub_add_cancel] at this
  · have hP := HXT190.posSys_eq_frames cs χ (F84.Plugs.hST cs hM χ) s
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨j, hj, i, hi, he⟩ := (hP _).1 ⟨b, hb, rfl⟩
      refine ⟨(s + j, i), hi, by simp, by simp; omega, ?_⟩
      unfold Fs; rw [mulA, he, dd_rt]; rfl
    · rintro ⟨x, hx, h1, h2, rfl⟩
      obtain ⟨b, hb, he⟩ := (hP (rt cs χ x.1 x.2)).2 ⟨(x.1 - s).toNat, by omega, by
        rw [show s + ((x.1 - s).toNat : ℤ) = x.1 by omega]; exact ⟨x.2, hx, rfl⟩⟩
      exact ⟨b, hb, by rw [dd_rt, ← he]; unfold Fs; rw [mulA]⟩

theorem c0c0 (v : B →₀ ℝ) : ρ (χ.prod false) (ρ (χ.prod false) v) = v := by
  rw [← mulA, HXT190.colour_prod_sq, F16.Glue.geometricRepresentation_one_apply]

include hM hω in
theorem lam_l {x : ℤ × B} (hx : Pl χ x) (lam : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ))
    (hl : ∀ i, lam (simpleRoot i) = if χ.colour i = false then -((1 / 2 : ℝ) • ω i) else (1 / 2 : ℝ) • ω i) : ll χ ω x = lam (ρ (χ.prod false) (dd χ x)) := by
  have key : ∀ v, lam (ρ (χ.prod false) v - ρ (χ.prod true) v) = v := by
    intro v
    conv_lhs => rw [FANREAL.expand cs hω v]
    conv_rhs => rw [FANREAL.expand cs hω v]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, ← smul_sub, map_smul, HXT190.colour_prod_weight cs χ ω hω, HXT190.colour_prod_weight cs χ ω hω]
    congr 1
    have := hl i
    cases hc : χ.colour i
    · rw [hc] at this
      simp only [ite_true, Bool.false_eq_true, ite_false, sub_zero] at this ⊢
      rw [sub_sub_cancel_left, map_neg, map_smul, this]; module
    · rw [hc] at this
      simp only [ite_true, Bool.true_eq_false, ite_false, sub_zero] at this ⊢
      rw [sub_sub_cancel, map_smul, this]; module
  rw [n4a cs χ hM hω hx, map_sub, show gam χ = χ.prod false * χ.prod true from rfl, mulA, c0c0, key]

include hM in
theorem lev_place {x : ℤ × B} (hx : Pl χ x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ χ.order + 1) : rt cs χ x.1 x.2 ∈ lev χ x.1.toNat := by
  rw [HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ (by omega), Int.toNat_of_nonneg h0]; exact ⟨x.2, hx, rfl⟩

theorem roots : ROOTS := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst β hβ
  have hb : ∀ x, β x = rt cs χ x.1 x.2 := fun x => by rw [hβ, dd_rt, c0c0]
  have hL := F44.OptApi.levelsL1_at cs hM χ
  have hC1 := F49.C1Api.compat_c1 cs χ
  have hap : ∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → β x ∈ aPos cs := fun x hx h0 h1 => by
    rw [hb]; exact hL.1 _ (by omega) (lev_place cs χ hM hx h0 h1)
  have hlev : ∀ x, Pl χ x → 0 ≤ x.1 → x.1 ≤ χ.order + 1 → (levIdx χ (β x) : ℤ) = x.1 := fun x hx h0 h1 => by
    have : levIdx χ (rt cs χ x.1 x.2) = x.1.toNat := HXT41.levIdx_eq cs hM χ (by omega) (lev_place cs χ hM hx h0 h1)
    rw [hb, this]; omega
  refine ⟨⟨fun x hx => hap x hx.1 hx.2.1 hx.2.2, fun x hx y hy e => ?_, fun b hb' => ?_⟩, fun x hx h0 h1 => ⟨hlev x hx h0 h1, fun lam hl => ?_, fun h2 => ?_, fun h2 => ⟨?_, ?_⟩⟩,
    fun x y hx hy h0 hyx h1 hne => ?_⟩
  · have h1 := hlev x hx.1 hx.2.1 hx.2.2
    rw [e, hlev y hy.1 hy.2.1 hy.2.2] at h1
    rw [hb, hb] at e
    exact place_eq cs χ h1.symm e
  · obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cs hM χ hb'
    rw [HXT190.lev_eq_frameB cs χ (F84.Plugs.hST cs hM χ) _ h1] at h2
    obtain ⟨i, hi, he⟩ := h2
    exact ⟨(levIdx χ b, i), ⟨hi, by simp, by simp only; omega⟩, by rw [hb]; exact he.symm⟩
  · rw [hβ]; exact lam_l cs χ hM hω hx lam hl
  · rw [hb, hb, F48.Levels.Rphi_eq_of_mem_lev cs χ hL (i := x.1.toNat) (by omega) (lev_place cs χ hM hx h0 h1)]
    exact (SGINST.rt_two cs χ x.1 x.2).symm
  · have e1 : β (x.1 - χ.order, st x.2) = -β x := by
      have := rt_h cs χ hM hst (x.1 - χ.order) (st x.2)
      rw [sub_add_cancel, st_inv cs hst] at this
      rw [hb, hb, this, neg_neg]
    rw [e1, hb]
    have hm := lev_place cs χ hM hx h0 h1
    have ht := F44.top_levels cs χ hL
    rcases (show x.1.toNat = χ.order ∨ x.1.toNat = χ.order + 1 by omega) with e | e
    · rw [e, ht.1] at hm
      obtain ⟨i, hi, he⟩ := hm
      rw [he]; exact F49.C1Api.rphi_white χ i hi
    · rw [e, ht.2] at hm
      obtain ⟨i, hi, he⟩ := hm
      rw [he, F48.EdgeAux.Rphi_neg_simpleRoot_of_black cs χ hi, neg_neg]
  · rw [st_inv cs hst]; simp
  · rw [hC1.1 _ (hap x hx (by omega) h1) _ (hap y hy h0 (by omega)), hb, hb,
      F48.EdgeAux.compat_iff_form cs χ hL hC1 (p := y.1.toNat) (q := x.1.toNat) (by omega) (by omega) (lev_place cs χ hM hy h0 (by omega)) (lev_place cs χ hM hx (by omega) h1),
      ipdl cs χ hM hω hx]
    rw [SGINST.gal_B, SGINST.gal_X]
    exact ⟨fun h => by rw [h, mul_zero], fun h => by linarith⟩

include hM hω in
theorem tri1 {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) (g : ℤ × B → ℝ) {v : B →₀ ℝ} (hv : v = ∑ z ∈ Z, g z • dd χ z) {a : ℤ × B} (ha : a ∈ Z)
    (h : ∀ z ∈ Z, a.1 < z.1 → g z = 0) : g a = ip M v (ll χ ω a) := by
  rw [hv, ip_sum, Finset.sum_eq_single a]
  · rw [ip_smul, n1e cs χ hM hω (hZ.1 a ha).1 (hZ.1 a ha).1 rfl, ite_eq_left rfl, mul_one]
  · intro z hz hne
    rw [ip_smul]
    by_cases h' : a.1 < z.1
    · rw [h z hz h', zero_mul]
    · rw [hZ.2 a ha z hz (Ne.symm hne) (by omega), mul_zero]
  · exact fun h' => absurd ha h'

include hM hω in
theorem tri2 {s : ℤ} {Z : Finset (ℤ × B)} (hZ : Fam χ ω s Z) (g : ℤ × B → ℝ) {v : B →₀ ℝ} (hv : v = ∑ z ∈ Z, g z • dd χ z) {a : ℤ × B} (ha : a ∈ Z)
    (h : ∀ z ∈ Z, z.1 < a.1 → g z = 0) : g a = -ip M v (ll χ ω (a.1 + 2, a.2)) := by
  rw [hv, ip_sum, Finset.sum_eq_single a]
  · rw [ip_smul, n4b cs χ hM hω (hZ.1 a ha).1 (hZ.1 a ha).1, n1e cs χ hM hω (hZ.1 a ha).1 (hZ.1 a ha).1 rfl, ite_eq_left rfl]; ring
  · intro z hz hne
    rw [ip_smul, n4b cs χ hM hω (hZ.1 z hz).1 (hZ.1 a ha).1]
    by_cases h' : z.1 < a.1
    · rw [h z hz h', zero_mul]
    · rw [hZ.2 z hz a ha hne (by omega), neg_zero, mul_zero]
  · exact fun h' => absurd ha h'

theorem tri : TRI := by
  intro B W _ _ M _ _ cs hM χ ω hω s Z hZ
  have hli : LinearIndependent ℝ (fun z : Z => dd χ (z : ℤ × B)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    let G : ℤ × B → ℝ := fun z => if h : z ∈ Z then g ⟨z, h⟩ else 0
    have hG : ∀ z : Z, G z = g z := fun z => by simp [G]
    have h0 : (0 : B →₀ ℝ) = ∑ z ∈ Z, G z • dd χ z := by
      rw [← hg, ← Finset.sum_coe_sort Z]
      exact Finset.sum_congr rfl fun z _ => by rw [hG]
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Z.filter fun z => G z ≠ 0) (fun z => z.1) ⟨i0, Finset.mem_filter.2 ⟨i0.2, by rw [hG]; exact hi0⟩⟩
    rw [Finset.mem_filter] at ha
    have := tri1 cs χ hM hω hZ G h0 ha.1 (fun z hz hlt => by
      by_contra hn
      exact absurd (hmax z (Finset.mem_filter.2 ⟨hz, hn⟩)) (not_le.2 hlt))
    apply ha.2
    rw [this]; unfold ip; simp
  refine ⟨fun g v hv a ha => ⟨tri1 cs χ hM hω hZ g hv ha, tri2 cs χ hM hω hZ g hv ha⟩, hli, ?_⟩
  have e : ((LinearMap.id - F16.CoxeterSystem.geometricRepresentation cs (gam χ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) ∘ fun z : Z => ll χ ω (z : ℤ × B)) = fun z : Z => dd χ (z : ℤ × B) :=
    funext fun z => (n4a cs χ hM hω (hZ.1 z z.2).1).symm
  exact LinearIndependent.of_comp _ (e ▸ hli)

include hM hω in
theorem canon_ex (s : ℤ) (v : B →₀ ℝ) : ∃ (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ), Fam χ ω (s - 1) Z ∧ (∀ z ∈ Z, 0 < e z) ∧ v = ∑ z ∈ Z, e z • dd χ z := by
  classical
  obtain ⟨T, hT, k, hk, he⟩ := SGINST.cov cs χ hM (s - 1) (ρ (χ.prod false) v)
  let e : ℤ × B → ℝ := fun x => k (x.1 - (s - 1)).toNat (rt cs χ x.1 x.2)
  let Z : Finset (ℤ × B) := ((Finset.Icc (s - 1) (s + χ.order)) ×ˢ Finset.univ).filter fun x => Pl χ x ∧ rt cs χ x.1 x.2 ∈ T x.1 ∧ 0 < e x
  have mZ : ∀ x, x ∈ Z ↔ (s - 1 ≤ x.1 ∧ x.1 ≤ s + χ.order) ∧ Pl χ x ∧ rt cs χ x.1 x.2 ∈ T x.1 ∧ 0 < e x := fun x => by simp [Z]
  refine ⟨Z, e, ⟨fun x hx => ?_, fun x hx y hy hne hyx => ?_⟩, fun z hz => ((mZ z).1 hz).2.2.2, ?_⟩
  · have := (mZ x).1 hx
    exact ⟨this.2.1, this.1.1, by omega⟩
  · have hx' := (mZ x).1 hx
    have hy' := (mZ y).1 hy
    rcases lt_or_eq_of_le hyx with h | h
    · rw [ipdl cs χ hM hω hx'.2.1]
      exact hT.van y.1 x.1 _ _ hy'.2.2.1 hx'.2.2.1 h (by rw [SGINST.gal_h]; omega)
    · rw [n1e cs χ hM hω hy'.2.1 hx'.2.1 h, ite_eq_right (Ne.symm hne)]
  · have h1 : v = ρ (χ.prod false) (ρ (χ.prod false) v) := (c0c0 cs χ v).symm
    rw [h1, he, map_sum]
    simp only [map_sum, map_smul]
    rw [Finset.sum_sigma']
    symm
    have hsub : ∑ x ∈ (Finset.range ((gal cs χ hM).h + 2)).sigma (fun n => T (s - 1 + n)), k x.1 x.2 • ρ (χ.prod false) x.2 =
        ∑ x ∈ ((Finset.range ((gal cs χ hM).h + 2)).sigma (fun n => T (s - 1 + n))).filter (fun x => 0 < k x.1 x.2), k x.1 x.2 • ρ (χ.prod false) x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => ?_
      have : k x.1 x.2 = 0 := le_antisymm (not_lt.1 fun h => hn (Finset.mem_filter.2 ⟨hx, h⟩)) (hk _ _)
      rw [this, zero_smul]
    rw [hsub]
    refine Finset.sum_bij (fun x _ => (⟨(x.1 - (s - 1)).toNat, rt cs χ x.1 x.2⟩ : (_ : ℕ) × (B →₀ ℝ))) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun y hy => ?_) (fun x hx => ?_)
    · have hx' := (mZ x).1 hx
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SGINST.gal_h]
      refine ⟨⟨by simp only; omega, ?_⟩, hx'.2.2.2⟩
      simp only
      rw [show s - 1 + ((x.1 - (s - 1)).toNat : ℤ) = x.1 by omega]; exact hx'.2.2.1
    · have hx' := (mZ x).1 hx
      have hy' := (mZ y).1 hy
      rw [Sigma.mk.injEq] at h
      exact place_eq cs χ (by omega) (eq_of_heq h.2)
    · obtain ⟨n, a⟩ := y
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, SGINST.gal_h] at hy
      obtain ⟨⟨hn, ha⟩, hpos⟩ := hy
      simp only at hn ha hpos
      obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hT.sub _ ha)
      have e1 : (s - 1 + (n : ℤ) - (s - 1)).toNat = n := by omega
      refine ⟨(s - 1 + n, i), (mZ _).2 ⟨⟨by simp only; omega, by simp only; omega⟩, hi, ha, by simp only [e, e1]; exact hpos⟩, by simp only [e1]⟩
    · simp only [e]; rw [dd_rt]

include hst hM hω in
theorem ll_back (z : ℤ × B) : ll χ ω z = -ll χ ω (z.1 - χ.order, st z.2) := by
  have := ll_h cs χ hM hω hst (z.1 - χ.order, st z.2)
  simp only [sub_add_cancel] at this
  rwa [st_inv cs hst] at this

theorem ex_st : ∃ st : B → B, ∀ i : B, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by
  have h := (F26.Glue.longest_roots_univ cs).2
  choose st hst using h
  exact ⟨st, hst⟩

include hM hω in
theorem canon1 {s : ℤ} {v : B →₀ ℝ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Fam χ ω (s - 1) Z) (he : ∀ z ∈ Z, 0 < e z) (hv : v = ∑ z ∈ Z, e z • dd χ z)
    (h0 : Nonneg χ ω s v) : ∀ z ∈ Z, s ≤ z.1 ∧ z.1 ≤ s + χ.order - 1 := by
  obtain ⟨st, hst⟩ := ex_st cs
  rw [nonneg_iff cs χ hω] at h0
  intro z hz
  obtain ⟨hp, h1, h2⟩ := hZ.1 z hz
  constructor
  · by_contra hn
    have a := tri2 cs χ hM hω hZ e hv hz (fun z' hz' hl => by have := (hZ.1 z' hz').2.1; omega)
    have b := h0 (z.1 + 2, z.2) (pl_2 cs χ hp) (Or.inr (by simp only; omega))
    have := he z hz
    linarith
  · by_contra hn
    have a := tri1 cs χ hM hω hZ e hv hz (fun z' hz' hl => by have := (hZ.1 z' hz').2.2; omega)
    have b := h0 (z.1 - χ.order, st z.2) (pl_hb cs χ hM hst hp) (Or.inl (by simp only; omega))
    rw [ll_back cs χ hM hω hst, ip_neg'] at a
    have := he z hz
    linarith

theorem canon : CANON := by
  intro B W _ _ M _ _ cs hM χ ω hω s v
  refine ⟨canon_ex cs χ hM hω s v, fun Z e hZ he hv h0 => ?_⟩
  have h1 := canon1 cs χ hM hω hZ he hv h0
  refine ⟨h1, fun h2 => ?_⟩
  rw [nonneg_iff cs χ hω] at h2
  have h3 : ∀ z ∈ Z, s + 1 ≤ z.1 ∧ z.1 ≤ s + χ.order - 1 := by
    intro z hz
    refine ⟨?_, (h1 z hz).2⟩
    by_contra hn
    have hz1 : z.1 = s := by have := (h1 z hz).1; omega
    have a := tri2 cs χ hM hω hZ e hv hz (fun z' hz' hl => by have := (h1 z' hz').1; omega)
    have b := h2 (z.1 + 2, z.2) (pl_2 cs χ (hZ.1 z hz).1) (Or.inr (by simp only; omega))
    have := he z hz
    linarith
  exact ⟨h3, fun z hz => ⟨(hZ.1 z hz).1, by have := h3 z hz; omega, by have := h3 z hz; omega⟩, hZ.2⟩

theorem remove : REMOVE := by
  intro B W _ _ M _ _ cs hM χ ω hω s x y₀ d' hx hy₀ hs hs' hd
  obtain ⟨st, hst⟩ := ex_st cs
  constructor
  · intro hy hx1
    have hc : 0 ≤ ip M (dd χ x) (ll χ ω y₀) := n1 cs χ hM hω hx hy₀ (by omega) (by omega)
    have hd' : d' = dd χ x - ip M (dd χ x) (ll χ ω y₀) • dd χ y₀ := by
      refine coord_ext cs χ hω s fun y hp h => ?_
      rw [hd y hp h, ip_sub, ip_smul]
      rcases h with h | h
      · rw [n1e cs χ hM hω hy₀ hp (by omega)]
        by_cases e : y = y₀
        · subst e; simp
        · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; ring
      · rw [n3 cs χ hM hω hy₀ hp (Or.inl (by omega)), ite_eq_right (by rintro rfl; omega)]; ring
    have claim : ∀ y, Pl χ y → s ≤ y.1 → y.1 ≤ x.1 + 1 → 0 ≤ ip M d' (ll χ ω y) := by
      intro y hp h1 h2
      have hxy : 0 ≤ ip M (dd χ x) (ll χ ω y) := by
        rcases (show y.1 ≤ x.1 ∨ y.1 - x.1 = 1 by omega) with h | h
        · exact n1 cs χ hM hω hx hp (by omega) (by omega)
        · exact (n3 cs χ hM hω hx hp (Or.inl h)).ge
      rcases (show y.1 = s ∨ s + 1 ≤ y.1 by omega) with h | h
      · rw [hd y hp (Or.inl h)]; split_ifs
        · exact le_rfl
        · exact hxy
      · rw [hd', ip_sub, ip_smul]
        have := n2 cs χ hM hω hy₀ hp (by omega) (by omega)
        nlinarith [mul_nonneg hc (neg_nonneg.2 this)]
    obtain ⟨Z, e, hZ, he, hv⟩ := canon_ex cs χ hM hω x.1 d'
    have h1 := canon1 cs χ hM hω hZ he hv ((nonneg_iff cs χ hω _ _).2 fun y hp h => claim y hp (by omega) (by omega))
    refine ⟨Z, e, fun z hz => ⟨(hZ.1 z hz).1, (h1 z hz).1, ?_, (he z hz).le⟩, hv⟩
    by_contra hn
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image Z (fun z => z.1) ⟨z, hz⟩
    have hmz := hmax z hz
    have a := tri1 cs χ hM hω hZ e hv hm (fun z' hz' hl => absurd (hmax z' hz') (not_le.2 hl))
    have hm1 := h1 m hm
    have b := claim (m.1 - χ.order, st m.2) (pl_hb cs χ hM hst (hZ.1 m hm).1) (by simp only at hmz ⊢; omega) (by simp only; omega)
    rw [ll_back cs χ hM hω hst, ip_neg'] at a
    have := he m hm
    linarith
  · intro hy hx1
    have hc : 0 ≤ ip M (dd χ x) (ll χ ω y₀) := by
      rcases (show s + 1 ≤ x.1 ∨ y₀.1 - x.1 = 1 by omega) with h | h
      · exact n1 cs χ hM hω hx hy₀ (by omega) (by omega)
      · exact (n3 cs χ hM hω hx hy₀ (Or.inl h)).ge
    have back : ∀ {y : ℤ × B}, Pl χ y → Pl χ (y.1 - 2, y.2) := fun {y} h => by
      unfold Pl at h ⊢; rw [h]; simp only; rw [show (y.1 - 2) % 2 = y.1 % 2 by omega]
    have hy1 := back hy₀
    set y₁ : ℤ × B := (y₀.1 - 2, y₀.2) with hy1d
    have hd' : d' = dd χ x + ip M (dd χ x) (ll χ ω y₀) • dd χ y₁ := by
      refine coord_ext cs χ hω s fun y hp h => ?_
      rw [hd y hp h, ip_add, ip_smul]
      rcases h with h | h
      · rw [n3 cs χ hM hω hy1 hp (Or.inl (by simp only [hy1d]; omega)), ite_eq_right (by rintro rfl; omega)]; ring
      · have e1 : y = ((y.1 - 2, y.2).1 + 2, (y.1 - 2, y.2).2) := by simp
        have e2 : ip M (dd χ y₁) (ll χ ω y) = -(if ((y.1 - 2, y.2) : ℤ × B) = y₁ then 1 else 0) := by
          conv_lhs => rw [e1]
          rw [n4b cs χ hM hω hy1 (back hp), n1e cs χ hM hω (back hp) hy1 (by simp only [hy1d]; omega)]
        rw [e2]
        by_cases e : y = y₀
        · subst e; rw [ite_eq_left rfl, ite_eq_left hy1d.symm]; ring
        · rw [ite_eq_right e, ite_eq_right]
          · ring
          · intro h'
            rw [hy1d, Prod.mk.injEq] at h'
            exact e (Prod.ext (by omega) h'.2)
    have claim : ∀ y, Pl χ y → x.1 - χ.order + 1 ≤ y.1 → y.1 ≤ s + 1 → 0 ≤ ip M d' (ll χ ω y) := by
      intro y hp h1 h2
      have hxy : 0 ≤ ip M (dd χ x) (ll χ ω y) := by
        rcases (show y.1 ≤ x.1 ∨ y.1 - x.1 = 1 by omega) with h | h
        · exact n1 cs χ hM hω hx hp (by omega) (by omega)
        · exact (n3 cs χ hM hω hx hp (Or.inl h)).ge
      rcases (show (y.1 = s ∨ y.1 = s + 1) ∨ y.1 ≤ s - 1 by omega) with h | h
      · rw [hd y hp h]; split_ifs
        · exact le_rfl
        · exact hxy
      · rw [hd', ip_add, ip_smul]
        have := n1 cs χ hM hω hy1 hp (by simp only [hy1d]; omega) (by simp only [hy1d]; omega)
        positivity
    obtain ⟨Z, e, hZ, he, hv⟩ := canon_ex cs χ hM hω (x.1 - χ.order + 1) d'
    have h1 := canon1 cs χ hM hω hZ he hv ((nonneg_iff cs χ hω _ _).2 fun y hp h => claim y hp (by omega) (by omega))
    refine ⟨Z, e, fun z hz => ⟨(hZ.1 z hz).1, ?_, by have := (h1 z hz).2; omega, (he z hz).le⟩, hv⟩
    by_contra hn
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image Z (fun z => z.1) ⟨z, hz⟩
    have hmz := hmin z hz
    have a := tri2 cs χ hM hω hZ e hv hm (fun z' hz' hl => absurd (hmin z' hz') (not_le.2 hl))
    have hm1 := h1 m hm
    have b := claim (m.1 + 2, m.2) (pl_2 cs χ (hZ.1 m hm).1) (by simp only; omega) (by simp only at hmz ⊢; omega)
    have := he m hm
    linarith

theorem unitProof_FANPLACE : UNIT_FANPLACE := ⟨nota, lemN, frame, roots, tri, canon, remove⟩

end FANPLACE
