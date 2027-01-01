/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.MilnorBase.RootSystem.FormBBridge
public import Library.ParkingComplex.Step26.Glue
public import Library.ParkingComplex.Step44.OptApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step60.Main
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

/-!
# The sign of a dual root during one turn of the window

HAND PROOF. Let `C` be a cluster, `a ∈ C`, and let `b` be the exchange partner of `a`: `b ∉ C` and `(C ∖ {a}) ∪ {b}` is a cluster. Let `ρ_a(θ)` be the
dual root of `a` for the threshold `θ`.
(1) `a` and `b` are not compatible, but roots of equal or neighbouring levels, and of the levels `0` and `h + 1`, are compatible; so the levels of `a`
and `b` differ by at least `2` and at most `h` (`partner_level_gap`). (2) At `θ` equal to the level of `b`, `ρ_a(θ) = ± b`
(`dual_partner_up_to_sign`): both vectors are orthogonal, in the sense of the relation `(w_e, x_v) = 0`, to the window vectors of `C ∖ {a}`, which
leaves one line, and both are roots.
(3) If `θ` is not the level of `b`, no root outside `C` in the frame of time `θ` is `± ρ_a(θ)` (`clock_exclusion`). Such a root would be compatible
with `C ∖ {a}`, so it would be a second exchange partner of `a`; there is only one (`partner_unique`).
(4) Clock lemma (`clock_lemma`): for each `θ`, `ρ_a(θ)` is in `Φ(θ+1)` if `b` was met more recently than `a`, and `-ρ_a(θ)` is in `Φ(θ+1)` if `a` was
met more recently. At the level of `a` the dual root is `a`, which has just changed its sign. Go down one step in `θ`: the dual root changes by the
reflections in the roots of `C` of that level, and by (3) no other root of the frame is involved, so the sign with respect to `Φ` is kept
(`positive_step`, `clock_step`). At the level of `b` the sign and the order of `a` and `b` change together. The step from `0` to `h + 1` is the same
with the map `-c` (`clock_wrap`). So the statement goes once around (`clock_all`). (5) At the level of `b` the sign in (2) is `-` (`clock_sign`).

FIDELITY. This is a support file. It states no printed result of the paper. The compatibility criterion, the facts on frames and on dual roots, and
the facts on levels are explicit hypotheses. The steps of the turn are by cases on the levels of `a` and `b`.
-/

namespace HXT192

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

end Witness

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

end Chain

section Window

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def winLift [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) :
    B →₀ ℝ :=
  if levIdx χ a ≤ θ then a
  else -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) a

noncomputable def elapsed [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (θ : ℕ) (a : B →₀ ℝ) : ℤ :=
  (θ : ℤ) - (if levIdx χ a ≤ θ then (levIdx χ a : ℤ) else (levIdx χ a : ℤ) - ((χ.order : ℤ) + 2))

end Window

section DualRoot

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def levRange [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun l => decide (i < l ∧ l ≤ j))).map (F48.levProd χ C)).prod

/-- (`ρ_a^(θ) = s_(w_n) ⋯ s_(w_(p+1)) w_p`, level form of 2.2).  THE DUAL ROOT of `a ∈ C` in the window
`θ`: for `k_a ≤ θ` (`a` in the window, time `k_a`) the later lifts are the roots of `C` of levels `k_a < l ≤ θ`:
`ρ = U_> a`; for `k_a > θ` (`a` lifted to `-c⁻¹ a`, time `k_a - (h+2)`) the later lifts are `-c⁻¹ e`, `k_e > k_a`, then
all of `U(θ)`: `ρ = U(θ) c⁻¹ Λ_> c (-c⁻¹ a) = -U(θ) c⁻¹ Λ_> a`. -/
noncomputable def dualRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ)
    (a : B →₀ ℝ) : B →₀ ℝ :=
  if levIdx χ a ≤ θ then CoxeterSystem.geometricRepresentation cs (levRange χ C (levIdx χ a) θ) a
  else -CoxeterSystem.geometricRepresentation cs
    (chainU χ C θ * (χ.prod true * χ.prod false)⁻¹ * levRange χ C (levIdx χ a) (χ.order + 1)) a

def LevOrth [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ l : ℕ, l ≤ χ.order + 1 → ∀ e ∈ lev χ l, ∀ f ∈ lev χ l, e ≠ f → F16.CoxeterMatrix.geometricForm M e f = 0

def LevPart [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ {a : B →₀ ℝ} (_ha : a ∈ aPos cs), levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a)) ∧
    ∀ {a : B →₀ ℝ} {p : ℕ} (_hp : p ≤ χ.order + 1) (_ha : a ∈ lev χ p), levIdx χ a = p

def ClusterFactor [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → F48.jvProd χ C = χ.prod true * χ.prod false

end DualRoot

section Gallery

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`g_t`, `t ∈ ℤ`): `g_(2m+1) = c^m`, `g_(2m+2) = c^m t-` (`c = t- t+ = χ.prod true * χ.prod false`,
`t- = c_b = χ.prod true`, `t+ = c_w = χ.prod false`): `g_1 = 1`, `g_2 = t-`, `g_0 = t+`, `g_(t+1) = g_t τ_t`
(`gT_succ`), `g_(t+2) = c g_t` (`gT_add_two`), and on `ℕ` it is `gLev` (`gT_natCast`).  `/`, `%` on `ℤ` are
Lean's Euclidean ones (`(-1) / 2 = -1`, `(-1) % 2 = 1`). -/
noncomputable def gT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : W :=
  (χ.prod true * χ.prod false) ^ ((t - 1) / 2) * (if t % 2 = 0 then χ.prod true else 1)

/-- (`B~_t = g_t {α_v : v ∈ I(t)}`; `I(t) = I-` (black, `true`) for odd `t`, `I+` (white, `false`) for even
`t`).  THE FRAME OF TIME `t`: the vectors of the lifted roots of time `t` (for `0 ≤ t ≤ h + 1` the level `t`:
`lev_eq_frameB`; the deck shift `(t, v) ↦ (t + h + 2, -c v)`: `frameB_deck`). -/
noncomputable def frameB [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  {v | ∃ i, χ.colour i = decide (t % 2 = 1) ∧
    v = CoxeterSystem.geometricRepresentation cs (gT χ t) (simpleRoot i)}

/-- (`Φ(t) = g_t Φ⁺`; `Ψ_s = Φ(s + 1)`, the roots of the `h` times after `s`).  THE POSITIVE SYSTEM OF
TIME `t`. -/
noncomputable def posSys [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (t : ℤ) : Set (B →₀ ℝ) :=
  CoxeterSystem.geometricRepresentation cs (gT χ t) '' positiveRoots cs

noncomputable def reflProd (cs : CoxeterSystem M W) (S : Finset (B →₀ ℝ)) : W :=
  (S.toList.map (rootRefl cs)).prod

end Gallery

section Inputs3

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- NAMED HYPOTHESIS, EULER COMPATIBILITY (it follows from FZ's axioms):
for almost positive roots `a`, `b` with `k_a > k_b`, `a ∥ b ⟺ ω(b, a) = B(b, x_a) = 0`.  (Its `⟸` is used here.) -/
def EulerCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a ∈ aPos cs, ∀ b ∈ aPos cs, levIdx χ b < levIdx χ a →
    (Compat χ a b ↔ F16.CoxeterMatrix.geometricForm M b (xv χ a) = 0)

def LevBelt [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ {a b : B →₀ ℝ} {p q : ℕ} (_hp : p ≤ χ.order + 1) (_hqp : q ≤ p) (_hpq : p ≤ q + 1)
    (_ha : a ∈ lev χ p) (_hb : b ∈ lev χ q) (_hab : a ≠ b), Compat χ a b

/-- NAMED HYPOTHESIS AT THE WRAP (levels differing by `1` modulo `h + 2`): a root of level `h + 1` and a
root of level `0` are compatible (`R` maps them to levels `1` and `2`). -/
def LevBeltWrap [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ a b : B →₀ ℝ, a ∈ lev χ (χ.order + 1) → b ∈ lev χ 0 → Compat χ a b

def FRFacts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (t : ℤ) (v : B →₀ ℝ),
    v ∈ posSys cs χ (t + 1) ↔ (v ∈ posSys cs χ t ∧ v ∉ frameB cs χ t) ∨ -v ∈ frameB cs χ t) ∧
  (∀ (t : ℤ) (S : Finset (B →₀ ℝ)), (↑S : Set (B →₀ ℝ)) ⊆ frameB cs χ t →
    (∀ v ∈ posSys cs χ t, v ∉ S →
        CoxeterSystem.geometricRepresentation cs (reflProd cs S) v ∈ posSys cs χ t) ∧
      ∀ β ∈ S, CoxeterSystem.geometricRepresentation cs (reflProd cs S) β = -β) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ posSys cs χ t ↔ ∃ j : ℕ, j < χ.order ∧ v ∈ frameB cs χ (t + j)) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ frameB cs χ (t + χ.order) ↔ -v ∈ frameB cs χ t) ∧
  (∀ (t : ℤ) (v : B →₀ ℝ), v ∈ frameB cs χ (t + ((χ.order : ℤ) + 2)) ↔
      -CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) v ∈ frameB cs χ t) ∧
  (∀ {t t' : ℤ} {v : B →₀ ℝ}, v ∈ frameB cs χ t → v ∈ frameB cs χ t' →
    (t - t') % (2 * (χ.order : ℤ)) = 0) ∧
  (∀ (t : ℕ), t ≤ χ.order + 1 → lev χ t = frameB cs χ (t : ℤ)) ∧
  (∀ (t : ℤ) {u v : B →₀ ℝ}, u ∈ frameB cs χ t → v ∈ frameB cs χ t → u ≠ v →
    F16.CoxeterMatrix.geometricForm M u v = 0)

def WFFacts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 →
    F48.levProd χ C l * F48.levProd χ C l = 1) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ), l ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ l →
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) a = -a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (l : ℕ) (v : B →₀ ℝ),
    (∀ e ∈ C, e ∈ lev χ l → F16.CoxeterMatrix.geometricForm M e v = 0) →
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C l) v = v) ∧
  (∀ (C : Finset (B →₀ ℝ)) (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), levIdx χ a ≠ θ + 1 →
    dualRoot cs χ C (θ + 1) a =
      CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1)) (dualRoot cs χ C θ a)) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ + 1 ≤ χ.order + 1 → ∀ (a : B →₀ ℝ), a ∈ C →
    levIdx χ a = θ + 1 → dualRoot cs χ C (θ + 1) a = a ∧ dualRoot cs χ C θ a = a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → levIdx χ a ≠ 0 →
    dualRoot cs χ C (χ.order + 1) a =
      -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false)
        (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) (dualRoot cs χ C 0 a))) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (a : B →₀ ℝ), a ∈ C → a ∈ lev χ 0 →
    dualRoot cs χ C (χ.order + 1) a = -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a ∧
      dualRoot cs χ C 0 a = a) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ), θ ≤ χ.order + 1 →
    chainU χ C θ * ((χ.prod true * χ.prod false)⁻¹ * levRange χ C θ (χ.order + 1) *
      (χ.prod true * χ.prod false)) = χ.prod true * χ.prod false) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (b : B →₀ ℝ) (g : (B →₀ ℝ) → ℝ),
    b = ∑ e ∈ C, g e • winLift χ θ e → ∀ (a : B →₀ ℝ), a ∈ C →
    g a = -(2 * F16.CoxeterMatrix.geometricForm M (dualRoot cs χ C θ a)
      (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)))) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (e a : B →₀ ℝ), e ∈ C → a ∈ C →
    2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) = if e = a then 1 else 0) ∧
  (∀ (C : Finset (B →₀ ℝ)), IsCluster χ C → ∀ (θ : ℕ) (a : B →₀ ℝ), a ∈ C →
    dualRoot cs χ C θ a ∈ roots cs)

/-- ((3.2), THE SIGN): in the window ending at the level of the partner `a2` (`a2` on top of `W(C2)`), the dual
root of `a` is `-a2`. -/
def ClockSign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    dualRoot cs χ C (levIdx χ a2) a = -a2

/-- (THE CLOCK LEMMA, on the windows `θ ≤ h + 1`): `a2` above `a` in `W_θ(C)` (smaller elapsed time) gives
`ρ_a^(θ) ∈ Ψ_θ = Φ(θ + 1)`; below gives `ρ_a^(θ) ∈ -Φ(θ + 1)`. -/
def ClockLemma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ a ∈ C, ∀ a2 : B →₀ ℝ, a2 ∉ C → IsCluster χ (insert a2 (C.erase a)) →
    ∀ θ : ℕ, θ ≤ χ.order + 1 →
      (elapsed χ θ a2 < elapsed χ θ a → dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1)) ∧
      (elapsed χ θ a < elapsed χ θ a2 → -dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1))

end Inputs3

section Clock

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma gamma_data [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) :
    C ∈ gammaC χ ↔ C ⊆ aPos cs ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Compat χ x y := by
  classical
  simp only [gammaC, Finset.mem_filter, Finset.mem_powerset]

lemma compat_symm [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a b : B →₀ ℝ} (ha : a ∈ aPos cs) (hb : b ∈ aPos cs)
    (hab : Compat χ a b) : Compat χ b a :=
  ((F49.compat_c1 cs χ).1 a ha b hb).mp hab

lemma partner_not_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (a : B →₀ ℝ) (ha : a ∈ C) (b : B →₀ ℝ) (hb : b ∉ C)
    (hD : IsCluster χ (insert b (C.erase a))) : ¬Compat χ a b := by
  intro hab
  have hc := (gamma_data χ C).mp hC.1
  have hd := (gamma_data χ (insert b (C.erase a))).mp hD.1
  have hbp : b ∈ aPos cs := hd.1 (by simp)
  have hboth (x : B →₀ ℝ) (hx : x ∈ C) : Compat χ b x ∧ Compat χ x b := by
    by_cases hxa : x = a
    · subst x
      exact ⟨compat_symm cs χ (hc.1 ha) hbp hab, hab⟩
    · have hxd : x ∈ insert b (C.erase a) := by simp [Finset.mem_erase, hxa, hx]
      have hbx : b ≠ x := by intro he; subst x; exact hb hx
      exact ⟨hd.2 b (by simp) x hxd hbx, hd.2 x hxd b (by simp) hbx.symm⟩
  have hins : insert b C ∈ gammaC χ := by
    apply (gamma_data χ (insert b C)).mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxb | hxC
      · rw [hxb]; exact hbp
      · exact hc.1 hxC
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxb | hxC
      · rcases Finset.mem_insert.mp hy with hyb | hyC
        · exact (hxy (hxb.trans hyb.symm)).elim
        · rw [hxb]; exact (hboth y hyC).1
      · rcases Finset.mem_insert.mp hy with hyb | hyC
        · rw [hyb]; exact (hboth x hxC).2
        · exact hc.2 x hxC y hyC hxy
  have he := hC.2 (insert b C) hins (Finset.subset_insert b C)
  apply hb
  rw [he]
  simp

theorem partner_level_gap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ) (hLP : LevPart cs χ) (C : Finset (B →₀ ℝ))
    (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C) (a2 : B →₀ ℝ) (ha2 : a2 ∉ C)
    (hC2 : IsCluster χ (insert a2 (C.erase a))) :
    levIdx χ a + 2 ≤ levIdx χ a2 + χ.order + 2 ∧ levIdx χ a2 + 2 ≤ levIdx χ a + χ.order + 2 ∧
      (levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a) := by
  have hCp := (gamma_data χ C).mp hC.1
  have hDp := (gamma_data χ (insert a2 (C.erase a))).mp hC2.1
  have hap := hCp.1 ha
  have ha2p := hDp.1 (show a2 ∈ insert a2 (C.erase a) by simp)
  have hka := hLP.1 hap
  have hkb := hLP.1 ha2p
  have hne : a ≠ a2 := by intro he; subst a2; exact ha2 ha
  have hnc := partner_not_compat cs χ C hC a ha a2 ha2 hC2
  have hfar : levIdx χ a + 2 ≤ levIdx χ a2 ∨ levIdx χ a2 + 2 ≤ levIdx χ a := by
    by_contra hn
    by_cases hle : levIdx χ a2 ≤ levIdx χ a
    · exact hnc (hBELT hka.1 hle (by omega) hka.2 hkb.2 hne)
    · exact hnc (compat_symm cs χ ha2p hap
        (hBELT hkb.1 (by omega) (by omega) hkb.2 hka.2 hne.symm))
  have hwrap1 : ¬(levIdx χ a = χ.order + 1 ∧ levIdx χ a2 = 0) := by
    rintro ⟨he, hf⟩
    exact hnc (hWRAP a a2 (he ▸ hka.2) (hf ▸ hkb.2))
  have hwrap2 : ¬(levIdx χ a2 = χ.order + 1 ∧ levIdx χ a = 0) := by
    rintro ⟨he, hf⟩
    exact hnc (compat_symm cs χ ha2p hap (hWRAP a2 a (he ▸ hkb.2) (hf ▸ hka.2)))
  exact ⟨by omega, by omega, hfar⟩

lemma cluster_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) : C.card = Fintype.card B := by
  obtain ⟨_, D, hD, hCD, hcard⟩ := F60.gamma_pure cs χ C hC.1
  rw [hC.2 D hD hCD]
  exact hcard

lemma wf_orth [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (e a : B →₀ ℝ) (he : e ∈ C) (ha : a ∈ C) :
    2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ a)) =
      if e = a then 1 else 0 :=
  hWF.2.2.2.2.2.2.2.2.2.1 C hC θ e a he ha

lemma wf_root [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (a : B →₀ ℝ) (ha : a ∈ C) : dualRoot cs χ C θ a ∈ roots cs :=
  hWF.2.2.2.2.2.2.2.2.2.2 C hC θ a ha

noncomputable def clockCoord [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (θ : ℕ) :
    (B →₀ ℝ) →ₗ[ℝ] (C → ℝ) := by
  classical
  exact
    { toFun := fun v e => 2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ v)
      map_add' := by
        intro v w
        ext e
        simp only [F48.XApi.xv_add, map_add, mul_add, Pi.add_apply]
      map_smul' := by
        intro r v
        ext e
        simp only [F48.XApi.xv_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

lemma clockCoord_dual [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) (i e : C) :
    clockCoord cs χ C θ (dualRoot cs χ C θ i) e = if e = i then 1 else 0 := by
  change 2 * F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ (dualRoot cs χ C θ i)) = _
  rw [wf_orth cs χ hWF C hC θ e i e.2 i.2]
  by_cases hei : e = i
  · subst hei
    simp
  · rw [if_neg hei, if_neg (fun h' => hei (Subtype.ext h'))]

lemma clockCoord_injective [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (θ : ℕ) :
    Function.Injective (clockCoord cs χ C θ) := by
  classical
  have hsur : Function.Surjective (clockCoord cs χ C θ) := by
    intro g
    refine ⟨∑ i : C, g i • dualRoot cs χ C θ i, ?_⟩
    ext e
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      clockCoord_dual cs χ hWF C hC θ]
    simp
  have hdim : Module.finrank ℝ (B →₀ ℝ) = Module.finrank ℝ (C → ℝ) := by
    rw [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      cluster_card cs χ C hC]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur

lemma dualRoot_top [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (a : B →₀ ℝ) : dualRoot cs χ C (levIdx χ a) a = a := by
  classical
  have hempty : ∀ l : ℕ, ¬(levIdx χ a < l ∧ l ≤ levIdx χ a) := by omega
  simp [dualRoot, levRange, hempty, F16.Glue.geometricRepresentation_one_apply]

lemma dual_partner_up_to_sign [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (a : B →₀ ℝ) (ha : a ∈ C) (b : B →₀ ℝ) (hb : b ∉ C)
    (hD : IsCluster χ (insert b (C.erase a))) :
    dualRoot cs χ C (levIdx χ b) a = b ∨ dualRoot cs χ C (levIdx χ b) a = -b := by
  let ai : C := ⟨a, ha⟩
  let q : ℝ := clockCoord cs χ C (levIdx χ b) b ai
  have hz (e : C) (hne : e ≠ ai) : clockCoord cs χ C (levIdx χ b) b e = 0 := by
    have hea : (e : B →₀ ℝ) ≠ a := by intro he; exact hne (Subtype.ext he)
    have heb : (e : B →₀ ℝ) ≠ b := by intro he; exact hb (he ▸ e.2)
    have heD : (e : B →₀ ℝ) ∈ insert b (C.erase a) := by simp [Finset.mem_erase, hea, e.2]
    have hh := wf_orth cs χ hWF (insert b (C.erase a)) hD (levIdx χ b) e b heD (by simp)
    rw [dualRoot_top, if_neg heb] at hh
    exact hh
  have heq : clockCoord cs χ C (levIdx χ b) b =
      clockCoord cs χ C (levIdx χ b) (q • dualRoot cs χ C (levIdx χ b) a) := by
    ext e
    rw [map_smul]
    change clockCoord cs χ C (levIdx χ b) b e =
      q * clockCoord cs χ C (levIdx χ b) (dualRoot cs χ C (levIdx χ b) ai) e
    rw [clockCoord_dual cs χ hWF C hC]
    by_cases he : e = ai
    · subst e
      simp [q]
    · rw [if_neg he, mul_zero]
      exact hz e he
  have he : b = q • dualRoot cs χ C (levIdx χ b) a :=
    clockCoord_injective cs χ hWF C hC (levIdx χ b) heq
  have hbr := F48.RootApi.mem_roots_of_mem_aPos cs
    (((gamma_data χ (insert b (C.erase a))).mp hD.1).1 (show b ∈ insert b (C.erase a) by simp))
  have hn := F48.RootApi.geometricForm_root_self cs hbr
  have hr := F48.RootApi.geometricForm_root_self cs (wf_root cs χ hWF C hC (levIdx χ b) a ha)
  rw [he] at hn
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hr] at hn
  have hq : q * q = 1 := by nlinarith [hn]
  rcases mul_self_eq_one_iff.mp hq with hq | hq
  · left
    simpa only [hq, one_smul] using he.symm
  · right
    have hh : b = -dualRoot cs χ C (levIdx χ b) a := by simpa only [hq, neg_one_smul] using he
    simpa only [neg_neg] using (congrArg Neg.neg hh).symm

lemma face_mono [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {C D : Finset (B →₀ ℝ)} (hC : C ∈ gammaC χ) (hDC : D ⊆ C) : D ∈ gammaC χ := by
  have h := (gamma_data χ C).mp hC
  exact (gamma_data χ D).mpr ⟨hDC.trans h.1, fun e he f hf hne => h.2 e (hDC he) f (hDC hf) hne⟩

lemma cluster_of_card [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : C ∈ gammaC χ) (hc : C.card = Fintype.card B) : IsCluster χ C := by
  refine ⟨hC, ?_⟩
  intro D hD hCD
  exact Finset.eq_of_subset_of_card_le hCD (by simpa only [hc] using (F60.gamma_pure cs χ D hD).1)

lemma insert_compatible_face [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (hC : C ∈ gammaC χ)
    (b : B →₀ ℝ) (hb : b ∈ aPos cs) (hbc : ∀ e ∈ C, Compat χ b e) : insert b C ∈ gammaC χ := by
  have hc := (gamma_data χ C).mp hC
  apply (gamma_data χ (insert b C)).mpr
  refine ⟨?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with heb | heC
    · rw [heb]; exact hb
    · exact hc.1 heC
  · intro e he f hf hef
    rcases Finset.mem_insert.mp he with heb | heC
    · rcases Finset.mem_insert.mp hf with hfb | hfC
      · exact (hef (heb.trans hfb.symm)).elim
      · rw [heb]; exact hbc f hfC
    · rcases Finset.mem_insert.mp hf with hfb | hfC
      · rw [hfb]; exact compat_symm cs χ hb (hc.1 heC) (hbc e heC)
      · exact hc.2 e heC f hfC hef

/-- The two `DecidableEq (B →₀ ℝ)` instances in play (Mathlib's `FunLike.toDecidableEq` in the statements, and
`Finsupp.instDecidableEq` under `classical`) give the same `insert v (C.erase x)`. -/
lemma isCluster_insert_erase_inst [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : Bicolouring cs) (i1 i2 : DecidableEq (B →₀ ℝ)) (C : Finset (B →₀ ℝ)) (x v : B →₀ ℝ)
    (h : IsCluster χ (@Insert.insert _ _ (@Finset.instInsert _ i1) v (@Finset.erase _ i1 C x))) :
    IsCluster χ (@Insert.insert _ _ (@Finset.instInsert _ i2) v (@Finset.erase _ i2 C x)) := by
  obtain rfl : i1 = i2 := by
    funext p q
    exact Subsingleton.elim _ _
  exact h

lemma partner_unique [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b d : B →₀ ℝ) (hb : b ∉ C) (hd : d ∉ C)
    (hB0 : IsCluster χ (insert b (C.erase a))) (hD0 : IsCluster χ (insert d (C.erase a))) : b = d := by
  classical
  have hB : IsCluster χ (insert b (C.erase a)) := isCluster_insert_erase_inst χ _ _ C a b hB0
  have hD : IsCluster χ (insert d (C.erase a)) := isCluster_insert_erase_inst χ _ _ C a d hD0
  by_contra hbd
  let Bc := insert b (C.erase a)
  let Dc := insert d (C.erase a)
  let A := (gammaC χ).filter (fun f => C.erase a ⊆ f ∧ f.card = Fintype.card B)
  have hface := face_mono χ hC.1 (Finset.erase_subset a C)
  have hcard : (C.erase a).card + 1 = Fintype.card B := by
    rw [Finset.card_erase_of_mem ha]
    have hc := cluster_card cs χ C hC
    have hp := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hA : A.card = 2 := F60.gamma_ridge2 cs χ (C.erase a) hface hcard
  have hcA : C ∈ A := by
    exact Finset.mem_filter.mpr ⟨hC.1, Finset.erase_subset a C, cluster_card cs χ C hC⟩
  have hbA : Bc ∈ A := by
    exact Finset.mem_filter.mpr ⟨hB.1, Finset.subset_insert b _, cluster_card cs χ Bc hB⟩
  have hdA : Dc ∈ A := by
    exact Finset.mem_filter.mpr ⟨hD.1, Finset.subset_insert d _, cluster_card cs χ Dc hD⟩
  have hcb : C ≠ Bc := by intro he; apply hb; rw [he]; simp [Bc]
  have hcd : C ≠ Dc := by intro he; apply hd; rw [he]; simp [Dc]
  have hbdc : Bc ≠ Dc := by
    intro he
    have hm : b ∈ Dc := he ▸ (show b ∈ Bc by simp [Bc])
    rcases Finset.mem_insert.mp hm with heq | heq
    · exact hbd heq
    · exact hb (Finset.mem_of_mem_erase heq)
  have hsub : ({C, Bc, Dc} : Finset (Finset (B →₀ ℝ))) ⊆ A := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl
    · exact hcA
    · exact hbA
    · exact hdA
  have hh := Finset.card_le_card hsub
  simp [hA, hcb, hcd, hbdc, Ne.symm hcb, Ne.symm hcd, Ne.symm hbdc] at hh

lemma euler_deck [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (e b : B →₀ ℝ) :
    F16.CoxeterMatrix.geometricForm M
      (-CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) e) (xv χ b) =
        F16.CoxeterMatrix.geometricForm M b (xv χ e) := by
  have hi := F16.Glue.geometricForm_geometricRepresentation cs (χ.prod true * χ.prod false)
    (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) e) (xv χ b)
  rw [F16.Glue.geometricRepresentation_apply_inv_apply] at hi
  calc
    _ = -F16.CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)⁻¹) e) (xv χ b) := by simp
    _ = -F16.CoxeterMatrix.geometricForm M e
        (CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (xv χ b)) := congrArg Neg.neg hi.symm
    _ = _ := by rw [F48.XApi.geometricForm_cox_xv, neg_neg, F16.Glue.geometricForm_comm]

lemma top_euler_compat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hLP : LevPart cs χ)
    (θ : ℕ) (hθ : θ ≤ χ.order + 1) (b e : B →₀ ℝ)
    (hb : b ∈ lev χ θ) (he : e ∈ aPos cs) (hbe : b ≠ e)
    (hz : F16.CoxeterMatrix.geometricForm M (winLift χ θ e) (xv χ b) = 0) : Compat χ b e := by
  have hbp := F44.OptApi.levels_sub cs χ θ hθ hb
  have hkb : levIdx χ b = θ := hLP.2 hθ hb
  have hke := hLP.1 he
  by_cases hle : levIdx χ e ≤ θ
  · by_cases heq : levIdx χ e = θ
    · exact hBELT hθ le_rfl (by omega) hb (heq ▸ hke.2) hbe
    · apply (hEC b hbp e he (by omega)).mpr
      simpa only [winLift, if_pos hle] using hz
  · have hh : F16.CoxeterMatrix.geometricForm M b (xv χ e) = 0 := by
      simpa only [winLift, if_neg hle, euler_deck cs χ] using hz
    exact compat_symm cs χ he hbp ((hEC e he b hbp (by omega)).mpr hh)

lemma clock_exclusion [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hFR : FRFacts cs χ)
    (hWF : WFFacts cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (a2 : B →₀ ℝ) (ha2 : a2 ∉ C) (hD : IsCluster χ (insert a2 (C.erase a)))
    (θ : ℕ) (hθ : θ ≤ χ.order + 1) (hnot : levIdx χ a2 ≠ θ)
    (b : B →₀ ℝ) (hb : b ∈ frameB cs χ θ) (hbn : b ∉ C)
    (heq : b = dualRoot cs χ C θ a ∨ b = -dualRoot cs χ C θ a) : False := by
  have hbl : b ∈ lev χ θ := by rw [hFR.2.2.2.2.2.2.1 θ hθ]; exact hb
  have hbp := F44.OptApi.levels_sub cs χ θ hθ hbl
  have hc := (gamma_data χ C).mp hC.1
  have hcomp : ∀ e ∈ C.erase a, Compat χ b e := by
    intro e he
    have heC := Finset.mem_of_mem_erase he
    have hea := (Finset.mem_erase.mp he).1
    have hbe : b ≠ e := by intro hh; subst b; exact hbn heC
    apply top_euler_compat cs χ hEC hBELT hLP θ hθ b e hbl (hc.1 heC) hbe
    have ho := wf_orth cs χ hWF C hC θ e a heC ha
    rw [if_neg hea] at ho
    have hz : F16.CoxeterMatrix.geometricForm M (winLift χ θ e)
        (xv χ (dualRoot cs χ C θ a)) = 0 := by linarith
    rcases heq with rfl | rfl
    · exact hz
    · rw [F48.XApi.xv_neg, map_neg, hz, neg_zero]
  have hf := insert_compatible_face cs χ (C.erase a)
    (face_mono χ hC.1 (Finset.erase_subset a C)) b hbp hcomp
  have hcard : (insert b (C.erase a)).card = Fintype.card B := by
    rw [Finset.card_insert_of_notMem (fun h => hbn (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem ha]
    have hc := cluster_card cs χ C hC
    have hp := Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hB := cluster_of_card cs χ _ hf hcard
  have he := partner_unique cs χ C hC a ha b a2 hbn ha2 hB hD
  exact hnot (he ▸ hLP.2 hθ hbl)

lemma frame_pos [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {v : B →₀ ℝ} (hv : v ∈ frameB cs χ t) : v ∈ posSys cs χ t := by
  obtain ⟨i, hi, rfl⟩ := hv
  exact ⟨simpleRoot i, F26.Glue.simpleRoot_mem_positiveRoots cs i, rfl⟩

lemma frame_neg_next [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFR : FRFacts cs χ) (t : ℤ) {v : B →₀ ℝ} (hv : v ∈ frameB cs χ t) :
    -v ∈ posSys cs χ (t + 1) :=
  (hFR.1 t (-v)).mpr (Or.inr (by simpa only [neg_neg] using hv))

lemma pos_neg_disjoint [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (t : ℤ) {v : B →₀ ℝ} (hv : v ∈ posSys cs χ t) : -v ∉ posSys cs χ t := by
  rintro ⟨y, hy, he⟩
  obtain ⟨x, hx, rfl⟩ := hv
  have hi := congrArg (CoxeterSystem.geometricRepresentation cs (gT χ t)⁻¹) he
  rw [F16.Glue.geometricRepresentation_inv_apply_apply, map_neg,
    F16.Glue.geometricRepresentation_inv_apply_apply] at hi
  have hn : -x ∈ positiveRoots cs := hi ▸ hy
  exact (F26.Glue.root_nonneg_or_nonpos cs x hx.1).2
    ⟨hx.2, fun i => by have hh := hn.2 i; simpa using hh⟩

lemma level_frame [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFR : FRFacts cs χ) (hLP : LevPart cs χ) {a : B →₀ ℝ} (ha : a ∈ aPos cs) :
    a ∈ frameB cs χ (levIdx χ a : ℤ) := by
  have hk := hLP.1 ha
  rw [← hFR.2.2.2.2.2.2.1 (levIdx χ a) hk.1]
  exact hk.2

lemma deck_pos_zero [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFR : FRFacts cs χ) {v : B →₀ ℝ} (hv : v ∈ posSys cs χ 0) :
    -CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) v ∈
      posSys cs χ ((χ.order : ℤ) + 2) := by
  obtain ⟨j, hj, hvj⟩ := (hFR.2.2.1 0 v).mp hv
  apply (hFR.2.2.1 ((χ.order : ℤ) + 2) _).mpr
  refine ⟨j, hj, ?_⟩
  rw [show (χ.order : ℤ) + 2 + j = (j : ℤ) + ((χ.order : ℤ) + 2) by ring]
  apply (hFR.2.2.2.2.1 (j : ℤ) _).mpr
  simpa only [zero_add, map_neg, neg_neg, F16.Glue.geometricRepresentation_inv_apply_apply] using hvj

def ClockAt [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (C : Finset (B →₀ ℝ)) (a b : B →₀ ℝ) (θ : ℕ) : Prop :=
  (elapsed χ θ b < elapsed χ θ a → dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1)) ∧
  (elapsed χ θ a < elapsed χ θ b → -dualRoot cs χ C θ a ∈ posSys cs χ ((θ : ℤ) + 1))

lemma partner_above_at_top [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b : B →₀ ℝ) (hb : b ∉ C) (hD : IsCluster χ (insert b (C.erase a))) :
    elapsed χ (levIdx χ b) b < elapsed χ (levIdx χ b) a := by
  have hka := (hLP.1 (((gamma_data χ C).mp hC.1).1 ha)).1
  have hkb := (hLP.1 (((gamma_data χ (insert b (C.erase a))).mp hD.1).1
    (show b ∈ insert b (C.erase a) by simp))).1
  have hg := partner_level_gap cs χ hBELT hWRAP hLP C hC a ha b hb hD
  simp only [elapsed, if_pos le_rfl]
  split_ifs <;> omega

lemma partner_sign_from_clock [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ)
    (hFR : FRFacts cs χ) (hWF : WFFacts cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b : B →₀ ℝ) (hb : b ∉ C) (hD : IsCluster χ (insert b (C.erase a)))
    (hcl : ClockAt χ C a b (levIdx χ b)) : dualRoot cs χ C (levIdx χ b) a = -b := by
  have hp := hcl.1 (partner_above_at_top cs χ hBELT hWRAP hLP C hC a ha b hb hD)
  rcases dual_partner_up_to_sign cs χ hWF C hC a ha b hb hD with he | he
  · rw [he] at hp
    have hbp := ((gamma_data χ (insert b (C.erase a))).mp hD.1).1 (show b ∈ insert b (C.erase a) by simp)
    exact (pos_neg_disjoint cs χ _ hp
      (frame_neg_next cs χ hFR _ (level_frame cs χ hFR hLP hbp))).elim
  · exact he

lemma dualRoot_prev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hWF : WFFacts cs χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (θ : ℕ) (hθ : θ + 1 ≤ χ.order + 1) (a : B →₀ ℝ) (hne : levIdx χ a ≠ θ + 1) :
    dualRoot cs χ C θ a = CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1))
      (dualRoot cs χ C (θ + 1) a) := by
  have hh := hWF.2.2.2.1 C θ hθ a hne
  have he := congrArg (CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1))) hh
  rw [← F16.Glue.geometricRepresentation_mul_apply, hWF.1 C hC (θ + 1) hθ,
    F16.Glue.geometricRepresentation_one_apply] at he
  exact he.symm

lemma positive_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hFR : FRFacts cs χ)
    (hWF : WFFacts cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b : B →₀ ℝ) (hb : b ∉ C) (hD : IsCluster χ (insert b (C.erase a)))
    (θ : ℕ) (hθ : θ ≤ χ.order + 1) (hnot : levIdx χ b ≠ θ)
    (v : B →₀ ℝ) (hv : v ∈ posSys cs χ ((θ : ℤ) + 1))
    (heq : v = dualRoot cs χ C θ a ∨ v = -dualRoot cs χ C θ a) :
    CoxeterSystem.geometricRepresentation cs (F48.levProd χ C θ) v ∈ posSys cs χ (θ : ℤ) := by
  classical
  let S := C.filter (fun e => e ∈ lev χ θ)
  have hS : (↑S : Set (B →₀ ℝ)) ⊆ frameB cs χ (θ : ℤ) := by
    intro e he
    rw [← hFR.2.2.2.2.2.2.1 θ hθ]
    exact (Finset.mem_filter.mp he).2
  have hr := hFR.2.1 (θ : ℤ) S hS
  change CoxeterSystem.geometricRepresentation cs (reflProd cs S) v ∈ _
  rcases (hFR.1 (θ : ℤ) v).mp hv with ⟨hp, hn⟩ | hn
  · exact hr.1 v hp (fun hs => hn (hS hs))
  · by_cases hs : -v ∈ S
    · have hh := hr.2 (-v) hs
      have he : CoxeterSystem.geometricRepresentation cs (reflProd cs S) v = -v := by
        simpa only [map_neg, neg_neg] using congrArg Neg.neg hh
      rw [he]
      exact frame_pos cs χ θ hn
    · have heq' : -v = dualRoot cs χ C θ a ∨ -v = -dualRoot cs χ C θ a := by
        rcases heq with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg _)
      have hvn : -v ∉ C := by
        intro hm
        apply hs
        refine Finset.mem_filter.mpr ⟨hm, ?_⟩
        rw [hFR.2.2.2.2.2.2.1 θ hθ]
        exact hn
      exact (clock_exclusion cs χ hEC hBELT hFR hWF hLP C hC a ha b hb hD θ hθ hnot (-v) hn hvn heq').elim

lemma elapsed_nonneg [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (θ : ℕ) (a : B →₀ ℝ) (ha : levIdx χ a ≤ χ.order + 1) : 0 ≤ elapsed χ θ a := by
  unfold elapsed
  split_ifs <;> omega

lemma elapsed_succ [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (θ : ℕ) (a : B →₀ ℝ) (ha : levIdx χ a ≠ θ + 1) :
    elapsed χ (θ + 1) a = elapsed χ θ a + 1 := by
  simp only [elapsed, Nat.cast_add, Nat.cast_one]
  split_ifs <;> omega

lemma elapsed_wrap [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (a : B →₀ ℝ) (ha : levIdx χ a ≤ χ.order + 1) (hne : levIdx χ a ≠ 0) :
    elapsed χ 0 a = elapsed χ (χ.order + 1) a + 1 := by
  simp only [elapsed, if_pos ha, if_neg (show ¬levIdx χ a ≤ 0 by omega), Nat.cast_add,
    Nat.cast_one, Nat.cast_zero]
  omega

lemma clock_base [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hFR : FRFacts cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b : B →₀ ℝ) (hD : IsCluster χ (insert b (C.erase a))) : ClockAt χ C a b (levIdx χ a) := by
  have hap := ((gamma_data χ C).mp hC.1).1 ha
  have hbp := ((gamma_data χ (insert b (C.erase a))).mp hD.1).1 (show b ∈ insert b (C.erase a) by simp)
  constructor
  · intro hh
    have hn := elapsed_nonneg χ (levIdx χ a) b (hLP.1 hbp).1
    have hz : elapsed χ (levIdx χ a) a = 0 := by simp only [elapsed, if_pos le_rfl, sub_self]
    rw [hz] at hh
    exact (by omega : False).elim
  · intro _
    rw [dualRoot_top]
    exact frame_neg_next cs χ hFR _ (level_frame cs χ hFR hLP hap)

lemma clock_step [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ)
    (hFR : FRFacts cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b : B →₀ ℝ) (hb : b ∉ C) (hD : IsCluster χ (insert b (C.erase a)))
    (θ : ℕ) (hθ : θ + 1 ≤ χ.order + 1) (hOld : ClockAt χ C a b (θ + 1)) : ClockAt χ C a b θ := by
  have hap := ((gamma_data χ C).mp hC.1).1 ha
  have hbp := ((gamma_data χ (insert b (C.erase a))).mp hD.1).1 (show b ∈ insert b (C.erase a) by simp)
  have hka := (hLP.1 hap).1
  have hkb := (hLP.1 hbp).1
  have hg := partner_level_gap cs χ hBELT hWRAP hLP C hC a ha b hb hD
  by_cases hatop : levIdx χ a = θ + 1
  · have hroot := (hWF.2.2.2.2.1 C hC θ hθ a ha hatop).2
    constructor
    · intro _
      rw [hroot]
      simpa only [hatop, Nat.cast_add, Nat.cast_one] using
        frame_pos cs χ _ (level_frame cs χ hFR hLP hap)
    · intro hh
      simp only [elapsed] at hh
      split_ifs at hh <;> exact (by omega : False).elim
  · by_cases hbtop : levIdx χ b = θ + 1
    · have hsign := partner_sign_from_clock cs χ hBELT hWRAP hFR hWF hLP C hC a ha b hb hD
        (by simpa only [hbtop] using hOld)
      rw [hbtop] at hsign
      have hbl : b ∈ lev χ (θ + 1) := hbtop ▸ (hLP.1 hbp).2
      have hfix : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C (θ + 1)) b = b := by
        apply hWF.2.2.1 C hC (θ + 1) b
        intro e he hel
        exact hLO (θ + 1) hθ e hel b hbl (fun hh => hb (hh ▸ he))
      have hroot : dualRoot cs χ C θ a = -b := by
        rw [dualRoot_prev cs χ hWF C hC θ hθ a hatop, hsign, map_neg, hfix]
      constructor
      · intro hh
        simp only [elapsed] at hh
        split_ifs at hh <;> exact (by omega : False).elim
      · intro _
        rw [hroot, neg_neg]
        simpa only [hbtop, Nat.cast_add, Nat.cast_one] using
          frame_pos cs χ _ (level_frame cs χ hFR hLP hbp)
    · have hea := elapsed_succ χ θ a hatop
      have heb := elapsed_succ χ θ b hbtop
      constructor
      · intro hh
        have hp := hOld.1 (by omega)
        have hs := positive_step cs χ hEC hBELT hFR hWF hLP C hC a ha b hb hD
          (θ + 1) hθ hbtop (dualRoot cs χ C (θ + 1) a) hp (Or.inl rfl)
        rw [dualRoot_prev cs χ hWF C hC θ hθ a hatop]
        simpa only [Nat.cast_add, Nat.cast_one] using hs
      · intro hh
        have hp := hOld.2 (by omega)
        have hs := positive_step cs χ hEC hBELT hFR hWF hLP C hC a ha b hb hD
          (θ + 1) hθ hbtop (-dualRoot cs χ C (θ + 1) a) hp (Or.inr rfl)
        rw [dualRoot_prev cs χ hWF C hC θ hθ a hatop]
        simpa only [Nat.cast_add, Nat.cast_one, map_neg] using hs

lemma clock_wrap [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ)
    (hFR : FRFacts cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (a : B →₀ ℝ) (ha : a ∈ C)
    (b : B →₀ ℝ) (hb : b ∉ C) (hD : IsCluster χ (insert b (C.erase a)))
    (hOld : ClockAt χ C a b 0) : ClockAt χ C a b (χ.order + 1) := by
  have hap := ((gamma_data χ C).mp hC.1).1 ha
  have hbp := ((gamma_data χ (insert b (C.erase a))).mp hD.1).1 (show b ∈ insert b (C.erase a) by simp)
  have hka := (hLP.1 hap).1
  have hkb := (hLP.1 hbp).1
  have hg := partner_level_gap cs χ hBELT hWRAP hLP C hC a ha b hb hD
  have htime : ((χ.order + 1 : ℕ) : ℤ) + 1 = (χ.order : ℤ) + 2 := by omega
  by_cases hatop : levIdx χ a = 0
  · have hal : a ∈ lev χ 0 := hatop ▸ (hLP.1 hap).2
    have hroot := (hWF.2.2.2.2.2.2.1 C hC a ha hal).1
    have hp : a ∈ posSys cs χ 0 := by
      simpa only [hatop, Nat.cast_zero] using frame_pos cs χ _ (level_frame cs χ hFR hLP hap)
    constructor
    · intro _
      rw [hroot]
      simpa only [htime] using deck_pos_zero cs χ hFR hp
    · intro hh
      simp only [elapsed, if_pos hka, if_pos hkb, hatop, Nat.cast_zero] at hh
      exact (by omega : False).elim
  · have hroot := hWF.2.2.2.2.2.1 C hC a ha hatop
    by_cases hbtop : levIdx χ b = 0
    · have hsign := partner_sign_from_clock cs χ hBELT hWRAP hFR hWF hLP C hC a ha b hb hD
        (by simpa only [hbtop] using hOld)
      rw [hbtop] at hsign
      have hbl : b ∈ lev χ 0 := hbtop ▸ (hLP.1 hbp).2
      have hfix : CoxeterSystem.geometricRepresentation cs (F48.levProd χ C 0) b = b := by
        apply hWF.2.2.1 C hC 0 b
        intro e he hel
        exact hLO 0 (by omega) e hel b hbl (fun hh => hb (hh ▸ he))
      rw [hsign, map_neg, hfix, map_neg, neg_neg] at hroot
      have hp : b ∈ posSys cs χ 0 := by
        simpa only [hbtop, Nat.cast_zero] using frame_pos cs χ _ (level_frame cs χ hFR hLP hbp)
      constructor
      · intro hh
        simp only [elapsed, if_pos hka, if_pos hkb, hbtop, Nat.cast_zero] at hh
        exact (by omega : False).elim
      · intro _
        rw [hroot]
        simpa only [htime] using deck_pos_zero cs χ hFR hp
    · have hea := elapsed_wrap χ a hka hatop
      have heb := elapsed_wrap χ b hkb hbtop
      constructor
      · intro hh
        have hp := hOld.1 (by omega)
        have hs := positive_step cs χ hEC hBELT hFR hWF hLP C hC a ha b hb hD
          0 (by omega) hbtop (dualRoot cs χ C 0 a) hp (Or.inl rfl)
        rw [hroot]
        simpa only [htime] using deck_pos_zero cs χ hFR hs
      · intro hh
        have hp := hOld.2 (by omega)
        have hs := positive_step cs χ hEC hBELT hFR hWF hLP C hC a ha b hb hD
          0 (by omega) hbtop (-dualRoot cs χ C 0 a) hp (Or.inr rfl)
        have hd := deck_pos_zero cs χ hFR hs
        simp only [map_neg, neg_neg] at hd
        rw [hroot, neg_neg]
        simpa only [htime] using hd

lemma clock_all [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ)
    (hFR : FRFacts cs χ) (hWF : WFFacts cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) :
    ClockLemma cs χ := by
  classical
  intro C hC a ha b hb hD θ hθ
  have hka := (hLP.1 (((gamma_data χ C).mp hC.1).1 ha)).1
  have hd : ∀ k t : ℕ, t + k ≤ χ.order + 1 → ClockAt χ C a b (t + k) → ClockAt χ C a b t := by
    intro k
    induction k with
    | zero => intro t ht hh; simpa only [Nat.add_zero] using hh
    | succ k ih =>
        intro t ht hh
        apply ih t (by omega)
        apply clock_step cs χ hEC hBELT hWRAP hFR hWF hLO hLP C hC a ha b hb hD (t + k) (by omega)
        simpa only [Nat.add_assoc, Nat.succ_eq_add_one] using hh
  have hz : ClockAt χ C a b 0 := by
    apply hd (levIdx χ a) 0 (by omega)
    simpa only [Nat.zero_add] using clock_base cs χ hFR hLP C hC a ha b hD
  have htop := clock_wrap cs χ hEC hBELT hWRAP hFR hWF hLO hLP C hC a ha b hb hD hz
  apply hd (χ.order + 1 - θ) θ (by omega)
  simpa only [Nat.add_sub_of_le hθ] using htop

/-- THE SIGN ((3.2), PROOF (iv)). -/
theorem clock_sign [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ) (hFR : FRFacts cs χ)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) :
    ClockSign cs χ := by
  intro C hC a ha a2 ha2 hC2
  have hka2 := (hLP.1 (((gamma_data χ (insert a2 (C.erase a))).mp hC2.1).1
    (show a2 ∈ insert a2 (C.erase a) by simp))).1
  exact partner_sign_from_clock cs χ hBELT hWRAP hFR hWF hLP C hC a ha a2 ha2 hC2
    (clock_all cs χ hEC hBELT hWRAP hFR hWF hLO hLP C hC a ha a2 ha2 hC2 (levIdx χ a2) hka2)

/-- THE CLOCK LEMMA. -/
theorem clock_lemma [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (hEC : EulerCompat cs χ) (hBELT : LevBelt cs χ) (hWRAP : LevBeltWrap cs χ) (hFR : FRFacts cs χ)
    (hWF : WFFacts cs χ) (hCF : ClusterFactor cs χ) (hLO : LevOrth cs χ) (hLP : LevPart cs χ) :
    ClockLemma cs χ := by
  exact clock_all cs χ hEC hBELT hWRAP hFR hWF hLO hLP

end Clock

end HXT192
