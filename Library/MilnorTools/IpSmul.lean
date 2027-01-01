/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LateNonpos
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.ShiftNeg
public import Library.MilnorTools.FanPerron

@[expose] public section

/-!
# Linked pairs of facets over `m`-clusters: cut spaces, cones, weights and the exchange

HAND PROOF. `W` is finite irreducible with a two-colouring, `h` its Coxeter number, `m ≥ 2`, `L = m h + 2`. A place is a pair (time, node) with the vectors `d_x` (a root) and `l_x`. A label has lifts, the places that differ by the powers of the shift by `L`; `C`, `D` are the lift sets of `m`-clusters.
(1) `hk_all`, `two_all`, `rt_shk`: the vectors under the steps `h`, `2` and `L`. `mcl_lst`, `of_card`: the lift sets of the `m`-clusters are the lift sets of the root lists of the cluster theory, with one label for each node.
(2) `pieces`: if the products of all `d_(x_j)` of a nonnegative sum with `l_y` have one sign, so have those of the roots of the canonical decomposition of the sum; a step by a multiple of `h` moves `y` into the window where this is known. `orth`: the places orthogonal to a full time slice lie one step after or before it, modulo `h`.
(3) `lkp_ml`: a linked pair gives the vanishing conditions `ML` for the products between lifts of `C` and `D`. `win_inj`, `expn`: the lifts of a cluster in a window of length `L` are a basis, since the products are triangular in the time (`late`, `early`). `tl_rng`, `tr_rng`: so the expansion of `d_b`, `b ∈ D`, in `C` uses only the times from `b - h` to `b`, and that of `d_a`, `a ∈ C`, in `D` the times from `a` to `a + h`. The two resulting maps `θ`, `κ` are inverse (`Lk.tk`, `Lk.kt`).
(4) `Lk.cut`, `Lk.vv`: the vectors of the cut space `V_s` have an expansion in `C` over the times from `s - h` to `s - 1` and one in `D` over the times from `s` to `s + h - 1`. `upm_Rh`, `dnm_Rh`, `ops`: the operators `Up` and `Dn` remove the part at one time of these expansions; they are the projections between neighbouring cut spaces, unique by `prj_uniq`.
(5) `X1`, `X2`, `X3`, `up_x`, `dn_x`, `K_all`: `X_s` is the set of the places in the window at `s` with the vanishing and sign conditions against `C` and `D`. For `x ∈ X_s` the vector `d_x` is in `V_s`, and `Up` and `Dn` carry it to a nonnegative sum of vectors of `X_(s+1)` and `X_(s-1)`, by (2). `span_x`: the vectors of `X_s` span `V_s`; start at the vector of an element of `D` and apply `Dn` one step at a time.
(6) `wleast`, `wminimum`: the weight of `v` is the minimum of a positive linear cost over the nonnegative expressions of `v` by roots of the window; it is positive, homogeneous and subadditive. `wstar`, `wmono`: the removal of a simple coordinate does not raise the cost, by the Perron vector `p`; so the weight does not rise when the coordinates of one colour are lowered (`mm1`, `mm2`). `eta_ex`: the angle `η` between `π/(h+1)` and `π/h`, by the intermediate value theorem. `twocost`: two trigonometric identities for the two cost functions. `contr`: apply `Up` or `Dn` to a cheapest expression, drop the terms at the end of the window, and use `mm1`, `mm2` and `twocost`; this gives the two contraction inequalities.
(7) `next_x`: the complements of `n - 1` compatible labels are permuted by the step from `b` to the next complement `b₁`; this is the exchange theorem for clusters of roots, translated by `cop_mk`, `cop_bk`, `stp_mk`.
(8) `Ps_cls`, `rv_cls`, `lkd_iff`, `lkp_pr`, `pr_lkp`: vertices, vectors and linked pairs are those of the parking complex and its fan. `walls`: so each of the `2 n` vectors of a cone has exactly one exchange, with a separating linear form, by the wall theorem of that fan. `real_in`, `signs`, `star_ex`: a cone that contains a positive combination of the real vectors contains all of them, and its other vectors are their rotations by one angle with signs. `star_uq`: the vectors determine the pair.
The last theorem collects these parts.

FIDELITY. This is a support file. It states no printed result of the paper. The numbers in the comments below (Lemma 11.9 to Lemma 11.25) are those of a separate written argument, not of the paper.
-/

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `L = mh + 2`. -/
noncomputable def per (χ : Bicolouring cs) (m : ℕ) : ℤ := (m : ℤ) * χ.order + 2

/-- `C` is the set of all lifts of a set of pairwise compatible `m`-labels. -/
def Comp (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop :=
  (∀ x ∈ C, Pl χ x ∧ ∀ k : ℤ, FUSSPL.shk χ st m k x ∈ C) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 0 ≤ x.1 - y.1 → x.1 - y.1 ≤ per χ m - 1 → ip M (dd χ y) (ll χ ω x) = 0

/-- `C` is the set of all lifts of an `m`-cluster. -/
def MCl (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop :=
  Comp χ ω st m C ∧ ∀ C', Comp χ ω st m C' → C ⊆ C' → C' = C

end Defs

/-- The place `x[n]`: `n` steps `x ↦ x[1] = (t + h, i*)`. -/
noncomputable def hk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (n : ℤ) (x : ℤ × B) : ℤ × B := (x.1 + n * χ.order, by classical exact if Even n then x.2 else st x.2)

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The class `[x; y]` for the relation `[sh_m x; (-1)^m y] = [x; y]`. -/
def cls (χ : Bicolouring cs) (st : B → B) (m : ℕ) (x : ℤ × B) (y : B →₀ ℝ) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  {q | ∃ k : ℤ, q = (FUSSPL.shk χ st m k x, FUSSPL.sgv (m * k) y)}

/-- The ordered pair `(v, v')` of vertices is linked (Definition 11.6). -/
def Lkd (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) : Prop :=
  ∃ (x x' : ℤ × B) (g : W), Pl χ x ∧ Pl χ x' ∧ 0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ per χ m - 1 ∧
    v = cls χ st m x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x)) ∧
    v' = cls χ st m x' (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x')) ∧
    (x'.1 - x.1 ≤ χ.order ∨ ip M (dd χ x) (ll χ ω x') = 0)

/-- The set `[C, g]_s` of vertices. -/
def Fct (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (g : W) (s : ℤ) : Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
  {v | ∃ a ∈ C, s ≤ a.1 ∧ a.1 ≤ s + per χ m - 1 ∧ v = cls χ st m a (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω a))}

/-- `(A, A')` is a linked pair of facets over the `m`-clusters `C` and `D`. -/
def LkP (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop :=
  MCl χ ω st m C ∧ MCl χ ω st m D ∧ (∃ (g : W) (s : ℤ), A = Fct χ ω st m C g s) ∧ (∃ (g : W) (s : ℤ), A' = Fct χ ω st m D g s) ∧
    ∀ v ∈ A, ∀ v' ∈ A', Lkd χ ω st m v v'

end Defs

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The map `ϱ`: the basis vector of the place `x` goes to `d_x`. -/
noncomputable def Rh (χ : Bicolouring cs) : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := Finsupp.linearCombination ℝ (dd χ)

/-- `w` is the vector `b~ = ∑ G_{ab} a~` of the place `b`: a combination of the lifts `a` of `C` with `0 ≤ t_b - t_a ≤ L - 1`, with `ϱ(w) = d_b`. -/
def Tl (χ : Bicolouring cs) (m : ℕ) (C : Set (ℤ × B)) (b : ℤ × B) (w : (ℤ × B) →₀ ℝ) : Prop :=
  w ∈ Finsupp.supported ℝ ℝ {a | a ∈ C ∧ 0 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ per χ m - 1} ∧ Rh χ w = dd χ b

/-- The space `A_I`, the span of the vectors `a~` with `a ∈ C` and `t_a ∈ I`. -/
noncomputable def As (C : Set (ℤ × B)) (I : ℤ → Prop) : Submodule ℝ ((ℤ × B) →₀ ℝ) := Finsupp.supported ℝ ℝ {a | a ∈ C ∧ I a.1}

/-- The space `B_I`, the span of the vectors `b~` with `b ∈ D` and `t_b ∈ I`. -/
noncomputable def Bs (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (I : ℤ → Prop) : Submodule ℝ ((ℤ × B) →₀ ℝ) :=
  Submodule.span ℝ {w | ∃ b ∈ D, I b.1 ∧ Tl χ m C b w}

/-- The cut space `V_s = A_{<s} ∩ B_{≥s}`. -/
noncomputable def Cut (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (s : ℤ) : Submodule ℝ ((ℤ × B) →₀ ℝ) := As C (fun t => t < s) ⊓ Bs χ m C D fun t => s ≤ t

/-- The cut space as a subspace of `V`. -/
noncomputable def VV (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (s : ℤ) : Submodule ℝ (B →₀ ℝ) := Submodule.map (Rh χ) (Cut χ m C D s)

/-- `w'` is the projection of `w` onto `V_r` along `B_{<r} ⊕ A_{≥r}`. -/
def Prj (χ : Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (r : ℤ) (w w' : (ℤ × B) →₀ ℝ) : Prop :=
  w' ∈ Cut χ m C D r ∧ w - w' ∈ Bs χ m C D (fun t => t < r) ⊔ As C fun t => r ≤ t

open Classical in
/-- The operator `Up` from the time `s` to the time `s + 1`, as a map of `V`. -/
noncomputable def upm (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (D : Set (ℤ × B)) (s : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v + ∑ j, if (s, j) ∈ D then ip M v (ll χ ω (s + 2, j)) • dd χ (s, j) else 0

open Classical in
/-- The operator `Dn` from the time `s` to the time `s - 1`, as a map of `V`. -/
noncomputable def dnm (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (C : Set (ℤ × B)) (s : ℤ) (v : B →₀ ℝ) : B →₀ ℝ :=
  v - ∑ j, if (s - 1, j) ∈ C then ip M v (ll χ ω (s - 1, j)) • dd χ (s - 1, j) else 0

/-- Definition 11.10: the set `X_s`. -/
def Xm (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) (s : ℤ) (x : ℤ × B) : Prop :=
  (Pl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + χ.order - 1) ∧
    (∀ a ∈ C, s ≤ a.1 → a.1 ≤ s + per χ m - χ.order - 2 → ip M (dd χ x) (ll χ ω a) = 0) ∧
    (∀ a ∈ C, s - χ.order - 1 ≤ a.1 → a.1 ≤ s - 1 → 0 ≤ ip M (dd χ x) (ll χ ω (a.1 + 2, a.2))) ∧
    (∀ b ∈ D, s + χ.order + 2 ≤ b.1 → b.1 ≤ s + per χ m - 1 → ip M (dd χ x) (ll χ ω b) = 0) ∧
    (∀ b ∈ D, s ≤ b.1 → b.1 ≤ s + χ.order + 1 → 0 ≤ ip M (dd χ x) (ll χ ω b))

/-- The cone `K_s` spanned by the `d_x`, `x ∈ X_s`. -/
def Km (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) (s : ℤ) (v : B →₀ ℝ) : Prop :=
  ∃ c : (ℤ × B) →₀ ℝ, (∀ x, 0 ≤ c x) ∧ (∀ x ∈ c.support, Xm χ ω m C D s x) ∧ v = Rh χ c

end Defs

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `r = ∑ c_x ρ_x φ(t_x - s + 1)` for some expression `v = ∑ c_x d_x` with `c_x ≥ 0` and `s ≤ t_x ≤ s + h - 1`. -/
def ExpW (χ : Bicolouring cs) (p : B → ℝ) (φ : ℝ → ℝ) (s : ℤ) (v : B →₀ ℝ) (r : ℝ) : Prop :=
  ∃ c : ℤ × B → ℝ, (∀ x, 0 ≤ c x) ∧ v = ∑ x ∈ Win χ s, c x • dd χ x ∧ r = ∑ x ∈ Win χ s, c x * (p x.2 * φ ((x.1 : ℝ) - s + 1))

/-- The weight: the smallest of these numbers. -/
noncomputable def WtW (χ : Bicolouring cs) (p : B → ℝ) (φ : ℝ → ℝ) (s : ℤ) (v : B →₀ ℝ) : ℝ := sInf {r | ExpW χ p φ s v r}

end Defs

/-- the weight function `φ_1(j) = sin(jη)` -/
noncomputable def ph1 (η : ℝ) (j : ℝ) : ℝ := Real.sin (j * η)

/-- the weight function `φ_2(j) = sin(jη) + q sin((j - 1)η)` -/
noncomputable def ph2 (q η : ℝ) (j : ℝ) : ℝ := Real.sin (j * η) + q * Real.sin ((j - 1) * η)

/-- the condition on the angle `η` -/
def Eta (h : ℕ) (q η : ℝ) : Prop := 0 < q ∧ Real.pi / ((h : ℝ) + 1) < η ∧ η < Real.pi / h ∧ Real.sin (((h : ℝ) + 1) * η) + q * Real.sin (h * η) = 0

/-- the coordinates of `v'` in frame `s` are between 0 and those of `v` -/
def Btw {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (s : ℤ) (v' v : B →₀ ℝ) : Prop :=
  ∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) → 0 ≤ ip M v' (ll χ ω y) ∧ ip M v' (ll χ ω y) ≤ ip M v (ll χ ω y)

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The place `b` is a complement of `N`: the set `N` and the `m`-label of `b` form an `m`-cluster. -/
def Cpl (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b : ℤ × B) : Prop :=
  Pl χ b ∧ MCl χ ω st m (N ∪ Set.range fun k : ℤ => FUSSPL.shk χ st m k b)

end Defs

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- The vector `ρ_1(v)` (`b = false`) or `ρ_2(v)` (`b = true`) of the vertex `v = [x; y]`: `ζ^(m t_x) y` or `ζ^(m t_x + 1) y`, `ζ = exp(πi/L)`; `p + i q` is the pair `(p, q)`. -/
noncomputable def rv (χ : Bicolouring cs) (m : ℕ) (a : Bool × Set ((ℤ × B) × (B →₀ ℝ))) : (B →₀ ℝ) × (B →₀ ℝ) :=
  if h : a.2.Nonempty then ROTCM.rotL B (Real.pi * ((m : ℝ) * (h.some.1.1 : ℝ) + if a.1 then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (h.some.2, 0) else 0

/-- The vertices of the pair `(A, A')`: those of `A` in the first copy, those of `A'` in the second copy. -/
def Vs {α : Type} (A A' : Set α) : Set (Bool × α) := {a | (a.1 = false ∧ a.2 ∈ A) ∨ (a.1 = true ∧ a.2 ∈ A')}

/-- The cone that the vectors of the vertices in `S` span; `τ(A, A')` is the cone of `Vs A A'`. -/
def Cn (χ : Bicolouring cs) (m : ℕ) (S : Set (Bool × Set ((ℤ × B) × (B →₀ ℝ)))) : Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
  {z | ∃ l : (Bool × Set ((ℤ × B) × (B →₀ ℝ))) →₀ ℝ, (∀ a, 0 ≤ l a) ∧ (∀ a ∈ l.support, a ∈ S) ∧ z = l.sum fun a c => c • rv χ m a}

end Defs

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The vector `ζ^(ε_i) ω_i`, `ε_i = 1` for `ε i = true` and `ε_i = -1` for `ε i = false`; the printed `ω_i` is `(1/2) • ω i`. -/
noncomputable def zw (χ : Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (ε : B → Bool) (i : B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  ROTCM.rotL B ((if ε i then 1 else -1) * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) ((1 / 2 : ℝ) • ω i, 0)

/-- The `2n` vectors of the pair `(A, A')` are the `ω_i` and the `ζ^(ε_i) ω_i`. -/
def Sgn (χ : Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (ε : B → Bool) : Prop :=
  (Vs A A').ncard = 2 * Fintype.card B ∧ Set.InjOn (rv χ m) (Vs A A') ∧
    rv χ m '' Vs A A' = (Set.range fun i => (((1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ))) ∪ Set.range (zw χ m ω ε)

end Defs

section Clauses

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}

/-- Lemma 11.9. `v = ∑ c_j d_{x_j}`, `c_j ≥ 0`, `s ≤ t_{x_j} ≤ s + h - 1`; `(Z, e)` is the canonical decomposition of `v` in the window of frame `s`; `y` is any place. -/
def PIECES (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (s : ℤ) (ι : Type) (J : Finset ι) (c : ι → ℝ) (x : ι → ℤ × B) (Z : Finset (ℤ × B)) (e : ℤ × B → ℝ) (y : ℤ × B),
    (∀ j ∈ J, 0 ≤ c j) → (∀ j ∈ J, Pl χ (x j) ∧ s ≤ (x j).1 ∧ (x j).1 ≤ s + χ.order - 1) → Can χ ω s (∑ j ∈ J, c j • dd χ (x j)) Z e → Pl χ y →
      ((∀ j ∈ J, ip M (dd χ (x j)) (ll χ ω y) ≤ 0) → ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) ≤ 0) ∧
      ((∀ j ∈ J, 0 ≤ ip M (dd χ (x j)) (ll χ ω y)) → ∀ z ∈ Z, 0 ≤ ip M (dd χ z) (ll χ ω y)) ∧
      ((∀ j ∈ J, ip M (dd χ (x j)) (ll χ ω y) = 0) → ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) = 0)

/-- The setting of 11.11 to 11.15 for the clusters `C`, `D` of a linked pair: each lift `b` of `D` has exactly one vector `b~`; `ϱ` is injective on `V_s`; the projections of `V_s`
onto `V_{s+1}` and `V_{s-1}` exist, are unique, and are the maps `upm` and `dnm` on `ϱ(V_s)`. -/
def CUTS (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  (∀ b ∈ D, ∃! w, Tl χ m C b w) ∧
  ∀ s : ℤ, Set.InjOn (Rh χ) (Cut χ m C D s) ∧
    ∀ w ∈ Cut χ m C D s, (∃! u, Prj χ m C D (s + 1) w u) ∧ (∀ u, Prj χ m C D (s + 1) w u → Rh χ u = upm χ ω D s (Rh χ w)) ∧
      (∃! u, Prj χ m C D (s - 1) w u) ∧ ∀ u, Prj χ m C D (s - 1) w u → Rh χ u = dnm χ ω C s (Rh χ w)

/-- Lemma 11.11 (1), (2), (3). `a⁺ = (t_a + 2, i)` and `x[-1] = hk cs χ st (-1) x`. -/
def MX (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  ∀ (s : ℤ) (x : ℤ × B), Xm χ ω m C D s x →
    ((∀ a ∈ C, a.1 = s - χ.order - 1 → ip M (dd χ x) (ll χ ω (a.1 + 2, a.2)) = 0) ∧ ∀ b ∈ D, b.1 = s + χ.order ∨ b.1 = s + χ.order + 1 → ip M (dd χ x) (ll χ ω b) = 0) ∧
    dd χ x ∈ VV χ m C D s ∧
    (x.1 = s → x ∈ D ∧ upm χ ω D s (dd χ x) = 0) ∧ (x.1 = s + χ.order - 1 → hk cs χ st (-1) x ∈ C ∧ dnm χ ω C s (dd χ x) = 0)

open Classical in
def MCONES (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  (∀ (s : ℤ) (v : B →₀ ℝ), ∃ Z e, Can χ ω s v Z e) ∧
  (∀ (s : ℤ) (x : ℤ × B), Xm χ ω m C D s x →
    (s + 1 ≤ x.1 → (∃ n : B → ℝ, (∀ j, 0 ≤ n j) ∧ upm χ ω D s (dd χ x) = dd χ x + ∑ j, if (s, j) ∈ D then n j • dd χ (s, j) else 0) ∧
      ∀ Z e, Can χ ω s (upm χ ω D s (dd χ x)) Z e → ∀ z ∈ Z, Xm χ ω m C D (s + 1) z ∧ ∀ b ∈ D, b.1 = s → ip M (dd χ z) (ll χ ω (b.1 + 2, b.2)) = 0) ∧
    (x.1 ≤ s + χ.order - 2 → (∃ n : B → ℝ, (∀ j, 0 ≤ n j) ∧ dnm χ ω C s (dd χ x) = dd χ x + ∑ j, if (s - 1, j) ∈ C then n j • dd χ (hk cs χ st 1 (s - 1, j)) else 0) ∧
      ∀ Z e, Can χ ω s (dnm χ ω C s (dd χ x)) Z e → ∀ z ∈ Z, Xm χ ω m C D (s - 1) z)) ∧
  ∀ (s : ℤ) (v : B →₀ ℝ), Km χ ω m C D s v → Km χ ω m C D (s + 1) (upm χ ω D s v) ∧ Km χ ω m C D (s - 1) (dnm χ ω C s v)

/-- Lemma 11.13: the cone `K_s` spans `V_s`. -/
def MSPAN (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  ∀ s : ℤ, Submodule.span ℝ {v | Km χ ω m C D s v} = VV χ m C D s

/-- `p` is the positive eigenvector `(ρ_i)` of `Γ`. -/
def Perr (χ : Bicolouring cs) (p : B → ℝ) : Prop := (∀ i, 0 < p i) ∧ (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p

/-- The setting of 11.14 and 11.15: `(ρ_i)` exists; for `q > 0` the angle `η` exists; for each such angle `φ_1` and `φ_2` are positive on `[1, h]`, and for `ν = 1, 2` the minimum in the
definition of `W^ν_s(v)`, `v ≥ 0` in frame `s`, exists, is positive for `v ≠ 0`, and `W^ν_s` is sublinear. -/
def WEIGHTS (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  (∃ p, Perr χ p) ∧ (∀ q : ℝ, 0 < q → ∃ η, Eta χ.order q η) ∧
  ∀ (p : B → ℝ) (q η : ℝ), Perr χ p → Eta χ.order q η → ∀ φ : ℝ → ℝ, φ = ph1 η ∨ φ = ph2 q η →
    (∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) ∧ ∀ s : ℤ,
      (∀ v, Nonneg χ ω s v → IsLeast {r | ExpW χ p φ s v r} (WtW χ p φ s v) ∧ (v ≠ 0 → 0 < WtW χ p φ s v) ∧ ∀ r : ℝ, 0 ≤ r → WtW χ p φ s (r • v) = r * WtW χ p φ s v) ∧
      ∀ v v', Nonneg χ ω s v → Nonneg χ ω s v' → WtW χ p φ s (v + v') ≤ WtW χ p φ s v + WtW χ p φ s v'

/-- Lemma 11.14 (1), (2). -/
def MMONO (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (p : B → ℝ) (q η : ℝ), Perr χ p → Eta χ.order q η → ∀ (s : ℤ) (v v' : B →₀ ℝ), Btw cs χ ω s v' v →
    ((∀ y, Pl χ y → y.1 = s + 1 → ip M v' (ll χ ω y) = ip M v (ll χ ω y)) → WtW χ p (ph2 q η) s v' ≤ WtW χ p (ph2 q η) s v) ∧
    ((∀ y, Pl χ y → y.1 = s → ip M v' (ll χ ω y) = ip M v (ll χ ω y)) → WtW χ p (ph1 η) s v' ≤ WtW χ p (ph1 η) s v)

/-- Proposition 11.15. -/
def MCONTRACT (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) : Prop :=
  ∀ (p : B → ℝ) (q η : ℝ), Perr χ p → Eta χ.order q η → ∀ (s : ℤ) (v : B →₀ ℝ), Km χ ω m C D s v →
    WtW χ p (ph2 q η) s v + q * WtW χ p (ph2 q η) (s - 1) (dnm χ ω C s v) ≤ (1 + q ^ 2 + 2 * q * Real.cos η) * WtW χ p (ph1 η) s v ∧
    WtW χ p (ph1 η) s v + q * WtW χ p (ph1 η) (s + 1) (upm χ ω D s v) ≤ WtW χ p (ph2 q η) s v

/-- Lemma 11.20. `N` is the set of all lifts of `n - 1` pairwise compatible `m`-labels (it has `n - 1` places in the window `[0, L - 1]`); `f` is the map `b ↦ b_1`; `g e` is `c_e`. -/
def MNEXT (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ N : Set (ℤ × B), Comp χ ω st m N → {x ∈ N | 0 ≤ x.1 ∧ x.1 < per χ m}.ncard + 1 = Fintype.card B →
    ∃ f : ℤ × B → ℤ × B, (∀ b, Cpl χ ω st m N b → Cpl χ ω st m N (f b) ∧ b.1 + 2 ≤ (f b).1 ∧ (f b).1 ≤ b.1 + χ.order ∧
        ∃ (c : ℝ) (g : (ℤ × B) →₀ ℝ), 0 < c ∧ (∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < (f b).1) ∧
          c • dd χ (f b) = -dd χ b + g.sum (fun e r => r • dd χ e) ∧ ip M (dd χ b) (ll χ ω (f b)) = -1 / c) ∧
      Set.BijOn f {b | Cpl χ ω st m N b} {b | Cpl χ ω st m N b}

/-- The formula (mrays) for the vectors of a vertex: it does not depend on the lift. -/
def MRAYS (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ (x : ℤ × B) (g : W) (b : Bool), Pl χ x → rv χ m (b, cls χ st m x (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x))) =
    ROTCM.rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (F16.CoxeterSystem.geometricRepresentation cs g (ll χ ω x), 0)

/-- Proposition 11.22. A wall of `τ(A, A')` belongs to the `2n - 1` vertices different from one vertex `a`. The maximal cones with these vertices are `τ(A, A')` and exactly one other
cone `τ(E, E')`; its last vertex is `e`; the wall spans the hyperplane `ker ℓ`, and the two cones are in `ℓ ≥ 0` and in `ℓ ≤ 0`, with `ℓ > 0` at `a` and `ℓ < 0` at `e`. -/
def MWALLS (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  ∀ C D A A', LkP χ ω st m C D A A' → (Vs A A').ncard = 2 * Fintype.card B ∧ ∀ a ∈ Vs A A',
    ∃ C₁ D₁ E E' e, LkP χ ω st m C₁ D₁ E E' ∧ e ∉ Vs A A' ∧ Vs E E' = insert e (Vs A A' \ {a}) ∧
      (∀ C₂ D₂ F F', LkP χ ω st m C₂ D₂ F F' → Vs A A' \ {a} ⊆ Vs F F' → (F = A ∧ F' = A') ∨ (F = E ∧ F' = E')) ∧
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, LinearMap.ker ℓ = Submodule.span ℝ (rv χ m '' (Vs A A' \ {a})) ∧ 0 < ℓ (rv χ m a) ∧ ℓ (rv χ m e) < 0 ∧
        (∀ z ∈ Cn χ m (Vs A A'), 0 ≤ ℓ z) ∧ ∀ z ∈ Cn χ m (Vs E E'), ℓ z ≤ 0

/-- Lemma 11.24: the first case, the second case, and the first case for `t = 0`. -/
def MORTH (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) : Prop :=
  ∀ (x : ℤ × B) (t : ℤ), Pl χ x →
    ((∀ y, Pl χ y → y.1 = t → ip M (dd χ y) (ll χ ω x) = 0) → x.1 ≡ t + 1 [ZMOD χ.order]) ∧
    ((∀ y, Pl χ y → y.1 = t → ip M (dd χ x) (ll χ ω y) = 0) → x.1 ≡ t - 1 [ZMOD χ.order]) ∧
    ((∀ y, Pl χ y → y.1 = 0 → ip M (dd χ y) (ll χ ω x) = 0) → ∃ (j : B) (k : ℤ), Pl χ (1, j) ∧ x = hk cs χ st k (1, j))

/-- Lemma 11.25. The printed `ω_i` is `(1/2) • ω i`. -/
def MSTAR (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) : Prop :=
  (∀ C D A A', LkP χ ω st m C D A A' → ∀ c : B → ℝ, (∀ i, 0 < c i) → ((∑ i, c i • (1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ Cn χ m (Vs A A') → ∃ ε, Sgn χ m ω A A' ε) ∧
  ∀ C D A A' C' D' E E' ε, LkP χ ω st m C D A A' → LkP χ ω st m C' D' E E' → Sgn χ m ω A A' ε → Sgn χ m ω E E' ε → A = E ∧ A' = E'

def UNIT_VIII11C : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∀ ω : B → B →₀ ℝ, IsFundamentalWeights M ω → ∀ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) →
      ∀ m : ℕ, 2 ≤ m →
        PIECES χ ω ∧
        (∀ C D A A', LkP χ ω st m C D A A' → CUTS χ ω m C D ∧ MX χ ω st m C D ∧ MCONES χ ω st m C D ∧ MSPAN χ ω m C D ∧ MCONTRACT χ ω m C D) ∧
        WEIGHTS χ ω ∧ MMONO χ ω ∧ MNEXT χ ω st m ∧ MRAYS χ ω st m ∧ MWALLS χ ω st m ∧ MORTH χ ω st ∧ MSTAR χ ω st m

end Clauses

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "sg" => FUSSPL.sgv

theorem per_eq (m : ℕ) : per χ m = FUSSP1.per χ m := rfl

theorem per_pos : 0 < per χ m := by unfold per; positivity

include hM in
theorem h2 : (2 : ℤ) ≤ χ.order := by exact_mod_cast SGINST.two_le_order cs χ hM

include hM in
theorem per_ge (hm : 2 ≤ m) : 2 * (χ.order : ℤ) + 2 ≤ per χ m := by
  unfold per
  have h := h2 cs χ hM
  have : (2 : ℤ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- the sign as a number -/
theorem sg_ex (n : ℤ) : ∃ r : ℝ, r * r = 1 ∧ ∀ y : B →₀ ℝ, sg n y = r • y := by
  by_cases h : Even n
  · exact ⟨1, by norm_num, fun y => by rw [FUSSPL.sgv_even h, one_smul]⟩
  · exact ⟨-1, by norm_num, fun y => by rw [FUSSPL.sgv_odd h, neg_one_smul]⟩

theorem ip_smul' (r : ℝ) (u v : B →₀ ℝ) : ip M u (r • v) = r * ip M u v := by rw [ip_symm, ip_smul, ip_symm]

include hst in
theorem hk_succ (n : ℤ) (x : ℤ × B) : hk cs χ st (n + 1) x = ((hk cs χ st n x).1 + χ.order, st (hk cs χ st n x).2) := by
  unfold hk
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  by_cases h : Even n
  · rw [if_pos h, if_neg (by rw [Int.even_add_one]; exact not_not.2 h)]
  · rw [if_neg h, if_pos (by rw [Int.even_add_one]; exact h), st_inv cs hst x.2]

theorem hk_zero (x : ℤ × B) : hk cs χ st 0 x = x := by unfold hk; exact Prod.ext (by simp) (by simp)

include hM hω hst in
theorem hk_all (n : ℤ) (x : ℤ × B) : (Pl χ x → Pl χ (hk cs χ st n x)) ∧ dd χ (hk cs χ st n x) = sg n (dd χ x) ∧ ll χ ω (hk cs χ st n x) = sg n (ll χ ω x) := by
  have up : ∀ (n : ℤ) (v : B →₀ ℝ), sg (n + 1) v = -sg n v := fun n v => by
    by_cases h : Even n
    · rw [FUSSPL.sgv_even h, FUSSPL.sgv_odd (by rw [Int.even_add_one]; exact not_not.2 h)]
    · rw [FUSSPL.sgv_odd h, FUSSPL.sgv_even (by rw [Int.even_add_one]; exact h), neg_neg]
  induction n using Int.induction_on with
  | zero => rw [hk_zero, FUSSPL.sgv_even (by simp), FUSSPL.sgv_even (by simp)]; exact ⟨id, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, c⟩ := ih
    rw [hk_succ cs χ hst, up, up, dd_h cs χ hM hst, ll_h cs χ hM hω hst, b, c]
    exact ⟨fun h => pl_h cs χ hM hst (a h), rfl, rfl⟩
  | pred n ih =>
    have e : hk cs χ st (-(n : ℤ)) x = ((hk cs χ st (-(n : ℤ) - 1) x).1 + χ.order, st (hk cs χ st (-(n : ℤ) - 1) x).2) := by
      rw [← hk_succ cs χ hst, sub_add_cancel]
    have u := fun v => up (-(n : ℤ) - 1) v
    simp only [sub_add_cancel] at u
    rw [e, dd_h cs χ hM hst, ll_h cs χ hM hω hst, u, u] at ih
    obtain ⟨a, b, c⟩ := ih
    refine ⟨fun h => ?_, neg_injective b, neg_injective c⟩
    have := pl_hb cs χ hM hst (a h)
    rw [add_sub_cancel_right, st_inv cs hst] at this
    exact this

theorem two_all (k : ℤ) (x : ℤ × B) : (Pl χ x → Pl χ (x.1 + 2 * k, x.2)) ∧ dd χ (x.1 + 2 * k, x.2) = ρ (gam χ ^ k) (dd χ x) ∧ ll χ ω (x.1 + 2 * k, x.2) = ρ (gam χ ^ k) (ll χ ω x) := by
  have e : ∀ (k t : ℤ), Fs χ (t + 2 * k) = gam χ ^ k * Fs χ t := by
    intro k t
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [show t + 2 * ((n : ℤ) + 1) = t + 2 * n + 2 by ring, Fs_two, ih, ← mul_assoc, ← zpow_one_add, add_comm]
    | pred n ih =>
      have := Fs_two cs χ (t + 2 * (-(n : ℤ) - 1))
      rw [show t + 2 * (-(n : ℤ) - 1) + 2 = t + 2 * -(n : ℤ) by ring, ih] at this
      rw [show (-(n : ℤ) - 1) = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, mul_assoc, show (-1 + -(n : ℤ)) = (-(n : ℤ) - 1) by ring, this, inv_mul_cancel_left]
  refine ⟨fun h => ?_, ?_, ?_⟩
  · unfold Pl at h ⊢; rw [h]; dsimp only; congr 1; rw [Int.add_mul_emod_self_left]
  · unfold dd; dsimp only; rw [e, mulA]
  · unfold ll; dsimp only; rw [e, mulA]

theorem shk_hk (k : ℤ) (x : ℤ × B) : FUSSPL.shk χ st m k x = ((hk cs χ st (m * k) x).1 + 2 * k, (hk cs χ st (m * k) x).2) := by
  unfold FUSSPL.shk hk; exact Prod.ext (by dsimp only; ring) rfl

theorem shk_fst (k : ℤ) (x : ℤ × B) : (FUSSPL.shk χ st m k x).1 = x.1 + k * per χ m := rfl

include hM hω hst in
theorem shk_pl {x : ℤ × B} (h : Pl χ x) (k : ℤ) : Pl χ (FUSSPL.shk χ st m k x) := by
  rw [shk_hk]; exact (two_all (ω := ω) cs χ k _).1 ((hk_all cs χ hM hω hst _ x).1 h)

include hM hω hst in
theorem shk_dd (k : ℤ) (x : ℤ × B) : dd χ (FUSSPL.shk χ st m k x) = sg (m * k) (ρ (gam χ ^ k) (dd χ x)) := by
  rw [shk_hk, (two_all (ω := ω) cs χ k _).2.1, (hk_all cs χ hM hω hst _ x).2.1, FUSSPL.sgv_map]

include hM hω hst in
theorem shk_ll (k : ℤ) (x : ℤ × B) : ll χ ω (FUSSPL.shk χ st m k x) = sg (m * k) (ρ (gam χ ^ k) (ll χ ω x)) := by
  rw [shk_hk, (two_all (ω := ω) cs χ k _).2.2, (hk_all cs χ hM hω hst _ x).2.2, FUSSPL.sgv_map]

include hst in
theorem shk_shk (a b : ℤ) (x : ℤ × B) : FUSSPL.shk χ st m a (FUSSPL.shk χ st m b x) = FUSSPL.shk χ st m (a + b) x := by
  unfold FUSSPL.shk
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  by_cases ha : Even ((m : ℤ) * a) <;> by_cases hb : Even ((m : ℤ) * b) <;> have := Int.even_add (m := (m : ℤ) * a) (n := (m : ℤ) * b) <;>
    rw [← mul_add] at this <;> simp [ha, hb, this, st_inv cs hst x.2]

theorem shk_zero (x : ℤ × B) : FUSSPL.shk χ st m 0 x = x := by unfold FUSSPL.shk; exact Prod.ext (by simp) (by simp)

include hM hω hst in
theorem shk_bk (k : ℤ) (x y : ℤ × B) : ip M (dd χ (FUSSPL.shk χ st m k x)) (ll χ ω (FUSSPL.shk χ st m k y)) = ip M (dd χ x) (ll χ ω y) := by
  obtain ⟨r, h1, h2⟩ := sg_ex (B := B) ((m : ℤ) * k)
  rw [shk_dd cs χ hM hω hst, shk_ll cs χ hM hω hst, h2, h2, ip_smul, ip_smul', ip_rep, ← mul_assoc, h1, one_mul]

include hM hω hst in
/-- the vector `l` at the time `L` later, and at the time 2 later -/
theorem ll_L : ∃ r : ℝ, r * r = 1 ∧ (∀ y : ℤ × B, ll χ ω (FUSSPL.shk χ st m 1 y) = r • ll χ ω (y.1 + 2, y.2)) ∧ ∀ y : ℤ × B, dd χ (FUSSPL.shk χ st m 1 y) = r • ρ (gam χ) (dd χ y) := by
  obtain ⟨r, h1, h2⟩ := sg_ex (B := B) ((m : ℤ) * 1)
  exact ⟨r, h1, fun y => by rw [shk_ll cs χ hM hω hst, h2, zpow_one, ll_2], fun y => by rw [shk_dd cs χ hM hω hst, h2, zpow_one]⟩

include hM hω hst in
theorem e4z {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) : ip M (dd χ x) (ll χ ω (FUSSPL.shk χ st m 1 y)) = 0 ↔ ip M (dd χ y) (ll χ ω x) = 0 := by
  obtain ⟨r, h1, h2, -⟩ := ll_L (m := m) cs χ hM hω hst
  have hr : r ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  rw [h2, ip_smul', n4b cs χ hM hω hx hy]
  constructor
  · intro h; have := (mul_eq_zero.1 h).resolve_left hr; linarith
  · intro h; rw [h]; ring

/-- the lift in a given window -/
theorem shk_win (t : ℤ) (x : ℤ × B) : ∃ k : ℤ, t ≤ (FUSSPL.shk χ st m k x).1 ∧ (FUSSPL.shk χ st m k x).1 < t + per χ m := by
  have hp := per_pos (m := m) cs χ
  refine ⟨-((x.1 - t) / per χ m), ?_⟩
  rw [shk_fst]
  have a := Int.emod_nonneg (x.1 - t) hp.ne'
  have b := Int.emod_lt_of_pos (x.1 - t) hp
  have c := Int.emod_add_mul_ediv (x.1 - t) (per χ m)
  constructor <;> nlinarith

/-- roots of the moved frames -/
theorem rt_dd (x : ℤ × B) : SGINST.rt cs χ x.1 x.2 = ρ (χ.prod false) (dd χ x) := (kd cs χ x).symm

include hM hω hst in
theorem rt_shk (k : ℤ) (x : ℤ × B) : SGINST.rt cs χ (FUSSPL.shk χ st m k x).1 (FUSSPL.shk χ st m k x).2 = (FUSSP1.tw cs χ hM m).S k (SGINST.rt cs χ x.1 x.2) := by
  rw [rt_dd, shk_dd cs χ hM hω hst, FUSSP1.tw_apply, rt_dd]
  have hK := HXT190.colour_prod_sq cs χ false
  have e : ρ (SGINST.cox cs χ ^ k) (ρ (χ.prod false) (dd χ x)) = ρ (χ.prod false) (ρ (gam χ ^ k) (dd χ x)) := by
    rw [← mulA, ← mulA]
    congr 2
    have h := FUSSFAN.conj_zp (a := χ.prod true) hK k
    unfold SGINST.cox gam
    rw [← h, mul_assoc (χ.prod false * _), hK, mul_one]
  rw [e]
  have hs : ∀ v : B →₀ ℝ, sg ((m : ℤ) * k) v = (((-1 : ℝ) ^ m) ^ k) • v := fun v => by
    by_cases h : Even ((m : ℤ) * k)
    · rw [FUSSPL.sgv_even h, ← zpow_natCast, ← zpow_mul, h.neg_one_zpow, one_smul]
    · rw [FUSSPL.sgv_odd h, ← zpow_natCast, ← zpow_mul, (Int.not_even_iff_odd.1 h).neg_one_zpow, neg_one_smul]
  rw [hs, map_smul]

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "GG" => SGINST.gal cs χ hM

local notation "SH" => FUSSPL.shk χ st m

noncomputable def pr (x : ℤ × B) : ℤ × (B →₀ ℝ) := (x.1, SGINST.rt cs χ x.1 x.2)

theorem pr_pl {x : ℤ × B} (hx : Pl χ x) : FUSSP1.IsPl cs χ (pr cs χ x) := ⟨x.2, hx, rfl⟩

theorem pr_inj {x y : ℤ × B} (h : pr cs χ x = pr cs χ y) : x = y := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact place_eq cs χ h1 h2

theorem pl_pr {p : ℤ × (B →₀ ℝ)} (h : FUSSP1.IsPl cs χ p) : ∃ x, Pl χ x ∧ pr cs χ x = p := by
  obtain ⟨i, h1, h2⟩ := h
  exact ⟨(p.1, i), h1, Prod.ext rfl h2.symm⟩

include hM hω in
theorem pr_gf {x y : ℤ × B} (hy : Pl χ y) : ip M (dd χ x) (ll χ ω y) = 2 * M.geometricForm (pr cs χ x).2 (FUSSP1.lw χ (pr cs χ y)) := by
  rw [ipdl cs χ hM hω hy, FUSSP1.B_eq, F16.Glue.geometricForm_comm]; rfl

include hM hω hst in
theorem pr_shk (k : ℤ) (x : ℤ × B) : pr cs χ (SH k x) = FUSSP1.sh cs χ m k (pr cs χ x) := Prod.ext rfl (rt_shk cs χ hM hω hst k x)

/-- the set of the lifts of the labels of a list -/
def Of (m : ℕ) (z : B → ℤ × (B →₀ ℝ)) : Set (ℤ × B) := {x | Pl χ x ∧ SGINST.rt cs χ x.1 x.2 ∈ FUSSP1.lf cs χ hM m z x.1}

variable (hm1 : 1 ≤ m)

theorem lf_clu {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) : MGAL.MClu (GG) (per χ m) ((-1 : ℝ) ^ m) (FUSSP1.lf cs χ hM m z) :=
  MGAL.clu_lft (FUSSP1.per_pos cs χ m) (FUSSP1.eps_ne m) (hz.bs cs χ hM m)

include hM hω hst in
theorem of_comp {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) : Comp χ ω st m (Of cs χ hM m z) := by
  have hC := lf_clu cs χ hM hz
  refine ⟨fun x hx => ⟨hx.1, fun k => ⟨shk_pl cs χ hM hω hst hx.1 k, ?_⟩⟩, fun x hx y hy hne h0 h1 => ?_⟩
  · obtain ⟨i, j, h1, h2⟩ := (FUSSP1.mem_lf cs χ hM hz).1 hx.2
    refine (FUSSP1.mem_lf cs χ hM hz).2 ⟨i, k + j, ?_, ?_⟩
    · rw [shk_fst, h1, per_eq]; ring
    · rw [rt_shk cs χ hM hω hst, h2, (FUSSP1.tw cs χ hM m).add]
  · rw [ipdl cs χ hM hω hx.1]
    rcases eq_or_lt_of_le h0 with h | h
    · refine (GG).wt_orth (hC.sub _ hx.2) ?_ fun e => hne (place_eq cs χ (by omega) e)
      have h7 := hC.sub _ hy.2; have h8 : y.1 = x.1 := by omega
      have h9 := h7; rw [h8] at h9 ⊢; exact h9
    · exact hC.van _ _ _ _ hy.2 hx.2 (by omega) (by omega)

include hM hω hst in
theorem of_span {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) (t : ℤ) (v : B →₀ ℝ)
    (h : ∀ a ∈ Of cs χ hM m z, t ≤ a.1 → a.1 < t + per χ m → ip M v (ll χ ω a) = 0) : v = 0 := by
  have hC := lf_clu cs χ hM hz
  have h1 := hC.span t (ρ (χ.prod false) v) fun s h1 h2 a ha => by
    obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hC.sub _ ha)
    have := h (s, i) ⟨hi, ha⟩ h1 h2
    rwa [ipv cs χ hM hω (y := (s, i)) hi] at this
  rw [← c0c0 cs χ v, h1, map_zero]

include hM hω in
theorem dd_ne {x : ℤ × B} (hx : Pl χ x) : dd χ x ≠ 0 := fun h => by
  have := n1e cs χ hM hω hx hx rfl
  rw [h] at this; unfold ip at this; simp at this

include hM hω hst in
theorem of_mcl {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) : MCl χ ω st m (Of cs χ hM m z) := by
  refine ⟨of_comp cs χ hM hω hst hz, fun C' hC' hs => Set.Subset.antisymm (fun x hx => ?_) hs⟩
  by_contra hn
  refine dd_ne cs χ hM hω (hC'.1 x hx).1 (of_span cs χ hM hω hst hz x.1 _ fun a ha h1 h2 => ?_)
  exact hC'.2 a (hs ha) x hx (fun e => hn (e ▸ ha)) (by omega) (by omega)

open Classical in
include hM hω hst hm1 in
theorem comp_sub {C : Set (ℤ × B)} (hC : Comp χ ω st m C) : ∃ z, FUSSP1.Lst cs χ m z ∧ C ⊆ Of cs χ hM m z := by
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ hm1
  let C0 : Finset (ℤ × B) := (Finset.Icc 0 (per χ m) ×ˢ Finset.univ).filter fun x => x ∈ C ∧ x.1 < per χ m
  have m0 : ∀ x, x ∈ C0 ↔ x ∈ C ∧ 0 ≤ x.1 ∧ x.1 < per χ m := fun x => by
    simp only [C0, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨c, a, d⟩
    · rintro ⟨c, a, d⟩; exact ⟨⟨a, d.le⟩, c, d⟩
  have h1 := hV.win (C0.image (pr cs χ)) 0 1 ?_ ?_
  · obtain ⟨f, hf, hs, hc⟩ := hV.pure _ h1
    obtain ⟨z, u, hz, rfl⟩ := (hV.full f).1 ⟨hf, hc⟩
    refine ⟨z, hz, fun x hx => ⟨(hC.1 x hx).1, ?_⟩⟩
    obtain ⟨k, k1, k2⟩ := shk_win (st := st) (m := m) cs χ 0 x
    have hy := (hC.1 x hx).2 k
    have hy0 := (m0 _).2 ⟨hy, k1, by linarith⟩
    have hs' := hs
    simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_univ, true_and] at hs'
    obtain ⟨i, hi⟩ := hs' ⟨_, ⟨_, hy0, rfl⟩, rfl⟩
    have hl : FUSSP1.IsLbl cs χ m (pr cs χ (SH k x)) := ⟨pr_pl cs χ (hC.1 _ hy).1, k1, by rw [← per_eq]; exact ((m0 _).1 hy0).2.2⟩
    obtain ⟨j, e1, -⟩ := (hV.eqv _ (z i) hl.1 (hz.lbl i).1 1 u).1 hi.symm
    have e2 := (FUSSP1.same_lbl cs χ m hl (hz.lbl i) e1).2
    have hx' : x = SH (-k) (SH k x) := by rw [shk_shk cs χ hst, neg_add_cancel, shk_zero]
    refine (FUSSP1.mem_lf cs χ hM hz).2 ⟨i, -k, ?_, ?_⟩
    · rw [e2]; change x.1 = (SH k x).1 + _; rw [shk_fst, ← per_eq]; ring
    · rw [e2]
      conv_lhs => rw [hx']
      exact rt_shk cs χ hM hω hst (-k) _
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := (m0 x).1 hx
    exact ⟨pr_pl cs χ (hC.1 x this.1).1, this.2.1, by rw [zero_add]; exact this.2.2⟩
  · intro y hy y' hy' hne hle
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy'
    have a := (m0 x).1 hx
    have a' := (m0 x').1 hx'
    have := hC.2 x' a'.1 x a.1 (fun e => hne (by rw [e])) (by have : x.1 ≤ x'.1 := hle; omega) (by omega)
    rw [pr_gf cs χ hM hω (hC.1 x' a'.1).1] at this
    linarith

include hM hω hst hm1 in
theorem mcl_lst {C : Set (ℤ × B)} (hC : MCl χ ω st m C) : ∃ z, FUSSP1.Lst cs χ m z ∧ C = Of cs χ hM m z := by
  obtain ⟨z, hz, h⟩ := comp_sub cs χ hM hω hst hm1 hC.1
  exact ⟨z, hz, (hC.2 _ (of_comp cs χ hM hω hst hz) h).symm⟩

/-- the place of a letter of the list -/
theorem of_list {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) (i : B) : ∃ x ∈ Of cs χ hM m z, pr cs χ x = z i := by
  obtain ⟨x, h1, h2⟩ := pl_pr cs χ (hz.lbl i).1
  refine ⟨x, ⟨h1, (FUSSP1.mem_lf cs χ hM hz).2 ⟨i, 0, ?_, ?_⟩⟩, h2⟩
  · rw [← h2]; simp [pr]
  · rw [(FUSSP1.tw cs χ hM m).zero, ← h2]; rfl

theorem of_win {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) {x : ℤ × B} (hx : x ∈ Of cs χ hM m z) (h0 : 0 ≤ x.1) (h1 : x.1 < per χ m) : ∃ i, pr cs χ x = z i := by
  obtain ⟨i, k, h2, h3⟩ := (FUSSP1.mem_lf cs χ hM hz).1 hx.2
  have e : z i = pr cs χ x := by
    have : pr cs χ x = FUSSP1.sh cs χ m k (z i) := Prod.ext h2 h3
    exact ((FUSSP1.same_lbl cs χ m (hz.lbl i) ⟨pr_pl cs χ hx.1, h0, h1⟩ this).2).symm
  exact ⟨i, e.symm⟩

/-- the number of labels of a list -/
theorem of_card {z : B → ℤ × (B →₀ ℝ)} (hz : FUSSP1.Lst cs χ m z) : {x ∈ Of cs χ hM m z | 0 ≤ x.1 ∧ x.1 < per χ m}.ncard = Fintype.card B := by
  choose f hf hf' using of_list cs χ hM hz
  have e : {x ∈ Of cs χ hM m z | 0 ≤ x.1 ∧ x.1 < per χ m} = Set.range f := by
    ext x; constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨i, hi⟩ := of_win cs χ hM hz h1 h2 h3
      exact ⟨i, pr_inj cs χ (by rw [hf', hi])⟩
    · rintro ⟨i, rfl⟩
      have := hz.lbl i
      rw [← hf' i] at this
      exact ⟨hf i, this.2.1, this.2.2⟩
  have hi : Function.Injective f := fun i j h => hz.inj (by rw [← hf', ← hf', h])
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ hi, Set.ncard_univ, Nat.card_eq_fintype_card]

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "GG" => SGINST.gal cs χ hM

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

include hst in
theorem hk_hk (a b : ℤ) (x : ℤ × B) : HK a (HK b x) = HK (a + b) x := by
  unfold hk
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  by_cases ha : Even a <;> by_cases hb : Even b <;> have := Int.even_add (m := a) (n := b) <;> simp [ha, hb, this, st_inv cs hst x.2]

theorem hk_fst (n : ℤ) (x : ℤ × B) : (HK n x).1 = x.1 + n * χ.order := rfl

include hM in
theorem ho : (0 : ℤ) < χ.order := by have := h2 cs χ hM; omega

include hM in
theorem hk_win (t : ℤ) (x : ℤ × B) : ∃ n : ℤ, t ≤ (HK n x).1 ∧ (HK n x).1 < t + χ.order := by
  have hp := ho cs χ hM
  refine ⟨-((x.1 - t) / χ.order), ?_⟩
  rw [hk_fst]
  have a := Int.emod_nonneg (x.1 - t) hp.ne'
  have b := Int.emod_lt_of_pos (x.1 - t) hp
  have c := Int.emod_add_mul_ediv (x.1 - t) χ.order
  constructor <;> nlinarith

include hM hω in
theorem pieces0 {s : ℤ} {v : B →₀ ℝ} {ι : Type} {J : Finset ι} {c : ι → ℝ} {x : ι → ℤ × B} (hc : ∀ j ∈ J, 0 ≤ c j) (hx : ∀ j ∈ J, x j ∈ Win χ s)
    (hv : v = ∑ j ∈ J, c j • dd χ (x j)) {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Can χ ω s v Z e) {y : ℤ × B} (hy : Pl χ y) (h1 : s + 1 ≤ y.1)
    (h2 : y.1 ≤ s + χ.order + 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : ∀ j ∈ J, ε * ip M (dd χ (x j)) (ll χ ω y) ≤ 0) : ∀ z ∈ Z, ε * ip M (dd χ z) (ll χ ω y) ≤ 0 := by
  obtain ⟨q, q1, q2⟩ := canon_fun cs χ hM hω hZ (slack_N cs χ hM hω hy h1 h2 hε)
  have q3 : q v ≤ 0 := by
    rw [hv, map_sum]
    refine Finset.sum_nonpos fun j hj => ?_
    rw [map_smul, smul_eq_mul]
    obtain ⟨p1, p2, p3⟩ := (mem_Win cs χ).1 (hx j hj)
    have := q2 _ p1 (by omega) (by omega)
    rw [u_eq cs χ hM hω hy ε, max_eq_right (h j hj)] at this
    exact mul_nonpos_of_nonneg_of_nonpos (hc j hj) this
  have h0 : ∀ z ∈ Z, 0 ≤ e z * max (ε * ip M (dd χ z) (ll χ ω y)) 0 := fun z hz => mul_nonneg (hZ.2.1 z hz).le (le_max_right _ _)
  intro z hz
  have q4 : ∑ z ∈ Z, e z * max (ε * ip M (dd χ z) (ll χ ω y)) 0 ≤ 0 := by
    refine le_trans (le_of_eq ?_) q3
    rw [q1]; exact Finset.sum_congr rfl fun z _ => by rw [u_eq cs χ hM hω hy ε]
  have q5 := (Finset.single_le_sum h0 hz).trans q4
  have q6 := le_of_mul_le_mul_left (q5.trans_eq (mul_zero (e z)).symm) (hZ.2.1 z hz)
  exact (le_max_left _ _).trans q6

include hM hω hst in
theorem pieces {s : ℤ} {v : B →₀ ℝ} {ι : Type} {J : Finset ι} {c : ι → ℝ} {x : ι → ℤ × B} (hc : ∀ j ∈ J, 0 ≤ c j) (hx : ∀ j ∈ J, x j ∈ Win χ s)
    (hv : v = ∑ j ∈ J, c j • dd χ (x j)) {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Can χ ω s v Z e) {y : ℤ × B} (hy : Pl χ y) :
    ((∀ j ∈ J, ip M (dd χ (x j)) (ll χ ω y) ≤ 0) → ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) ≤ 0) ∧
    ((∀ j ∈ J, 0 ≤ ip M (dd χ (x j)) (ll χ ω y)) → ∀ z ∈ Z, 0 ≤ ip M (dd χ z) (ll χ ω y)) ∧
    ((∀ j ∈ J, ip M (dd χ (x j)) (ll χ ω y) = 0) → ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) = 0) := by
  obtain ⟨n, n1, n2⟩ := hk_win cs χ hM (st := st) (s + 1) y
  obtain ⟨a1, -, a3⟩ := hk_all cs χ hM hω hst n y
  obtain ⟨r, r1, r2⟩ := sg_ex (B := B) n
  have hr : r = 1 ∨ r = -1 := mul_self_eq_one_iff.1 r1
  have e0 : ∀ ε z, (ε * r) * ip M (dd χ z) (ll χ ω (HK n y)) = ε * ip M (dd χ z) (ll χ ω y) := fun ε z => by
    rw [a3, r2, ip_smul', ← mul_assoc, mul_assoc ε, r1, mul_one]
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → (∀ j ∈ J, ε * ip M (dd χ (x j)) (ll χ ω y) ≤ 0) → ∀ z ∈ Z, ε * ip M (dd χ z) (ll χ ω y) ≤ 0 := by
    intro ε hε h z hz
    rw [← e0]
    refine pieces0 cs χ hM hω hc hx hv hZ (a1 hy) n1 (by omega) ?_ (fun j hj => by rw [e0]; exact h j hj) z hz
    rcases hε with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
  have k1 : (∀ j ∈ J, ip M (dd χ (x j)) (ll χ ω y) ≤ 0) → ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) ≤ 0 := fun h z hz => by
    have := key 1 (Or.inl rfl) (fun j hj => by rw [one_mul]; exact h j hj) z hz; rwa [one_mul] at this
  have k2 : (∀ j ∈ J, 0 ≤ ip M (dd χ (x j)) (ll χ ω y)) → ∀ z ∈ Z, 0 ≤ ip M (dd χ z) (ll χ ω y) := fun h z hz => by
    have := key (-1) (Or.inr rfl) (fun j hj => by linarith [h j hj]) z hz; linarith
  exact ⟨k1, k2, fun h z hz => le_antisymm (k1 (fun j hj => (h j hj).le) z hz) (k2 (fun j hj => (h j hj).ge) z hz)⟩

include hM hω hst in
theorem hk_zz (n : ℤ) (x y : ℤ × B) : (ip M (dd χ y) (ll χ ω (HK n x)) = 0 ↔ ip M (dd χ y) (ll χ ω x) = 0) ∧ (ip M (dd χ (HK n x)) (ll χ ω y) = 0 ↔ ip M (dd χ x) (ll χ ω y) = 0) := by
  obtain ⟨-, a2, a3⟩ := hk_all cs χ hM hω hst n x
  obtain ⟨r, r1, r2⟩ := sg_ex (B := B) n
  have hr : r ≠ 0 := fun h => by rw [h] at r1; norm_num at r1
  rw [a2, a3, r2, r2, ip_smul', ip_smul]
  exact ⟨mul_eq_zero_iff_left hr, mul_eq_zero_iff_left hr⟩

include hM hω hst in
theorem orth {x : ℤ × B} (hx : Pl χ x) (t : ℤ) :
    ((∀ y, Pl χ y → y.1 = t → ip M (dd χ y) (ll χ ω x) = 0) → (∃ k : ℤ, x.1 = t + 1 + k * χ.order) ∧
      (t = 0 → ∃ (j : B) (k : ℤ), Pl χ (1, j) ∧ x = HK k (1, j))) ∧
    ((∀ y, Pl χ y → y.1 = t → ip M (dd χ x) (ll χ ω y) = 0) → ∃ k : ℤ, x.1 = t - 1 + k * χ.order) := by
  have fr : ∀ {t : ℤ} {a : B →₀ ℝ}, a ∈ (GG).Fr t → ∃ i, Pl χ (t, i) ∧ SGINST.rt cs χ t i = a := fun ha => by obtain ⟨i, h1, h2⟩ := (SGINST.mem_Frm cs χ).1 ha; exact ⟨i, h1, h2.symm⟩
  have A : (∀ y, Pl χ y → y.1 = t → ip M (dd χ y) (ll χ ω x) = 0) → ∃ k : ℤ, x.1 = t + 1 + k * χ.order := by
    intro h
    obtain ⟨n, n1, n2⟩ := hk_win cs χ hM (st := st) (t + 1) x
    have hp := (hk_all cs χ hM hω hst n x).1 hx
    obtain ⟨k, hk⟩ := MGAL.later (G := GG) (mem_fr cs χ hM hp) (T := t) (by omega) fun a ha => by
      obtain ⟨i, hi, rfl⟩ := fr ha
      have := ((hk_zz cs χ hM hω hst n x (t, i)).1).2 (h (t, i) hi rfl)
      rwa [ipdl cs χ hM hω hp] at this
    rw [SGINST.gal_h, hk_fst] at hk
    exact ⟨k - n, by linear_combination hk⟩
  refine ⟨fun h => ⟨A h, fun h0 => ?_⟩, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := A h
    have hp := (hk_all cs χ hM hω hst (-k) x).1 hx
    have e : (HK (-k) x).1 = 1 := by rw [hk_fst, hk, h0]; ring
    refine ⟨(HK (-k) x).2, k, ?_, ?_⟩
    · rwa [← e]
    · rw [show ((1 : ℤ), (HK (-k) x).2) = HK (-k) x from Prod.ext e.symm rfl, hk_hk cs χ hst, add_neg_cancel, hk_zero]
  · obtain ⟨n, n1, n2⟩ := hk_win cs χ hM (st := st) (t - χ.order) x
    have hp := (hk_all cs χ hM hω hst n x).1 hx
    obtain ⟨k, hk⟩ := MGAL.earlier (G := GG) (mem_fr cs χ hM hp) (T := t) (by omega) fun a ha => by
      obtain ⟨i, hi, rfl⟩ := fr ha
      have := ((hk_zz cs χ hM hω hst n x (t, i)).2).2 (h (t, i) hi rfl)
      rwa [ipdl cs χ hM hω (y := (t, i)) hi] at this
    rw [SGINST.gal_h, hk_fst] at hk
    exact ⟨-k - n, by linear_combination hk⟩

theorem cls_eq {x x' : ℤ × B} {y y' : B →₀ ℝ} (h : cls χ st m x y = cls χ st m x' y') : ∃ k : ℤ, x = SH k x' := by
  have : (x, y) ∈ cls χ st m x y := ⟨0, by rw [shk_zero]; simp [FUSSPL.sgv_even]⟩
  rw [h] at this
  obtain ⟨k, hk⟩ := this
  exact ⟨k, congrArg Prod.fst hk⟩

include hst in
/-- each lift of a label of the facet is in the window -/
theorem fct_mem {C : Set (ℤ × B)} (hC : MCl χ ω st m C) (g : W) (s : ℤ) {a : ℤ × B} (ha : a ∈ C) : ∃ k, SH k a ∈ C ∧ cls χ st m (SH k a) (ρ g (ll χ ω (SH k a))) ∈ Fct χ ω st m C g s := by
  obtain ⟨k, k1, k2⟩ := shk_win (st := st) (m := m) cs χ s a
  exact ⟨k, (hC.1.1 a ha).2 k, _, (hC.1.1 a ha).2 k, k1, by omega, rfl⟩

include hM hω hst in
/-- the two conditions on the products of the lifts of a linked pair of facets -/
theorem lkp_ml {C D : Set (ℤ × B)} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (h : LkP χ ω st m C D A A') : ∀ a ∈ C, ∀ b ∈ D,
    (χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ per χ m - 1 → ip M (dd χ a) (ll χ ω b) = 0) ∧
    (1 ≤ a.1 - b.1 → a.1 - b.1 ≤ per χ m - χ.order - 1 → ip M (dd χ b) (ll χ ω a) = 0) := by
  obtain ⟨hC, hD, ⟨g, s, rfl⟩, ⟨g', s', rfl⟩, hl⟩ := h
  have key : ∀ a ∈ C, ∀ b ∈ D, χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ per χ m - 1 → ip M (dd χ a) (ll χ ω b) = 0 := by
    intro a ha b hb h1 h2
    obtain ⟨i, i1, i2⟩ := fct_mem cs χ hst hC g s ha
    obtain ⟨j, j1, j2⟩ := fct_mem cs χ hst hD g' s' hb
    obtain ⟨x, x', u, hx, hx', w1, w2, e1, e2, e3⟩ := hl _ i2 _ j2
    obtain ⟨p, hp⟩ := cls_eq cs χ e1.symm
    obtain ⟨r, hr⟩ := cls_eq cs χ e2.symm
    rw [shk_shk cs χ hst] at hp hr
    have q1 : x.1 = a.1 + (p + i) * per χ m := by rw [hp, shk_fst]
    have q2 : x'.1 = b.1 + (r + j) * per χ m := by rw [hr, shk_fst]
    have hL := per_pos (m := m) cs χ
    have ho := ho cs χ hM
    have q3 : r + j = p + i := by
      have a1 : (r + j - (p + i)) * per χ m < 1 * per χ m := by nlinarith
      have a2 : -1 * per χ m < (r + j - (p + i)) * per χ m := by nlinarith
      have := lt_of_mul_lt_mul_right a1 hL.le
      have := lt_of_mul_lt_mul_right a2 hL.le
      omega
    rcases e3 with e3 | e3
    · exfalso; rw [q1, q2, q3] at e3; omega
    · rwa [hp, hr, q3, shk_bk cs χ hM hω hst] at e3
  intro a ha b hb
  refine ⟨key a ha b hb, fun h1 h2 => ?_⟩
  have := key a ha (SH 1 b) ((hD.1.1 b hb).2 1) (by rw [shk_fst]; omega) (by rw [shk_fst]; omega)
  exact (e4z cs χ hM hω hst (hC.1.1 a ha).1 (hD.1.1 b hb).1).1 this

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

theorem Rh_single (x : ℤ × B) (r : ℝ) : Rh χ (Finsupp.single x r) = r • dd χ x := by unfold Rh; rw [Finsupp.linearCombination_single]

theorem ip_Rh (w : (ℤ × B) →₀ ℝ) (u : B →₀ ℝ) : ip M (Rh χ w) u = ∑ x ∈ w.support, w x * ip M (dd χ x) u := by
  unfold Rh; rw [Finsupp.linearCombination_apply, Finsupp.sum, ip_sum]; exact Finset.sum_congr rfl fun x _ => ip_smul _ _ _

theorem mem_As {C : Set (ℤ × B)} {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} : w ∈ As C I ↔ ∀ x, w x ≠ 0 → x ∈ C ∧ I x.1 := by
  unfold As; rw [Finsupp.mem_supported]; exact ⟨fun h x hx => h (Finsupp.mem_support_iff.2 hx), fun h x hx => h x (Finsupp.mem_support_iff.1 hx)⟩

variable {C D : Set (ℤ × B)}

include hM hω in
theorem late (hC : Comp χ ω st m C) {w : (ℤ × B) →₀ ℝ} {t : ℤ} (hw : w ∈ As C fun u => t ≤ u ∧ u ≤ t + LL - 1) {a : ℤ × B} (ha : a ∈ C) (h1 : t ≤ a.1) (h2 : a.1 ≤ t + LL - 1)
    (hl : ∀ x, w x ≠ 0 → x.1 ≤ a.1) : ip M (Rh χ w) (ll χ ω a) = w a := by
  rw [ip_Rh, Finset.sum_eq_single a]
  · rw [n1e cs χ hM hω (hC.1 a ha).1 (hC.1 a ha).1 rfl]; simp
  · intro x hx hne
    have h0 := Finsupp.mem_support_iff.1 hx
    obtain ⟨p1, p2, p3⟩ := mem_As.1 hw x h0
    rw [hC.2 a ha x p1 hne.symm (by have := hl x h0; omega) (by omega), mul_zero]
  · intro h; rw [Finsupp.notMem_support_iff.1 h, zero_mul]

include hM hω in
theorem early (hC : Comp χ ω st m C) {w : (ℤ × B) →₀ ℝ} {t : ℤ} (hw : w ∈ As C fun u => t ≤ u ∧ u ≤ t + LL - 1) {a : ℤ × B} (ha : a ∈ C) (h1 : t ≤ a.1) (h2 : a.1 ≤ t + LL - 1)
    (hl : ∀ x, w x ≠ 0 → a.1 ≤ x.1) : ip M (Rh χ w) (ll χ ω (a.1 + 2, a.2)) = -w a := by
  have pa := (hC.1 a ha).1
  rw [ip_Rh, Finset.sum_eq_single a]
  · rw [n4b cs χ hM hω pa pa, n1e cs χ hM hω pa pa rfl]; simp
  · intro x hx hne
    have h0 := Finsupp.mem_support_iff.1 hx
    obtain ⟨p1, p2, p3⟩ := mem_As.1 hw x h0
    rw [n4b cs χ hM hω (hC.1 x p1).1 pa, hC.2 x p1 a ha hne (by have := hl x h0; omega) (by omega)]; simp
  · intro h; rw [Finsupp.notMem_support_iff.1 h]; simp

/-- latest first: a coefficient bound from the products -/
theorem latest {w : (ℤ × B) →₀ ℝ} {P : ℤ × B → Prop} (h : ∀ a, w a ≠ 0 → (∀ x, w x ≠ 0 → x.1 ≤ a.1) → P a) (hP : ∀ x a : ℤ × B, P a → x.1 ≤ a.1 → w x ≠ 0 → P x) : ∀ a, w a ≠ 0 → P a := by
  intro a ha
  obtain ⟨b, hb, hb'⟩ := Finset.exists_max_image w.support (fun x => x.1) ⟨a, Finsupp.mem_support_iff.2 ha⟩
  exact hP a b (h b (Finsupp.mem_support_iff.1 hb) fun x hx => hb' x (Finsupp.mem_support_iff.2 hx)) (hb' a (Finsupp.mem_support_iff.2 ha)) ha

theorem earliest {w : (ℤ × B) →₀ ℝ} {P : ℤ × B → Prop} (h : ∀ a, w a ≠ 0 → (∀ x, w x ≠ 0 → a.1 ≤ x.1) → P a) (hP : ∀ x a : ℤ × B, P a → a.1 ≤ x.1 → w x ≠ 0 → P x) : ∀ a, w a ≠ 0 → P a := by
  intro a ha
  obtain ⟨b, hb, hb'⟩ := Finset.exists_min_image w.support (fun x => x.1) ⟨a, Finsupp.mem_support_iff.2 ha⟩
  exact hP a b (h b (Finsupp.mem_support_iff.1 hb) fun x hx => hb' x (Finsupp.mem_support_iff.2 hx)) (hb' a (Finsupp.mem_support_iff.2 ha)) ha

include hM hω in
theorem win_inj (hC : Comp χ ω st m C) {w w' : (ℤ × B) →₀ ℝ} {t : ℤ} (hw : w ∈ As C fun u => t ≤ u ∧ u ≤ t + LL - 1) (hw' : w' ∈ As C fun u => t ≤ u ∧ u ≤ t + LL - 1)
    (h : Rh χ w = Rh χ w') : w = w' := by
  rw [← sub_eq_zero]
  by_contra h0
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 h0
  refine latest (w := w - w') (P := fun _ => False) (fun a ha hl => ha ?_) (fun _ _ h _ _ => h) a ha
  have hs := Submodule.sub_mem _ hw hw'
  obtain ⟨p1, p2, p3⟩ := mem_As.1 hs a ha
  rw [← late cs χ hM hω hC hs p1 p2 p3 hl, map_sub, h, sub_self]; unfold ip; simp

include hM hω hst hm in
theorem expn (hC : MCl χ ω st m C) (t : ℤ) (v : B →₀ ℝ) : ∃ w ∈ As C (fun u => t ≤ u ∧ u ≤ t + LL - 1), Rh χ w = v := by
  classical
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  choose f hf hf' using of_list cs χ hM hz
  choose k k1 k2 using fun i => shk_win (st := st) (m := m) cs χ t (f i)
  let g : B → ℤ × B := fun i => SH (k i) (f i)
  have hg : ∀ i, g i ∈ Of cs χ hM m z := fun i => (hC.1.1 _ (hf i)).2 _
  have hgi : Function.Injective g := fun i j h => by
    refine hz.inj ?_
    have h1 : f j = SH (-k j + k i) (f i) := by rw [← shk_shk cs χ hst]; change _ = SH _ (g i); rw [h]; change _ = SH _ (SH _ _); rw [shk_shk cs χ hst, neg_add_cancel, shk_zero]
    have h2 := congrArg (pr cs χ) h1
    rw [pr_shk cs χ hM hω hst, hf', hf'] at h2
    exact (FUSSP1.same_lbl cs χ m (hz.lbl i) (hz.lbl j) h2).2.symm
  have hli : LinearIndependent ℝ fun i => dd χ (g i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let w : (ℤ × B) →₀ ℝ := ∑ i, Finsupp.single (g i) (c i)
    have hw : w ∈ As (Of cs χ hM m z) fun u => t ≤ u ∧ u ≤ t + LL - 1 :=
      Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported ℝ _ ⟨hg i, k1 i, by have := k2 i; change (SH _ _).1 ≤ _; omega⟩
    have h0 : w = 0 := win_inj cs χ hM hω hC.1 hw (Submodule.zero_mem _) (by rw [map_zero, map_sum, ← hc]; exact Finset.sum_congr rfl fun i _ => Rh_single cs χ _ _)
    have h1 : w (g i) = c i := by
      change (∑ i, Finsupp.single (g i) (c i)) (g i) = c i
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; exact Finsupp.single_eq_of_ne (fun h => hj (hgi h.symm))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← h1, h0]; rfl
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_finsupp_self])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (show v ∈ Submodule.span ℝ (Set.range fun i => dd χ (g i)) by rw [hsp]; trivial)
  refine ⟨∑ i, Finsupp.single (g i) (c i), Submodule.sum_mem _ fun i _ => Finsupp.single_mem_supported ℝ _ ⟨hg i, k1 i, by have := k2 i; change (SH _ _).1 ≤ _; omega⟩, ?_⟩
  rw [map_sum, ← hc]; exact Finset.sum_congr rfl fun i _ => Rh_single cs χ _ _

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the two product conditions of a linked pair -/
def ML (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (m : ℕ) (C D : Set (ℤ × B)) : Prop := ∀ a ∈ C, ∀ b ∈ D,
    (χ.order + 1 ≤ b.1 - a.1 → b.1 - a.1 ≤ per χ m - 1 → ip M (dd χ a) (ll χ ω b) = 0) ∧
    (1 ≤ a.1 - b.1 → a.1 - b.1 ≤ per χ m - χ.order - 1 → ip M (dd χ b) (ll χ ω a) = 0)

/-- all the data that a linked pair of facets gives -/
structure Lk (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C D : Set (ℤ × B)) (θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)) : Prop where
  mC : MCl χ ω st m C
  mD : MCl χ ω st m D
  l : ML χ ω m C D
  t1 : ∀ b, Tl χ m C b (θ (Finsupp.single b 1))
  k1 : ∀ a, κ (Finsupp.single a 1) ∈ As D (fun u => a.1 ≤ u ∧ u ≤ a.1 + per χ m - 1) ∧ Rh χ (κ (Finsupp.single a 1)) = dd χ a

end Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

theorem pl2 {x : ℤ × B} (h : Pl χ x) : Pl χ (x.1 + 2, x.2) := by have := (two_all (ω := fun _ => 0) cs χ 1 x).1 h; rwa [mul_one] at this

include hM hω hst in
theorem hs_all (x : ℤ × B) : (Pl χ x → Pl χ (x.1 + hh, st x.2)) ∧ dd χ (x.1 + hh, st x.2) = -dd χ x ∧ ll χ ω (x.1 + hh, st x.2) = -ll χ ω x :=
  ⟨pl_h cs χ hM hst, dd_h cs χ hM hst x, ll_h cs χ hM hω hst x⟩

theorem ip_neg2 (u v : B →₀ ℝ) : ip M u (-v) = -ip M u v := by have := ip_smul' (M := M) (-1) u v; rw [neg_one_smul] at this; rw [this]; ring

include hM hω in
/-- (e1) with the time difference -1 -/
theorem nn1 {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : -1 ≤ x.1 - y.1) (h1 : x.1 - y.1 ≤ hh - 1) : 0 ≤ ip M (dd χ x) (ll χ ω y) := by
  rcases eq_or_lt_of_le h0 with h | h
  · rw [n3 cs χ hM hω hx hy (Or.inl (by omega))]
  · exact n1 cs χ hM hω hx hy (by omega) h1

include hM hω hst in
theorem np1 {x y : ℤ × B} (hx : Pl χ x) (hy : Pl χ y) (h0 : -1 ≤ x.1 - (y.1 + 2 + hh)) (h1 : x.1 - (y.1 + 2 + hh) ≤ hh - 1) : ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) ≤ 0 := by
  obtain ⟨a1, -, a3⟩ := hs_all cs χ hM hω hst (y.1 + 2, y.2)
  have := nn1 cs χ hM hω hx (a1 (pl2 cs χ hy)) h0 h1
  rw [a3, ip_neg2] at this; linarith

include hM hω hst in
theorem L_zz (x y : ℤ × B) : ip M (dd χ x) (ll χ ω (SH 1 y)) = 0 ↔ ip M (dd χ x) (ll χ ω (y.1 + 2, y.2)) = 0 := by
  obtain ⟨r, h1, h2, -⟩ := ll_L (m := m) cs χ hM hω hst
  have hr : r ≠ 0 := fun h => by rw [h] at h1; norm_num at h1
  rw [h2, ip_smul']; exact mul_eq_zero_iff_left hr

variable {C D : Set (ℤ × B)}

include hM hω in
theorem tl_rng (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) (hl : ML χ ω m C D) {b : ℤ × B} (hb : b ∈ D) {w : (ℤ × B) →₀ ℝ} (hw : Tl χ m C b w) :
    w ∈ As C fun t => b.1 - hh ≤ t ∧ t ≤ b.1 := by
  have hw1 : w ∈ As C fun u => b.1 - (LL - 1) ≤ u ∧ u ≤ b.1 - (LL - 1) + LL - 1 := mem_As.2 fun x hx => by
    obtain ⟨p1, p2, p3⟩ := (Finsupp.mem_supported ℝ w).1 hw.1 (Finsupp.mem_support_iff.2 hx); exact ⟨p1, by omega, by omega⟩
  have key : ∀ a, w a ≠ 0 → b.1 - hh ≤ a.1 := by
    refine earliest (fun a ha hl' => ?_) (fun x a h1 h2 _ => by omega)
    obtain ⟨p1, p2, p3⟩ := mem_As.1 hw1 a ha
    by_contra h
    have := early cs χ hM hω hC hw1 p1 p2 p3 hl'
    rw [hw.2, n4b cs χ hM hω (hD.1 b hb).1 (hC.1 a p1).1, (hl a p1 b hb).1 (by omega) (by omega)] at this
    exact ha (by linarith)
  exact mem_As.2 fun x hx => by obtain ⟨p1, p2, p3⟩ := mem_As.1 hw1 x hx; exact ⟨p1, key x hx, by omega⟩

include hM hω in
theorem tr_rng (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) (hl : ML χ ω m C D) {a : ℤ × B} (ha : a ∈ C) {w : (ℤ × B) →₀ ℝ}
    (hw : w ∈ As D fun u => a.1 ≤ u ∧ u ≤ a.1 + LL - 1) (h : Rh χ w = dd χ a) : w ∈ As D fun t => a.1 ≤ t ∧ t ≤ a.1 + hh := by
  have key : ∀ b, w b ≠ 0 → b.1 ≤ a.1 + hh := by
    refine latest (fun b hb hl' => ?_) (fun x a h1 h2 _ => by omega)
    obtain ⟨p1, p2, p3⟩ := mem_As.1 hw b hb
    by_contra h'
    have := late cs χ hM hω hD hw p1 p2 p3 hl'
    rw [h, (hl a ha b p1).1 (by omega) (by omega)] at this
    exact hb this.symm
  exact mem_As.2 fun x hx => by obtain ⟨p1, p2, p3⟩ := mem_As.1 hw x hx; exact ⟨p1, p2, key x hx⟩

include hM hω hst hm in
theorem lk_ex (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : ∃ θ κ, Lk χ ω st m C D θ κ := by
  choose f hf hf' using fun b : ℤ × B => expn cs χ hM hω hst hm hC (b.1 - (LL - 1)) (dd χ b)
  choose g hg hg' using fun a : ℤ × B => expn cs χ hM hω hst hm hD a.1 (dd χ a)
  refine ⟨Finsupp.linearCombination ℝ f, Finsupp.linearCombination ℝ g, hC, hD, hl, fun b => ?_, fun a => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    refine ⟨(Finsupp.mem_supported ℝ _).2 fun x hx => ?_, hf' b⟩
    obtain ⟨p1, p2, p3⟩ := mem_As.1 (hf b) x (Finsupp.mem_support_iff.1 hx)
    exact ⟨p1, by omega, by omega⟩
  · rw [Finsupp.linearCombination_single, one_smul]; exact ⟨hg a, hg' a⟩

variable {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

theorem lin_mem {f : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)} {S : Submodule ℝ ((ℤ × B) →₀ ℝ)} {w : (ℤ × B) →₀ ℝ} (h : ∀ x, w x ≠ 0 → f (Finsupp.single x 1) ∈ S) : f w ∈ S := by
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [← mul_one (w x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul]
  exact S.smul_mem _ (h x (Finsupp.mem_support_iff.1 hx))

theorem lin_eq {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {f g : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] V'} {w : (ℤ × B) →₀ ℝ} (h : ∀ x, w x ≠ 0 → f (Finsupp.single x 1) = g (Finsupp.single x 1)) : f w = g w := by
  rw [← Finsupp.sum_single w, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← mul_one (w x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, h x (Finsupp.mem_support_iff.1 hx)]

section Lkd

variable (H : Lk χ ω st m C D θ κ)

include H in
theorem Lk.Rt (w : (ℤ × B) →₀ ℝ) : Rh χ (θ w) = Rh χ w := by
  have : (Rh χ ∘ₗ θ) w = Rh χ w := lin_eq fun x _ => by rw [LinearMap.comp_apply, (H.t1 x).2, Rh_single, one_smul]
  exact this

include H in
theorem Lk.Rk (w : (ℤ × B) →₀ ℝ) : Rh χ (κ w) = Rh χ w := by
  have : (Rh χ ∘ₗ κ) w = Rh χ w := lin_eq fun x _ => by rw [LinearMap.comp_apply, (H.k1 x).2, Rh_single, one_smul]
  exact this

include hM hω H in
theorem Lk.tm {I J : ℤ → Prop} (hIJ : ∀ u t, I u → u - hh ≤ t → t ≤ u → J t) {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As D I) : θ w ∈ As C J :=
  lin_mem fun b hb => by
    obtain ⟨p1, p2⟩ := mem_As.1 hw b hb
    refine mem_As.2 fun x hx => ?_
    obtain ⟨q1, q2, q3⟩ := mem_As.1 (tl_rng cs χ hM hω H.mC.1 H.mD.1 H.l p1 (H.t1 b)) x hx
    exact ⟨q1, hIJ _ _ p2 q2 q3⟩

include hM hω H in
theorem Lk.km {I J : ℤ → Prop} (hIJ : ∀ u t, I u → u ≤ t → t ≤ u + hh → J t) {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As C I) : κ w ∈ As D J :=
  lin_mem fun a ha => by
    obtain ⟨p1, p2⟩ := mem_As.1 hw a ha
    refine mem_As.2 fun x hx => ?_
    obtain ⟨q1, q2, q3⟩ := mem_As.1 (tr_rng cs χ hM hω H.mC.1 H.mD.1 H.l p1 (H.k1 a).1 (H.k1 a).2) x hx
    exact ⟨q1, hIJ _ _ p2 q2 q3⟩

theorem As_mono {I J : ℤ → Prop} (h : ∀ t, I t → J t) {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As C I) : w ∈ As C J :=
  mem_As.2 fun x hx => ⟨(mem_As.1 hw x hx).1, h _ (mem_As.1 hw x hx).2⟩

theorem sg_mem {I : ℤ → Prop} {x : ℤ × B} (hx : x ∈ C) (h : I x.1) (r : ℝ) : Finsupp.single x r ∈ As C I := Finsupp.single_mem_supported ℝ _ ⟨hx, h⟩

include hM hω hm H in
theorem Lk.tk {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As C I) : θ (κ w) = w := by
  have hL := per_ge cs χ hM hm
  have : (θ ∘ₗ κ) w = LinearMap.id (R := ℝ) w := lin_eq fun a ha => by
    have p1 := (mem_As.1 hw a ha).1
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    have h1 := H.km cs χ hM hω (I := fun t => t = a.1) (J := fun t => a.1 ≤ t ∧ t ≤ a.1 + hh) (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) (sg_mem (I := fun t => t = a.1) p1 rfl 1)
    have h2 := H.tm cs χ hM hω (J := fun u => a.1 - hh ≤ u ∧ u ≤ a.1 - hh + LL - 1) (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) h1
    refine win_inj cs χ hM hω H.mC.1 h2 (sg_mem p1 ⟨by omega, by omega⟩ 1) ?_
    rw [H.Rt cs χ, H.Rk cs χ]
  exact this

include hM hω hm H in
theorem Lk.kt {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As D I) : κ (θ w) = w := by
  have hL := per_ge cs χ hM hm
  have : (κ ∘ₗ θ) w = LinearMap.id (R := ℝ) w := lin_eq fun a ha => by
    have p1 := (mem_As.1 hw a ha).1
    rw [LinearMap.comp_apply, LinearMap.id_apply]
    have h1 := H.tm cs χ hM hω (I := fun t => t = a.1) (J := fun t => a.1 - hh ≤ t ∧ t ≤ a.1) (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) (sg_mem (I := fun t => t = a.1) p1 rfl 1)
    have h2 := H.km cs χ hM hω (J := fun u => a.1 - hh ≤ u ∧ u ≤ a.1 - hh + LL - 1) (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) h1
    refine win_inj cs χ hM hω H.mD.1 h2 (sg_mem p1 ⟨by omega, by omega⟩ 1) ?_
    rw [H.Rk cs χ, H.Rt cs χ]
  exact this

include hM hω in
theorem tl_uniq (hC : Comp χ ω st m C) {b : ℤ × B} {w w' : (ℤ × B) →₀ ℝ} (h : Tl χ m C b w) (h' : Tl χ m C b w') : w = w' := by
  have key : ∀ {w}, Tl χ m C b w → w ∈ As C fun u => b.1 - (LL - 1) ≤ u ∧ u ≤ b.1 - (LL - 1) + LL - 1 := fun hw => mem_As.2 fun x hx => by
    obtain ⟨p1, p2, p3⟩ := (Finsupp.mem_supported ℝ _).1 hw.1 (Finsupp.mem_support_iff.2 hx); exact ⟨p1, by omega, by omega⟩
  exact win_inj cs χ hM hω hC (key h) (key h') (by rw [h.2, h'.2])

include hM hω H in
theorem Lk.bs {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} : w ∈ Bs χ m C D I ↔ ∃ u ∈ As D I, θ u = w := by
  constructor
  · intro h
    have : Bs χ m C D I ≤ Submodule.map θ (As D I) := by
      refine Submodule.span_le.2 ?_
      rintro w ⟨b, h1, h2, h3⟩
      exact ⟨Finsupp.single b 1, sg_mem h1 h2 1, tl_uniq cs χ hM hω H.mC.1 (H.t1 b) h3⟩
    exact this h
  · rintro ⟨u, hu, rfl⟩
    exact lin_mem fun b hb => Submodule.subset_span ⟨b, (mem_As.1 hu b hb).1, (mem_As.1 hu b hb).2, H.t1 b⟩

include hM hω hm H in
theorem Lk.cut {s : ℤ} {w : (ℤ × B) →₀ ℝ} : w ∈ Cut χ m C D s ↔ w ∈ As C (fun t => s - hh ≤ t ∧ t < s) ∧ ∃ u ∈ As D (fun t => s ≤ t ∧ t < s + hh), θ u = w := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨u, hu, rfl⟩ := (H.bs cs χ hM hω).1 h2
    have e := H.kt cs χ hM hω hm hu
    have h3 := H.km cs χ hM hω (J := fun t => t < s + hh) (fun u t h1 h2 h3 => by omega) h1
    rw [e] at h3
    have h4 := H.tm cs χ hM hω (J := fun t => s - hh ≤ t) (fun u t h1 h2 h3 => by omega) hu
    exact ⟨mem_As.2 fun x hx => ⟨(mem_As.1 h1 x hx).1, (mem_As.1 h4 x hx).2, (mem_As.1 h1 x hx).2⟩, u,
      mem_As.2 fun x hx => ⟨(mem_As.1 hu x hx).1, (mem_As.1 hu x hx).2, (mem_As.1 h3 x hx).2⟩, rfl⟩
  · rintro ⟨h1, u, hu, rfl⟩
    exact ⟨As_mono (fun t h => h.2) h1, (H.bs cs χ hM hω).2 ⟨u, As_mono (fun t h => h.1) hu, rfl⟩⟩

include hM hω hm H in
theorem Lk.vv {s : ℤ} {v : B →₀ ℝ} : v ∈ VV χ m C D s ↔ (∃ w ∈ As C (fun t => s - hh ≤ t ∧ t < s), Rh χ w = v) ∧ ∃ u ∈ As D (fun t => s ≤ t ∧ t < s + hh), Rh χ u = v := by
  have hL := per_ge cs χ hM hm
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨h1, u, hu, rfl⟩ := (H.cut cs χ hM hω hm).1 hw
    exact ⟨⟨_, h1, rfl⟩, u, hu, (H.Rt cs χ u).symm⟩
  · rintro ⟨⟨w, hw, rfl⟩, u, hu, h⟩
    refine ⟨w, (H.cut cs χ hM hω hm).2 ⟨hw, u, hu, ?_⟩, rfl⟩
    refine win_inj cs χ hM hω H.mC.1 (t := s - hh) (H.tm cs χ hM hω (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) hu) (As_mono (fun t h => ⟨by omega, by omega⟩) hw) ?_
    rw [H.Rt cs χ, h]

end Lkd

/-- the part of `w` at the time `s` -/
theorem filt_sum (w : (ℤ × B) →₀ ℝ) (s : ℤ) : w.filter (fun x => x.1 = s) = ∑ j, Finsupp.single (s, j) (w (s, j)) := by
  ext ⟨t, i⟩
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · by_cases h : t = s
    · subst h; rw [Finsupp.filter_apply]; simp
    · rw [Finsupp.filter_apply, ite_eq_right h, Finsupp.single_eq_of_ne (fun h' => h (congrArg Prod.fst h'))]
  · intro j _ hj; exact Finsupp.single_eq_of_ne (fun h => hj (congrArg Prod.snd h).symm)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem As_sub {I : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ As C I) (P : ℤ × B → Prop) [DecidablePred P] : w.filter P ∈ As C fun t => I t ∧ ∃ i, P (t, i) :=
  mem_As.2 fun x hx => by
    by_cases h : P x
    · rw [Finsupp.filter_apply, ite_eq_left h] at hx; exact ⟨(mem_As.1 hw x hx).1, (mem_As.1 hw x hx).2, x.2, h⟩
    · exact absurd (by rw [Finsupp.filter_apply, ite_eq_right h]) hx

include hM hω in
theorem upm_Rh (hD : Comp χ ω st m D) {s : ℤ} {u : (ℤ × B) →₀ ℝ} (hu : u ∈ As D fun t => s ≤ t ∧ t ≤ s + LL - 1) :
    upm χ ω D s (Rh χ u) = Rh χ (u - u.filter fun x => x.1 = s) := by
  have hL := per_pos (m := m) cs χ
  unfold upm
  rw [filt_sum, map_sub, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rh_single]
  split_ifs with h
  · have := early cs χ hM hω hD hu h le_rfl (by change s ≤ _; omega) fun x hx => (mem_As.1 hu x hx).2.1
    dsimp only at this
    rw [this, neg_smul]
  · have : u (s, j) = 0 := by by_contra h'; exact h (mem_As.1 hu _ h').1
    rw [this, zero_smul, neg_zero]

include hM hω in
theorem dnm_Rh (hC : Comp χ ω st m C) {s : ℤ} {u : (ℤ × B) →₀ ℝ} (hu : u ∈ As C fun t => s - LL ≤ t ∧ t ≤ s - 1) :
    dnm χ ω C s (Rh χ u) = Rh χ (u - u.filter fun x => x.1 = s - 1) := by
  have hL := per_pos (m := m) cs χ
  unfold dnm
  rw [filt_sum, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rh_single]
  split_ifs with h
  · have := late cs χ hM hω hC (t := s - LL) (As_mono (fun t h => ⟨h.1, by omega⟩) hu) h (by change _ ≤ s - 1; omega) (by change s - 1 ≤ _; omega) fun x hx => (mem_As.1 hu x hx).2.2
    rw [this]
  · have : u (s - 1, j) = 0 := by by_contra h'; exact h (mem_As.1 hu _ h').1
    rw [this, zero_smul]

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

include hM hω hst hm in
/-- a place that has the product 0 with all other lifts in a window is a lift -/
theorem max_in (hC : MCl χ ω st m C) {x : ℤ × B} (hx : Pl χ x) (h : ∀ a ∈ C, x ≠ a → x.1 ≤ a.1 → a.1 ≤ x.1 + LL - 1 → ip M (dd χ x) (ll χ ω a) = 0) : x ∈ C := by
  by_contra hn
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  exact dd_ne cs χ hM hω hx (of_span cs χ hM hω hst hz x.1 _ fun a ha h1 h2 => h a ha (fun e => hn (e ▸ ha)) h1 (by omega))

include hM hω hst hm in
/-- Lemma 11.11 (1) -/
theorem X1 {s : ℤ} {x : ℤ × B} (hC : Comp χ ω st m C) (hD : Comp χ ω st m D) (hx : Xm χ ω m C D s x) :
    (∀ a ∈ C, a.1 = s - hh - 1 → ip M (dd χ x) (ll χ ω (a.1 + 2, a.2)) = 0) ∧ ∀ b ∈ D, b.1 = s + hh ∨ b.1 = s + hh + 1 → ip M (dd χ x) (ll χ ω b) = 0 := by
  have ho := ho cs χ hM
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  refine ⟨fun a ha h => ?_, fun b hb h => ?_⟩
  · exact le_antisymm (np1 cs χ hM hω hst p1 (hC.1 a ha).1 (by omega) (by omega)) (x2 a ha (by omega) (by omega))
  · exact le_antisymm (n2 cs χ hM hω p1 (hD.1 b hb).1 (by omega) (by omega)) (x4 b hb (by omega) (by omega))

include hM hω hst hm in
/-- the two expansions of `d_x`, `x ∈ X_s` -/
theorem X2 (H : Lk χ ω st m C D θ κ) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) : dd χ x ∈ VV χ m C D s := by
  have ho := ho cs χ hM
  have hL := per_ge cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm H.mC.1 H.mD.1 hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  rw [H.vv cs χ hM hω hm]
  constructor
  · obtain ⟨w, hw, h⟩ := expn cs χ hM hω hst hm H.mC (s - hh - 1) (dd χ x)
    refine ⟨w, ?_, h⟩
    have k1 : ∀ a, w a ≠ 0 → a.1 < s := by
      refine latest (fun a ha hl => ?_) (fun x a h1 h2 _ => by omega)
      obtain ⟨q1, q2, q3⟩ := mem_As.1 hw a ha
      by_contra h'
      have := late cs χ hM hω H.mC.1 hw q1 q2 q3 hl
      rw [h, x1 a q1 (by omega) (by omega)] at this; exact ha this.symm
    have k2 : ∀ a, w a ≠ 0 → s - hh ≤ a.1 := by
      refine earliest (fun a ha hl => ?_) (fun x a h1 h2 _ => by omega)
      obtain ⟨q1, q2, q3⟩ := mem_As.1 hw a ha
      by_contra h'
      have := early cs χ hM hω H.mC.1 hw q1 q2 q3 hl
      rw [h, y1 a q1 (by omega)] at this; exact ha (by linarith)
    exact mem_As.2 fun a ha => ⟨(mem_As.1 hw a ha).1, k2 a ha, k1 a ha⟩
  · obtain ⟨w, hw, h⟩ := expn cs χ hM hω hst hm H.mD s (dd χ x)
    refine ⟨w, ?_, h⟩
    have k1 : ∀ a, w a ≠ 0 → a.1 < s + hh := by
      refine latest (fun a ha hl => ?_) (fun x a h1 h2 _ => by omega)
      obtain ⟨q1, q2, q3⟩ := mem_As.1 hw a ha
      by_contra h'
      have := late cs χ hM hω H.mD.1 hw q1 q2 q3 hl
      have e : ip M (dd χ x) (ll χ ω a) = 0 := by
        by_cases h1 : s + hh + 2 ≤ a.1
        · exact x3 a q1 h1 (by omega)
        · exact y2 a q1 (by omega)
      rw [h, e] at this; exact ha this.symm
    exact mem_As.2 fun a ha => ⟨(mem_As.1 hw a ha).1, (mem_As.1 hw a ha).2.1, k1 a ha⟩

include hM hω in
theorem upm_lift (hD : Comp χ ω st m D) {x : ℤ × B} (hx : x ∈ D) : upm χ ω D x.1 (dd χ x) = 0 := by
  have hL := per_pos (m := m) cs χ
  have := upm_Rh cs χ hM hω hD (s := x.1) (sg_mem hx ⟨le_rfl, by omega⟩ 1)
  rw [Rh_single, one_smul] at this
  rw [this, Finsupp.filter_single_of_pos _ (by rfl), sub_self, map_zero]

include hM hω in
theorem dnm_lift (hC : Comp χ ω st m C) {x : ℤ × B} (hx : x ∈ C) : dnm χ ω C (x.1 + 1) (dd χ x) = 0 := by
  have hL := per_pos (m := m) cs χ
  have := dnm_Rh cs χ hM hω hC (s := x.1 + 1) (sg_mem hx ⟨by omega, by omega⟩ 1)
  rw [Rh_single, one_smul] at this
  rw [this, Finsupp.filter_single_of_pos _ (by simp), sub_self, map_zero]

theorem ip0 (u : B →₀ ℝ) : ip M (0 : B →₀ ℝ) u = 0 := by unfold ip; simp

theorem upm_smul (D : Set (ℤ × B)) (s : ℤ) (r : ℝ) (v : B →₀ ℝ) : upm χ ω D s (r • v) = r • upm χ ω D s v := by
  unfold upm; rw [smul_add, Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [ip_smul, smul_smul]
  · rw [smul_zero]

theorem upm_add (D : Set (ℤ × B)) (s : ℤ) (v v' : B →₀ ℝ) : upm χ ω D s (v + v') = upm χ ω D s v + upm χ ω D s v' := by
  unfold upm; rw [add_add_add_comm, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [ip_add, add_smul]
  · rw [add_zero]

theorem dnm_smul (D : Set (ℤ × B)) (s : ℤ) (r : ℝ) (v : B →₀ ℝ) : dnm χ ω D s (r • v) = r • dnm χ ω D s v := by
  unfold dnm; rw [smul_sub, Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [ip_smul, smul_smul]
  · rw [smul_zero]

theorem dnm_add (D : Set (ℤ × B)) (s : ℤ) (v v' : B →₀ ℝ) : dnm χ ω D s (v + v') = dnm χ ω D s v + dnm χ ω D s v' := by
  unfold dnm; rw [sub_add_sub_comm, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [ip_add, add_smul]
  · rw [add_zero]

/-- `Up` as a linear map -/
noncomputable def upL (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (D : Set (ℤ × B)) (s : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  { toFun := upm χ ω D s, map_add' := upm_add cs χ D s, map_smul' := fun r v => upm_smul cs χ D s r v }

noncomputable def dnL (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (D : Set (ℤ × B)) (s : ℤ) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  { toFun := dnm χ ω D s, map_add' := dnm_add cs χ D s, map_smul' := fun r v => dnm_smul cs χ D s r v }

theorem hk_neg (x : ℤ × B) : HK (-1) x = (x.1 - hh, st x.2) := by
  unfold hk; exact Prod.ext (by dsimp only; ring) (by simp)

include hM hω hst in
/-- the place `x[-1]` -/
theorem hb_all (x : ℤ × B) : (Pl χ x → Pl χ (HK (-1) x)) ∧ dd χ (HK (-1) x) = -dd χ x := by
  obtain ⟨a, b, -⟩ := hk_all cs χ hM hω hst (-1) x
  exact ⟨a, by rw [b, FUSSPL.sgv_odd (by simp)]⟩

include hM hω hst hm in
/-- Lemma 11.11 (3) -/
theorem X3 {s : ℤ} {x : ℤ × B} (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hx : Xm χ ω m C D s x) :
    (x.1 = s → x ∈ D ∧ upm χ ω D s (dd χ x) = 0) ∧ (x.1 = s + hh - 1 → HK (-1) x ∈ C ∧ dnm χ ω C s (dd χ x) = 0) := by
  have ho := ho cs χ hM
  have hL := per_ge cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm hC.1 hD.1 hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  constructor
  · intro h
    have hxD : x ∈ D := by
      refine max_in cs χ hM hω hst hm hD p1 fun b hb hne h1 h2 => ?_
      have pb := (hD.1.1 b hb).1
      by_cases c0 : b.1 = s
      · rw [n1e cs χ hM hω p1 pb (by omega), ite_eq_right hne]
      · by_cases c1 : b.1 ≤ s + hh + 1
        · exact le_antisymm (n2 cs χ hM hω p1 pb (by omega) (by omega)) (x4 b hb (by omega) c1)
        · exact x3 b hb (by omega) (by omega)
    exact ⟨hxD, by rw [← h]; exact upm_lift cs χ hM hω hD.1 hxD⟩
  · intro h
    obtain ⟨b1, b2⟩ := hb_all cs χ hM hω hst x
    have e1 : (HK (-1) x).1 = s - 1 := by rw [hk_neg]; dsimp only; omega
    have hyC : HK (-1) x ∈ C := by
      refine max_in cs χ hM hω hst hm hC (b1 p1) fun a ha hne h1 h2 => ?_
      have pa := (hC.1.1 a ha).1
      rw [e1] at h1 h2
      by_cases c0 : a.1 = s - 1
      · rw [n1e cs χ hM hω (b1 p1) pa (by omega), ite_eq_right hne]
      · rw [b2, ip_neg, neg_eq_zero]
        by_cases c1 : a.1 ≤ s + LL - hh - 2
        · exact x1 a ha (by omega) c1
        · have ha' := (hC.1.1 a ha).2 (-1)
          have e2 : (SH (-1) a).1 = a.1 - LL := by rw [shk_fst]; ring
          have e3 : a = SH 1 (SH (-1) a) := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
          rw [e3, L_zz cs χ hM hω hst]
          exact le_antisymm (np1 cs χ hM hω hst p1 (hC.1.1 _ ha').1 (by omega) (by omega)) (x2 _ ha' (by omega) (by omega))
    refine ⟨hyC, ?_⟩
    have := dnm_lift cs χ hM hω hC.1 hyC
    rw [e1, sub_add_cancel, b2] at this
    rw [← neg_neg (dd χ x), ← neg_one_smul ℝ (-dd χ x), dnm_smul, this, smul_zero]

/-- coordinates of `Up v` -/
theorem upm_co (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) (hD : ∀ x ∈ D, Pl χ x) (s : ℤ) (v : B →₀ ℝ) {y : ℤ × B} (hy : Pl χ y) :
    (y.1 = s + 1 → ip M (upm χ ω D s v) (ll χ ω y) = ip M v (ll χ ω y)) ∧
    (y.1 = s → ip M (upm χ ω D s v) (ll χ ω (y.1 + 2, y.2)) = ip M v (ll χ ω (y.1 + 2, y.2)) - open Classical in if y ∈ D then ip M v (ll χ ω (y.1 + 2, y.2)) else 0) := by
  classical
  constructor
  · intro h
    unfold upm
    rw [ip_add, ip_sum, Finset.sum_eq_zero, add_zero]
    intro j _
    split_ifs with hj
    · rw [ip_smul, n3 cs χ hM hω (hD _ hj) hy (Or.inl (by simp only; omega)), mul_zero]
    · exact ip0 _
  · intro h
    unfold upm
    rw [ip_add, ip_sum, Finset.sum_eq_single y.2]
    · rw [show (s, y.2) = y from Prod.ext h.symm rfl, ← h]
      split_ifs with hj
      · rw [ip_smul, n4b cs χ hM hω hy hy, n1e cs χ hM hω hy hy rfl, ite_eq_left rfl]; ring
      · rw [ip0]; ring
    · intro j _ hne
      split_ifs with hj
      · rw [ip_smul, n4b cs χ hM hω (hD _ hj) hy, n1e cs χ hM hω hy (hD _ hj) h, ite_eq_right (fun h' => hne (by rw [h'])), neg_zero, mul_zero]
      · exact ip0 _
    · intro h'; exact absurd (Finset.mem_univ _) h'

/-- coordinates of `Dn v` -/
theorem dnm_co (hω : IsFundamentalWeights M ω) (hM : IsIrreducible M) (hD : ∀ x ∈ C, Pl χ x) (s : ℤ) (v : B →₀ ℝ) {y : ℤ × B} (hy : Pl χ y) :
    (y.1 = s → ip M (dnm χ ω C s v) (ll χ ω y) = ip M v (ll χ ω y)) ∧
    (y.1 = s - 1 → ip M (dnm χ ω C s v) (ll χ ω y) = ip M v (ll χ ω y) - open Classical in if y ∈ C then ip M v (ll χ ω y) else 0) := by
  classical
  constructor
  · intro h
    unfold dnm
    rw [ip_sub, ip_sum, Finset.sum_eq_zero, sub_zero]
    intro j _
    split_ifs with hj
    · rw [ip_smul, n3 cs χ hM hω (hD _ hj) hy (Or.inl (by simp only; omega)), mul_zero]
    · exact ip0 _
  · intro h
    unfold dnm
    rw [ip_sub, ip_sum, Finset.sum_eq_single y.2]
    · rw [show (s - 1, y.2) = y from Prod.ext h.symm rfl]
      split_ifs with hj
      · rw [ip_smul, n1e cs χ hM hω hy hy rfl, ite_eq_left rfl]; ring
      · rw [ip0]
    · intro j _ hne
      split_ifs with hj
      · rw [ip_smul, n1e cs χ hM hω (hD _ hj) hy h.symm, ite_eq_right (fun h' => hne (by rw [← h'])), mul_zero]
      · exact ip0 _
    · intro h'; exact absurd (Finset.mem_univ _) h'

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

open Classical in
/-- the set of places of `d_x + ∑ c_j d_{f j}` -/
noncomputable def Jx (x : ℤ × B) (f : B → ℤ × B) (P : B → Prop) : Finset (Option B) := Finset.insertNone (Finset.univ.filter P)

def fx (x : ℤ × B) (f : B → ℤ × B) : Option B → ℤ × B := fun o => o.elim x f

def cx (c : B → ℝ) : Option B → ℝ := fun o => o.elim 1 c

open Classical in
theorem sum_x (x : ℤ × B) (f : B → ℤ × B) (P : B → Prop) (c : B → ℝ) :
    dd χ x + ∑ j, (if P j then c j • dd χ (f j) else 0) = ∑ o ∈ Jx x f P, cx c o • dd χ (fx x f o) := by
  unfold Jx; rw [Finset.sum_insertNone, Finset.sum_filter]; simp [cx, fx]

include hM hω hst in
open Classical in
/-- Lemma 11.9 for a vector `d_x + ∑ c_j d_{f j}` -/
theorem pcs {s : ℤ} {x : ℤ × B} {f : B → ℤ × B} {P : B → Prop} {c : B → ℝ} (hx : x ∈ Win χ s) (hf : ∀ j, P j → f j ∈ Win χ s) (hc : ∀ j, P j → 0 ≤ c j)
    {v : B →₀ ℝ} (hv : v = dd χ x + ∑ j, if P j then c j • dd χ (f j) else 0) {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Can χ ω s v Z e) {y : ℤ × B} (hy : Pl χ y) :
    (0 ≤ ip M (dd χ x) (ll χ ω y) → (∀ j, P j → 0 ≤ ip M (dd χ (f j)) (ll χ ω y)) → ∀ z ∈ Z, 0 ≤ ip M (dd χ z) (ll χ ω y)) ∧
    (ip M (dd χ x) (ll χ ω y) = 0 → (∀ j, P j → ip M (dd χ (f j)) (ll χ ω y) = 0) → ∀ z ∈ Z, ip M (dd χ z) (ll χ ω y) = 0) := by
  have h := pieces cs χ hM hω hst (J := Jx x f P) (c := cx c) (x := fx x f) (fun o ho => ?_) (fun o ho => ?_) (hv.trans (sum_x cs χ x f P c)) hZ hy
  · refine ⟨fun h1 h2 => h.2.1 fun o ho => ?_, fun h1 h2 => h.2.2 fun o ho => ?_⟩ <;>
    · rcases o with _ | j
      · exact h1
      · exact h2 j (by unfold Jx at ho; simpa using ho)
  · rcases o with _ | j
    · exact zero_le_one
    · exact hc j (by unfold Jx at ho; simpa using ho)
  · rcases o with _ | j
    · exact hx
    · exact hf j (by unfold Jx at ho; simpa using ho)

include hM hω in
open Classical in
theorem nn_x {s : ℤ} {x : ℤ × B} {f : B → ℤ × B} {P : B → Prop} {c : B → ℝ} (hx : x ∈ Win χ s) (hf : ∀ j, P j → f j ∈ Win χ s) (hc : ∀ j, P j → 0 ≤ c j)
    {v : B →₀ ℝ} (hv : v = dd χ x + ∑ j, if P j then c j • dd χ (f j) else 0) : Nonneg χ ω s v := by
  intro i
  rw [hv, ip_add, ip_sum]
  refine add_nonneg (nn_root cs χ hM hω hx i) (Finset.sum_nonneg fun j _ => ?_)
  split_ifs with h
  · rw [ip_smul]; exact mul_nonneg (hc j h) (nn_root cs χ hM hω (hf j h) i)
  · rw [ip0]

/-- a sum of nonnegative terms with the value 0 -/
theorem can_zero {s : ℤ} {v u : B →₀ ℝ} {Z : Finset (ℤ × B)} {e : ℤ × B → ℝ} (hZ : Can χ ω s v Z e) (h0 : ip M v u = 0) (h : ∀ z ∈ Z, 0 ≤ ip M (dd χ z) u) :
    ∀ z ∈ Z, ip M (dd χ z) u = 0 := by
  rw [hZ.2.2, ip_sum] at h0
  have h1 : ∀ z ∈ Z, 0 ≤ ip M (e z • dd χ z) u := fun z hz => by rw [ip_smul]; exact mul_nonneg (hZ.2.1 z hz).le (h z hz)
  intro z hz
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg h1).1 h0 z hz
  rw [ip_smul] at h2
  exact (mul_eq_zero.1 h2).resolve_left (hZ.2.1 z hz).ne'

theorem wsh (t : ℤ) {y : ℤ × B} (hy : Pl χ y) (h : y.1 = t + 2) : ∃ w, Pl χ w ∧ w.1 = t ∧ (w.1 + 2, w.2) = y := by
  refine ⟨(t, y.2), ?_, rfl, Prod.ext h.symm rfl⟩
  have := (two_all (ω := fun _ => 0) cs χ (-1) y).1 hy
  rwa [show y.1 + 2 * -1 = t by omega] at this

include hM hω hst hm in
/-- Proposition 11.12 (1) -/
theorem up_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) (hs : s + 1 ≤ x.1) :
    (∀ j, (s, j) ∈ D → 0 ≤ ip M (dd χ x) (ll χ ω (s + 2, j))) ∧ Nonneg χ ω (s + 1) (upm χ ω D s (dd χ x)) ∧
    ∀ Z e, Can χ ω s (upm χ ω D s (dd χ x)) Z e → Fam χ ω s Z ∧ ∀ z ∈ Z, Xm χ ω m C D (s + 1) z ∧ ∀ b ∈ D, b.1 = s → ip M (dd χ z) (ll χ ω (b.1 + 2, b.2)) = 0 := by
  classical
  have ho := h2 cs χ hM
  have hL := per_ge cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm hC.1 hD.1 hx
  have hxx := hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  have pD : ∀ x ∈ D, Pl χ x := fun x hx => (hD.1.1 x hx).1
  have mb : ∀ j, (s, j) ∈ D → 0 ≤ ip M (dd χ x) (ll χ ω (s + 2, j)) := fun j hj =>
    nn1 cs χ hM hω p1 (pl2 cs χ (pD _ hj)) (by dsimp only; omega) (by dsimp only; omega)
  have wx : x ∈ Win χ s := (mem_Win cs χ).2 ⟨p1, p2, p3⟩
  have wf : ∀ j, (s, j) ∈ D → (s, j) ∈ Win χ s := fun j hj => (mem_Win cs χ).2 ⟨pD _ hj, le_rfl, by dsimp only; omega⟩
  have hv : upm χ ω D s (dd χ x) = dd χ x + ∑ j, if (s, j) ∈ D then ip M (dd χ x) (ll χ ω (s + 2, j)) • dd χ (s, j) else 0 := by unfold upm; congr!
  set v := upm χ ω D s (dd χ x) with hvd
  have co := fun {y} (hy : Pl χ y) => upm_co cs χ hω hM pD s (dd χ x) hy
  have nv0 : Nonneg χ ω s v := nn_x cs χ hM hω wx wf mb hv
  have nv1 : Nonneg χ ω (s + 1) v := by
    rw [nonneg_iff cs χ hω]
    rintro y hy (h | h)
    · rw [(co hy).1 h]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
    · obtain ⟨w, hw, hw1, rfl⟩ := wsh cs χ s hy (by omega)
      rw [(co hw).2 hw1]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]; exact nn1 cs χ hM hω p1 hy (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨mb, nv1, fun Z e hZ => ?_⟩
  obtain ⟨c1, c2⟩ := ((canon B W M cs hM χ ω hω s v).2 Z e hZ.1 hZ.2.1 hZ.2.2 nv0).2 nv1
  refine ⟨c2, fun z hz => ?_⟩
  have pz := (hZ.1.1 z hz).1
  obtain ⟨z1, z2⟩ := c1 z hz
  have g1 : ∀ b ∈ D, b.1 = s → ip M (dd χ z) (ll χ ω (b.1 + 2, b.2)) = 0 := fun b hb hbs => by
    refine can_zero cs χ hZ ?_ (fun z' hz' => ?_) z hz
    · rw [(co (pD b hb)).2 hbs, ite_eq_left hb, sub_self]
    · obtain ⟨u1, u2⟩ := c1 z' hz'
      exact nn1 cs χ hM hω (hZ.1.1 z' hz').1 (pl2 cs χ (pD _ hb)) (by dsimp only; omega) (by dsimp only; omega)
  have pc := fun {y} (hy : Pl χ y) => pcs cs χ hM hω hst wx wf mb hv hZ hy
  refine ⟨⟨⟨pz, z1, by omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun b' hb' h1 h2 => ?_, fun b' hb' h1 h2 => ?_⟩, g1⟩
  · refine (pc (hC.1.1 a ha).1).2 ?_ (fun j hj => (hl a ha _ hj).2 (by dsimp only; omega) (by dsimp only; omega)) z hz
    by_cases h : a.1 ≤ s + LL - hh - 2
    · exact x1 a ha (by omega) h
    · have ha' := (hC.1.1 a ha).2 (-1)
      have e2 : (SH (-1) a).1 = a.1 - LL := by rw [shk_fst]; ring
      have e3 : a = SH 1 (SH (-1) a) := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
      rw [e3, L_zz cs χ hM hω hst]
      exact y1 _ ha' (by omega)
  · have pa := (hC.1.1 a ha).1
    by_cases h : a.1 = s
    · exact nn1 cs χ hM hω pz (pl2 cs χ pa) (by dsimp only; omega) (by dsimp only; omega)
    · refine (pc (pl2 cs χ pa)).1 (x2 a ha (by omega) (by omega)) (fun j hj => ?_) z hz
      rw [n4b cs χ hM hω (pD _ hj) pa]
      exact neg_nonneg.2 (n2 cs χ hM hω pa (pD _ hj) (by dsimp only; omega) (by dsimp only; omega))
  · by_cases h : b'.1 ≤ s + LL - 1
    · exact (pc (pD b' hb')).2 (x3 b' hb' (by omega) h) (fun j hj => hD.1.2 b' hb' _ hj (fun e => by rw [e] at h1; dsimp only at h1; omega) (by dsimp only; omega) (by dsimp only; omega)) z hz
    · have hb2 := (hD.1.1 b' hb').2 (-1)
      have e2 : (SH (-1) b').1 = b'.1 - LL := by rw [shk_fst]; ring
      have e3 : b' = SH 1 (SH (-1) b') := by rw [shk_shk cs χ hst, add_neg_cancel, shk_zero]
      rw [e3, L_zz cs χ hM hω hst]
      exact g1 _ hb2 (by omega)
  · refine (pc (pD b' hb')).1 ?_ (fun j hj => (hD.1.2 b' hb' _ hj (fun e => by rw [e] at h1; dsimp only at h1; omega) (by dsimp only; omega) (by dsimp only; omega)).ge) z hz
    by_cases h : b'.1 ≤ s + hh + 1
    · exact x4 b' hb' (by omega) h
    · exact (x3 b' hb' (by omega) (by omega)).ge

theorem hk_one (x : ℤ × B) : HK 1 x = (x.1 + hh, st x.2) := by
  unfold hk; exact Prod.ext (by dsimp only; ring) (by simp)

include hM hω hst in
theorem hf_all (x : ℤ × B) : (Pl χ x → Pl χ (HK 1 x)) ∧ dd χ (HK 1 x) = -dd χ x := by
  obtain ⟨a, b, -⟩ := hk_all cs χ hM hω hst 1 x
  exact ⟨a, by rw [b, FUSSPL.sgv_odd (by simp)]⟩

include hM hω hst hm in
/-- Proposition 11.12 (2) -/
theorem dn_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) (hs : x.1 ≤ s + hh - 2) :
    (∀ j, (s - 1, j) ∈ C → 0 ≤ ip M (dd χ x) (ll χ ω (s - 1, j))) ∧ Nonneg χ ω (s - 1) (dnm χ ω C s (dd χ x)) ∧
    ∀ Z e, Can χ ω s (dnm χ ω C s (dd χ x)) Z e → ∀ z ∈ Z, Xm χ ω m C D (s - 1) z := by
  classical
  have ho := h2 cs χ hM
  have hL := per_ge cs χ hM hm
  obtain ⟨y1, y2⟩ := X1 cs χ hM hω hst hm hC.1 hD.1 hx
  obtain ⟨⟨p1, p2, p3⟩, x1, x2, x3, x4⟩ := hx
  have pC : ∀ x ∈ C, Pl χ x := fun x hx => (hC.1.1 x hx).1
  have pD : ∀ x ∈ D, Pl χ x := fun x hx => (hD.1.1 x hx).1
  have ma : ∀ j, (s - 1, j) ∈ C → 0 ≤ ip M (dd χ x) (ll χ ω (s - 1, j)) := fun j hj =>
    n1 cs χ hM hω p1 (pC _ hj) (by dsimp only; omega) (by dsimp only; omega)
  have wx : x ∈ Win χ s := (mem_Win cs χ).2 ⟨p1, p2, p3⟩
  have ft : ∀ j, (HK 1 (s - 1, j)).1 = s + hh - 1 := fun j => by rw [hk_one]; dsimp only; ring
  have wf : ∀ j, (s - 1, j) ∈ C → HK 1 (s - 1, j) ∈ Win χ s := fun j hj =>
    (mem_Win cs χ).2 ⟨(hf_all cs χ hM hω hst _).1 (pC _ hj), by rw [ft]; omega, by rw [ft]⟩
  have hv : dnm χ ω C s (dd χ x) = dd χ x + ∑ j, if (s - 1, j) ∈ C then ip M (dd χ x) (ll χ ω (s - 1, j)) • dd χ (HK 1 (s - 1, j)) else 0 := by
    unfold dnm; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hf_all cs χ hM hω hst _).2]
    split_ifs
    · rw [smul_neg]
    · rw [neg_zero]
  set v := dnm χ ω C s (dd χ x) with hvd
  have co := fun {y} (hy : Pl χ y) => dnm_co cs χ hω hM pC s (dd χ x) hy
  have nv0 : Nonneg χ ω s v := nn_x cs χ hM hω wx wf ma hv
  have nv1 : Nonneg χ ω (s - 1) v := by
    rw [nonneg_iff cs χ hω]
    rintro y hy (h | h)
    · rw [(co hy).2 h]
      split_ifs
      · rw [sub_self]
      · rw [sub_zero]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
    · rw [(co hy).1 (by omega)]; exact n1 cs χ hM hω p1 hy (by omega) (by omega)
  refine ⟨ma, nv1, fun Z e hZ z hz => ?_⟩
  have c1 : ∀ z ∈ Z, s ≤ z.1 ∧ z.1 ≤ s + hh - 2 := by
    obtain ⟨⟨Z', e', q1, q2, q3⟩, q4⟩ := canon B W M cs hM χ ω hω (s - 1) v
    obtain ⟨q5, q6⟩ := (q4 Z' e' q1 q2 q3 nv1).2 (by rw [sub_add_cancel]; exact nv0)
    obtain ⟨rfl, -⟩ := unique B W M cs hM χ ω hω s v Z Z' e e' hZ ⟨q6, q2, q3⟩
    intro z hz; have := q5 z hz; omega
  have pz := (hZ.1.1 z hz).1
  obtain ⟨z1, z2⟩ := c1 z hz
  have pc := fun {y} (hy : Pl χ y) => pcs cs χ hM hω hst wx wf ma hv hZ hy
  have en : ∀ j u, ip M (dd χ (HK 1 (s - 1, j))) u = -ip M (dd χ (s - 1, j)) u := fun j u => by rw [(hf_all cs χ hM hω hst _).2, ip_neg]
  refine ⟨⟨pz, by omega, by omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun b hb h1 h2 => ?_, fun b hb h1 h2 => ?_⟩
  · by_cases h : a.1 = s - 1
    · refine can_zero cs χ hZ ?_ (fun z' hz' => ?_) z hz
      · rw [(co (pC a ha)).2 h, ite_eq_left ha, sub_self]
      · obtain ⟨u1, u2⟩ := c1 z' hz'
        exact n1 cs χ hM hω (hZ.1.1 z' hz').1 (pC _ ha) (by omega) (by omega)
    · refine (pc (pC a ha)).2 (x1 a ha (by omega) (by omega)) (fun j hj => ?_) z hz
      rw [en, hC.1.2 a ha _ hj (fun e => h (by rw [e])) (by dsimp only; omega) (by dsimp only; omega), neg_zero]
  · refine (pc (pl2 cs χ (pC a ha))).1 ?_ (fun j hj => ?_) z hz
    · by_cases h : s - hh - 1 ≤ a.1
      · exact x2 a ha h (by omega)
      · refine ge_of_eq ((L_zz (m := m) cs χ hM hω hst x a).1 (x1 _ ((hC.1.1 a ha).2 1) ?_ ?_)) <;> rw [shk_fst] <;> omega
    · rw [en, n4b cs χ hM hω (pC _ hj) (pC _ ha), neg_neg, hC.1.2 _ hj a ha (fun e => by rw [← e] at h2; dsimp only at h2; omega) (by dsimp only; omega) (by dsimp only; omega)]
  · refine (pc (pD b hb)).2 ?_ (fun j hj => ?_) z hz
    · by_cases h : b.1 = s + hh + 1
      · exact y2 b hb (Or.inr h)
      · exact x3 b hb (by omega) (by omega)
    · rw [en, (hl _ hj b hb).1 (by dsimp only; omega) (by dsimp only; omega), neg_zero]
  · by_cases h : b.1 ≤ s
    · exact n1 cs χ hM hω pz (pD b hb) (by omega) (by omega)
    · refine (pc (pD b hb)).1 (x4 b hb (by omega) (by omega)) (fun j hj => ?_) z hz
      rw [en]
      exact neg_nonneg.2 (n2 cs χ hM hω (pC _ hj) (pD b hb) (by dsimp only; omega) (by dsimp only; omega))

section Cone

theorem Km_zero (s : ℤ) : Km χ ω m C D s 0 := ⟨0, fun _ => le_rfl, fun x h => absurd h (by simp), by simp⟩

theorem Km_add {s : ℤ} {v v' : B →₀ ℝ} (h : Km χ ω m C D s v) (h' : Km χ ω m C D s v') : Km χ ω m C D s (v + v') := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  obtain ⟨c', h1', h2', rfl⟩ := h'
  refine ⟨c + c', fun x => add_nonneg (h1 x) (h1' x), fun x hx => ?_, (map_add _ _ _).symm⟩
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  · exact h2 x h
  · exact h2' x h

theorem Km_smul {s : ℤ} {v : B →₀ ℝ} (h : Km χ ω m C D s v) {r : ℝ} (hr : 0 ≤ r) : Km χ ω m C D s (r • v) := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  exact ⟨r • c, fun x => mul_nonneg hr (h1 x), fun x hx => h2 x (Finsupp.support_smul hx), (map_smul _ _ _).symm⟩

theorem Km_sum {s : ℤ} {ι : Type*} (S : Finset ι) (v : ι → B →₀ ℝ) (h : ∀ i ∈ S, Km χ ω m C D s (v i)) : Km χ ω m C D s (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Km_zero cs χ s
  | insert i S hi ih => rw [Finset.sum_insert hi]; exact Km_add cs χ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Km_root {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) : Km χ ω m C D s (dd χ x) :=
  ⟨Finsupp.single x 1, fun y => by rw [Finsupp.single_apply]; split_ifs <;> norm_num, fun y hy => by
    have := Finsupp.support_single_subset hy; rw [Finset.mem_singleton] at this; rwa [this], by rw [Rh_single, one_smul]⟩

theorem Km_map {s t : ℤ} (f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (hf : ∀ x, Xm χ ω m C D s x → Km χ ω m C D t (f (dd χ x))) {v : B →₀ ℝ} (hv : Km χ ω m C D s v) : Km χ ω m C D t (f v) := by
  obtain ⟨c, h1, h2, rfl⟩ := hv
  unfold Rh; rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Km_sum cs χ _ _ fun x hx => by rw [map_smul]; exact Km_smul cs χ (hf x (h2 x hx)) (h1 x)

include hM hω hst hm in
theorem K_up_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) : Km χ ω m C D (s + 1) (upm χ ω D s (dd χ x)) := by
  by_cases h : x.1 = s
  · rw [((X3 cs χ hM hω hst hm hC hD hx).1 h).2]; exact Km_zero cs χ _
  · obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (upm χ ω D s (dd χ x))
    have := ((up_x cs χ hM hω hst hm hC hD hl hx (by have := hx.1.2.1; omega)).2.2 Z e hZ).2
    rw [hZ.2.2]
    exact Km_sum cs χ _ _ fun z hz => Km_smul cs χ (Km_root cs χ (this z hz).1) (hZ.2.1 z hz).le

include hM hω hst hm in
theorem K_dn_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {x : ℤ × B} (hx : Xm χ ω m C D s x) : Km χ ω m C D (s - 1) (dnm χ ω C s (dd χ x)) := by
  by_cases h : x.1 = s + hh - 1
  · rw [((X3 cs χ hM hω hst hm hC hD hx).2 h).2]; exact Km_zero cs χ _
  · obtain ⟨Z, e, hZ⟩ := canon_ex cs χ hM hω s (dnm χ ω C s (dd χ x))
    have := (dn_x cs χ hM hω hst hm hC hD hl hx (by have := hx.1.2.2; omega)).2.2 Z e hZ
    rw [hZ.2.2]
    exact Km_sum cs χ _ _ fun z hz => Km_smul cs χ (Km_root cs χ (this z hz)) (hZ.2.1 z hz).le

include hM hω hst hm in
/-- Proposition 11.12, the last claim -/
theorem K_all (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {v : B →₀ ℝ} (hv : Km χ ω m C D s v) :
    Km χ ω m C D (s + 1) (upm χ ω D s v) ∧ Km χ ω m C D (s - 1) (dnm χ ω C s v) :=
  ⟨Km_map cs χ (upL cs χ ω D s) (fun x hx => K_up_x cs χ hM hω hst hm hC hD hl hx) hv,
    Km_map cs χ (dnL cs χ ω C s) (fun x hx => K_dn_x cs χ hM hω hst hm hC hD hl hx) hv⟩

end Cone

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

theorem As_int {I J : ℤ → Prop} {w : (ℤ × B) →₀ ℝ} (h : w ∈ As C I) (h' : w ∈ As C J) (hn : ∀ t, I t → ¬ J t) : w = 0 := by
  ext x; by_contra hx; exact hn _ (mem_As.1 h x hx).2 (mem_As.1 h' x hx).2

theorem filt_eq (w : (ℤ × B) →₀ ℝ) (r : ℤ) {I : ℤ → Prop} (hw : w ∈ As C I) : w.filter (fun x => x.1 = r) ∈ As C fun t => t = r :=
  As_mono (fun t h => by obtain ⟨_, _, h⟩ := h; exact h) (As_sub hw fun x => x.1 = r)

theorem filt_ne (w : (ℤ × B) →₀ ℝ) (r : ℤ) {I : ℤ → Prop} (hw : w ∈ As C I) : w - w.filter (fun x => x.1 = r) ∈ As C fun t => I t ∧ t ≠ r :=
  mem_As.2 fun x hx => by
    rw [Finsupp.sub_apply, Finsupp.filter_apply] at hx
    by_cases h : x.1 = r
    · rw [ite_eq_left h, sub_self] at hx; exact absurd rfl hx
    · rw [ite_eq_right h, sub_zero] at hx; exact ⟨(mem_As.1 hw x hx).1, (mem_As.1 hw x hx).2, h⟩

include hM hω hm in
theorem prj_uniq (H : Lk χ ω st m C D θ κ) {r : ℤ} {w u u' : (ℤ × B) →₀ ℝ} (h : Prj χ m C D r w u) (h' : Prj χ m C D r w u') : u = u' := by
  rw [← sub_eq_zero]
  have h1 := Submodule.sub_mem _ h.1 h'.1
  have h2 := Submodule.sub_mem _ h'.2 h.2
  rw [sub_sub_sub_cancel_left] at h2
  obtain ⟨β, hβ, α, hα, e⟩ := Submodule.mem_sup.1 h2
  obtain ⟨b, hb, rfl⟩ := (H.bs cs χ hM hω).1 hβ
  have a0 : α = 0 := by
    refine As_int (C := C) (J := fun t => r ≤ t) (I := fun t => t < r) ?_ hα (fun t h h' => by omega)
    rw [← eq_sub_iff_add_eq'] at e; rw [e]
    exact Submodule.sub_mem _ h1.1 (H.tm cs χ hM hω (fun u t h1 h2 h3 => by omega) hb)
  rw [a0, add_zero] at e
  obtain ⟨b', hb', e'⟩ := (H.bs cs χ hM hω).1 h1.2
  have : b = b' := by rw [← H.kt cs χ hM hω hm hb, ← H.kt cs χ hM hω hm hb', e', e]
  have b0 : b = 0 := As_int hb (this ▸ hb') (fun t h h' => by omega)
  rw [← e, b0, map_zero]

include hM hω hst hm in
/-- The operators: the projections of the cut spaces are `upm` and `dnm`. -/
theorem ops (H : Lk χ ω st m C D θ κ) {s : ℤ} {w : (ℤ × B) →₀ ℝ} (hw : w ∈ Cut χ m C D s) :
    (∃ u, Prj χ m C D (s + 1) w u ∧ Rh χ u = upm χ ω D s (Rh χ w)) ∧ ∃ u, Prj χ m C D (s - 1) w u ∧ Rh χ u = dnm χ ω C s (Rh χ w) := by
  have ho := h2 cs χ hM
  have hL := per_ge cs χ hM hm
  obtain ⟨h1, b, hb, e⟩ := (H.cut cs χ hM hω hm).1 hw
  constructor
  · have hf := filt_eq b s hb
    have hn := filt_ne b s hb
    have ew : w - θ (b - b.filter fun x => x.1 = s) = θ (b.filter fun x => x.1 = s) := by rw [map_sub, e]; abel
    refine ⟨θ (b - b.filter fun x => x.1 = s), ⟨⟨?_, (H.bs cs χ hM hω).2 ⟨_, As_mono (fun t h => by omega) hn, rfl⟩⟩, ?_⟩, ?_⟩
    · rw [show θ (b - b.filter fun x => x.1 = s) = w - θ (b.filter fun x => x.1 = s) by rw [map_sub, e]]
      exact Submodule.sub_mem _ (As_mono (fun t h => by omega) h1) (H.tm cs χ hM hω (fun u t h1 h2 h3 => by omega) hf)
    · rw [ew]; exact Submodule.mem_sup_left ((H.bs cs χ hM hω).2 ⟨_, As_mono (fun t h => by omega) hf, rfl⟩)
    · rw [H.Rt cs χ, ← e, H.Rt cs χ, upm_Rh cs χ hM hω H.mD.1 (As_mono (fun t h => ⟨h.1, by omega⟩) hb)]
  · have hf := filt_eq w (s - 1) h1
    have hn := filt_ne w (s - 1) h1
    refine ⟨w - w.filter fun x => x.1 = s - 1, ⟨⟨As_mono (fun t h => by omega) hn, ?_⟩, ?_⟩, ?_⟩
    · refine Submodule.sub_mem _ ((H.bs cs χ hM hω).2 ⟨b, As_mono (fun t h => by omega) hb, e⟩) ((H.bs cs χ hM hω).2 ⟨κ (w.filter fun x => x.1 = s - 1), ?_, H.tk cs χ hM hω hm hf⟩)
      exact H.km cs χ hM hω (fun u t h1 h2 h3 => by omega) hf
    · rw [sub_sub_cancel]; exact Submodule.mem_sup_right (As_mono (fun t h => by omega) hf)
    · rw [dnm_Rh cs χ hM hω H.mC.1 (As_mono (fun t h => ⟨by omega, by omega⟩) h1)]

include hM hω hst hm in
/-- the start of the induction in Lemma 11.13 -/
theorem seed_x (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {b : ℤ × B} (hb : b ∈ D) (hbC : b ∉ C) : Xm χ ω m C D b.1 b := by
  have ho := h2 cs χ hM
  have hL := per_ge cs χ hM hm
  have pb := (hD.1.1 b hb).1
  have cp : ∀ b' ∈ D, b.1 ≤ b'.1 → b'.1 ≤ b.1 + LL - 1 → b ≠ b' → ip M (dd χ b) (ll χ ω b') = 0 := fun b' hb' h1 h2 hne =>
    hD.1.2 b' hb' b hb hne.symm (by omega) (by omega)
  refine ⟨⟨pb, le_rfl, by omega⟩, fun a ha h1 h2 => ?_, fun a ha h1 h2 => ?_, fun b' hb' h1 h2 => ?_, fun b' hb' h1 h2 => ?_⟩
  · have pa := (hC.1.1 a ha).1
    by_cases h : a.1 = b.1
    · rw [n1e cs χ hM hω pb pa h.symm, ite_eq_right (fun e : b = a => hbC (e ▸ ha))]
    · exact (hl a ha b hb).2 (by omega) (by omega)
  · have pa := (hC.1.1 a ha).1
    rw [n4b cs χ hM hω pb pa]
    exact neg_nonneg.2 (n2 cs χ hM hω pa pb (by omega) (by omega))
  · exact cp b' hb' (by omega) h2 (fun e => by rw [e] at h1; omega)
  · by_cases h : b = b'
    · rw [← h, n1e cs χ hM hω pb pb rfl, ite_eq_left rfl]; exact zero_le_one
    · exact (cp b' hb' h1 (by omega) h).ge

include hM hω hst hm in
/-- Lemma 11.13 -/
theorem span_x (H : Lk χ ω st m C D θ κ) (s : ℤ) : Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) = VV χ m C D s := by
  have ho := h2 cs χ hM
  have hL := per_ge cs χ hM hm
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩; exact X2 cs χ hM hω hst hm H hx
  have dnS : ∀ (s : ℤ) (v : B →₀ ℝ), v ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) → dnm χ ω C s v ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (s - 1) x}) := by
    intro s v hv
    have : Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) ≤ (Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (s - 1) x})).comap (dnL cs χ ω C s) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, c1, c2, c3⟩ := K_dn_x cs χ hM hω hst hm H.mC H.mD H.l hx
      change dnm χ ω C s (dd χ x) ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (s - 1) x})
      rw [c3]; unfold Rh; rw [Finsupp.linearCombination_apply]
      exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, c2 y hy, rfl⟩)
    exact this hv
  have run : ∀ b ∈ D, ∀ n : ℕ, ∃ w ∈ As C (fun t => t < b.1 - n), Rh χ w ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (b.1 - n) x}) ∧
      θ (Finsupp.single b 1) - w ∈ As C fun t => b.1 - n ≤ t := by
    intro b hb n
    have ht := H.tm cs χ hM hω (I := fun t => t = b.1) (J := fun t => b.1 - hh ≤ t ∧ t ≤ b.1) (fun u t h1 h2 h3 => ⟨by omega, by omega⟩) (sg_mem (I := fun t => t = b.1) hb rfl 1)
    suffices h : ∃ w ∈ As C (fun t => b.1 - hh ≤ t ∧ t < b.1 - n), Rh χ w ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D (b.1 - n) x}) ∧
        θ (Finsupp.single b 1) - w ∈ As C fun t => b.1 - n ≤ t by
      obtain ⟨w, a1, a2, a3⟩ := h; exact ⟨w, As_mono (fun t h => h.2) a1, a2, a3⟩
    induction n with
    | zero =>
      simp only [Nat.cast_zero, sub_zero]
      by_cases hbC : b ∈ C
      · refine ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _, ?_⟩
        have : θ (Finsupp.single b 1) = Finsupp.single b 1 := by
          refine win_inj cs χ hM hω H.mC.1 (t := b.1 - hh) (As_mono (fun t h => ⟨h.1, by omega⟩) ht) (sg_mem hbC ⟨by omega, by omega⟩ 1) (H.Rt cs χ _)
        rw [this, sub_zero]; exact sg_mem (I := fun t => b.1 ≤ t) hbC le_rfl 1
      · refine ⟨θ (Finsupp.single b 1), ?_, ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
        · refine mem_As.2 fun x hx => ?_
          obtain ⟨p1, p2, p3⟩ := mem_As.1 ht x hx
          refine ⟨p1, p2, lt_of_le_of_ne p3 fun e => hx ?_⟩
          have := late cs χ hM hω H.mC.1 (t := b.1 - hh) (As_mono (fun t h => ⟨h.1, by omega⟩) ht) p1 p2 (by omega) (fun y hy => by rw [e]; exact (mem_As.1 ht y hy).2.2)
          rw [← this, H.Rt cs χ, Rh_single, one_smul, n1e cs χ hM hω (H.mD.1.1 b hb).1 (H.mC.1.1 x p1).1 e.symm, ite_eq_right (fun e' : b = x => hbC (e' ▸ p1))]
        · rw [H.Rt cs χ, Rh_single, one_smul]; exact Submodule.subset_span ⟨b, seed_x cs χ hM hω hst hm H.mC H.mD H.l hb hbC, rfl⟩
    | succ n ih =>
      obtain ⟨w, a1, a2, a3⟩ := ih
      have hn := filt_ne w (b.1 - n - 1) a1
      have hf := filt_eq w (b.1 - n - 1) a1
      have e1 : b.1 - ((n + 1 : ℕ) : ℤ) = b.1 - n - 1 := by push_cast; ring
      rw [e1]
      refine ⟨_, As_mono (fun t h => ⟨h.1.1, by omega⟩) hn, ?_, ?_⟩
      · rw [← dnm_Rh cs χ hM hω H.mC.1 (As_mono (fun t h => ⟨by omega, by omega⟩) a1)]
        exact dnS _ _ a2
      · rw [sub_sub_eq_add_sub, add_sub_right_comm]
        exact Submodule.add_mem _ (As_mono (fun t h => by omega) a3) (As_mono (fun t h => by omega) hf)
  rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (H.bs cs χ hM hω).1 h2
  have key : ∃ w' ∈ As C (fun t => t < s), Rh χ w' ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) ∧ θ u - w' ∈ As C fun t => s ≤ t := by
    have g : ∀ b : ℤ × B, ∃ w' ∈ As C (fun t => t < s), Rh χ w' ∈ Submodule.span ℝ (dd χ '' {x | Xm χ ω m C D s x}) ∧ (u b ≠ 0 → θ (Finsupp.single b 1) - w' ∈ As C fun t => s ≤ t) := by
      intro b
      by_cases hb : u b = 0
      · exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _, fun h => absurd hb h⟩
      · obtain ⟨p1, p2⟩ := mem_As.1 hu b hb
        have e : b.1 - ((b.1 - s).toNat : ℤ) = s := by omega
        obtain ⟨w', q1, q2, q3⟩ := run b p1 (b.1 - s).toNat
        rw [e] at q1 q2 q3
        exact ⟨w', q1, q2, fun _ => q3⟩
    choose f f1 f2 f3 using g
    refine ⟨Finsupp.linearCombination ℝ f u, ?_, ?_, ?_⟩
    · rw [Finsupp.linearCombination_apply]; exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (f1 b)
    · rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]; exact Submodule.sum_mem _ fun b _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (f2 b)
    · have : (θ - Finsupp.linearCombination ℝ f) u ∈ As C fun t => s ≤ t := lin_mem fun b hb => by
        rw [LinearMap.sub_apply, Finsupp.linearCombination_single, one_smul]; exact f3 b hb
      exact this
  obtain ⟨w', q1, q2, q3⟩ := key
  have : θ u - w' = 0 := As_int (Submodule.sub_mem _ h1 q1) q3 (fun t h h' => by omega)
  rw [sub_eq_zero.1 this]; exact q2

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

theorem wwt_pos {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) : 0 < p x.2 * φ ((x.1 : ℝ) - s + 1) := by
  obtain ⟨-, h1, h2⟩ := (mem_Win cs χ).1 hx
  have h1' : (s : ℝ) ≤ x.1 := by exact_mod_cast h1
  have h2' : (x.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast h2
  exact mul_pos (hp _) (hφ _ (by linarith) (by linarith))

theorem wexp_nonneg {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) {s : ℤ} {v : B →₀ ℝ} {r : ℝ} (h : ExpW χ p φ s v r) : 0 ≤ r := by
  obtain ⟨c, hc, -, rfl⟩ := h
  exact Finset.sum_nonneg fun x hx => mul_nonneg (hc x) (wwt_pos cs χ hp hφ hx).le

theorem wexp_zero (p : B → ℝ) (φ : ℝ → ℝ) (s : ℤ) : ExpW χ p φ s 0 0 := ⟨fun _ => 0, fun _ => le_rfl, by simp, by simp⟩

theorem wexp_add {p : B → ℝ} {φ : ℝ → ℝ} {s : ℤ} {v v' : B →₀ ℝ} {r r' : ℝ} (h : ExpW χ p φ s v r) (h' : ExpW χ p φ s v' r') : ExpW χ p φ s (v + v') (r + r') := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  obtain ⟨c', hc', rfl, rfl⟩ := h'
  exact ⟨fun x => c x + c' x, fun x => add_nonneg (hc x) (hc' x), by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_smul _ _ _).symm,
    by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => (add_mul _ _ _).symm⟩

theorem wexp_smul {p : B → ℝ} {φ : ℝ → ℝ} {s : ℤ} {v : B →₀ ℝ} {r : ℝ} (h : ExpW χ p φ s v r) {q : ℝ} (hq : 0 ≤ q) : ExpW χ p φ s (q • v) (q * r) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact ⟨fun x => q * c x, fun x => mul_nonneg hq (hc x), by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _,
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm⟩

theorem wexp_sum {p : B → ℝ} {φ : ℝ → ℝ} {s : ℤ} {ι : Type*} (S : Finset ι) (v : ι → B →₀ ℝ) (r : ι → ℝ) (h : ∀ i ∈ S, ExpW χ p φ s (v i) (r i)) :
    ExpW χ p φ s (∑ i ∈ S, v i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using wexp_zero cs χ p φ s
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact wexp_add cs χ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem wexp_root (p : B → ℝ) (φ : ℝ → ℝ) {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) : ExpW χ p φ s (dd χ x) (p x.2 * φ ((x.1 : ℝ) - s + 1)) := by
  classical
  refine ⟨fun y => if y = x then 1 else 0, fun y => by beta_reduce; split_ifs <;> norm_num, ?_, ?_⟩
  · simp only [ite_smul, one_smul, zero_smul]; rw [Finset.sum_ite_eq' (Win χ s) x, ite_eq_left hx]
  · simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' (Win χ s) x, ite_eq_left hx]

include hM hω in
theorem wexp_ex (p : B → ℝ) (φ : ℝ → ℝ) {s : ℤ} {v : B →₀ ℝ} (hv : Nonneg χ ω s v) : ∃ r, ExpW χ p φ s v r := by
  obtain ⟨Z, e, hZ, he, h⟩ := canon_ex cs χ hM hω s v
  have h1 := canon1 cs χ hM hω hZ he h hv
  have := wexp_sum cs χ (p := p) (φ := φ) (s := s) Z (fun z => e z • dd χ z) _ (fun z hz => wexp_smul cs χ (wexp_root cs χ p φ ((mem_Win cs χ).2 ⟨(hZ.1 z hz).1, h1 z hz⟩)) (he z hz).le)
  rw [← h] at this
  exact ⟨_, this⟩

theorem wbdd {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) (s : ℤ) (v : B →₀ ℝ) : BddBelow {r | ExpW χ p φ s v r} := ⟨0, fun r hr => wexp_nonneg cs χ hp hφ hr⟩

theorem wleast {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) {s : ℤ} {v : B →₀ ℝ} (hv : ∃ r, ExpW χ p φ s v r) : IsLeast {r | ExpW χ p φ s v r} (WtW χ p φ s v) := by
  classical
  obtain ⟨r0, c0, hc0, hv0, hr0⟩ := hv
  let I := {x // x ∈ Win χ s}
  let w : I → ℝ := fun x => p x.1.2 * φ ((x.1.1 : ℝ) - s + 1)
  have hw : ∀ x, 0 < w x := fun x => wwt_pos cs χ hp hφ x.2
  let cost : (I → ℝ) → ℝ := fun c => ∑ x, c x * w x
  have hcost : Continuous cost := continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const
  let K : Set (I → ℝ) := {c | (∀ x, 0 ≤ c x) ∧ (∀ i : B, ∑ x, c x * (dd χ x.1) i = v i) ∧ cost c ≤ r0}
  have hKc : IsClosed K := by
    have e : K = (⋂ x : I, {c : I → ℝ | 0 ≤ c x}) ∩ ((⋂ i : B, {c : I → ℝ | ∑ x, c x * (dd χ x.1) i = v i}) ∩ {c | cost c ≤ r0}) := by
      ext c; simp only [K, Set.mem_inter_iff, Set.mem_iInter]; exact Iff.rfl
    rw [e]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      ((isClosed_iInter fun i => isClosed_eq (continuous_finsetSum _ fun x _ => (continuous_apply x).mul continuous_const) continuous_const).inter
        (isClosed_le hcost continuous_const))
  have hKb : K ⊆ Set.pi Set.univ fun x => Set.Icc 0 (r0 / w x) := by
    rintro c ⟨h1, -, h3⟩ x -
    refine ⟨h1 x, ?_⟩
    rw [le_div_iff₀ (hw x)]
    exact (Finset.single_le_sum (f := fun x => c x * w x) (fun y _ => mul_nonneg (h1 y) (hw y).le) (Finset.mem_univ x)).trans h3
  have hK : IsCompact K := (isCompact_univ_pi fun x => isCompact_Icc).of_isClosed_subset hKc hKb
  have trans1 : ∀ c : ℤ × B → ℝ, v = ∑ x ∈ Win χ s, c x • dd χ x → ∀ i : B, ∑ x : I, c x.1 * (dd χ x.1) i = v i := fun c h i => by
    rw [h, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort (Win χ s)]; rfl
  have trans2 : ∀ c : ℤ × B → ℝ, ∑ x ∈ Win χ s, c x * (p x.2 * φ ((x.1 : ℝ) - s + 1)) = cost fun x : I => c x.1 := fun c => by
    rw [← Finset.sum_coe_sort (Win χ s)]
  have hne : (fun x : I => c0 x.1) ∈ K := ⟨fun x => hc0 x.1, trans1 c0 hv0, by rw [← trans2, ← hr0]⟩
  obtain ⟨c, hcK, hmin⟩ := hK.exists_isMinOn ⟨_, hne⟩ hcost.continuousOn
  let c' : ℤ × B → ℝ := fun x => if h : x ∈ Win χ s then c ⟨x, h⟩ else 0
  have hc' : (fun x : I => c' x.1) = c := funext fun x => by simp only [c']; rw [dite_eq_left x.2]
  have hexp : ExpW χ p φ s v (cost c) := by
    refine ⟨c', fun x => by simp only [c']; split_ifs; exacts [hcK.1 _, le_rfl], ?_, by rw [trans2, hc']⟩
    ext i
    rw [← hcK.2.1 i, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort (Win χ s)]
    exact Finset.sum_congr rfl fun x _ => by rw [← hc']; rfl
  have hl : IsLeast {r | ExpW χ p φ s v r} (cost c) := by
    refine ⟨hexp, ?_⟩
    rintro r ⟨d, hd, hd1, rfl⟩
    rw [trans2]
    by_cases h : cost (fun x : I => d x.1) ≤ r0
    · exact hmin ⟨fun x => hd x.1, trans1 d hd1, h⟩
    · exact hcK.2.2.trans (not_le.1 h).le
  unfold WtW
  rw [hl.csInf_eq]; exact hl

include hM hω in
/-- the minimum exists, and the weight is sublinear and positive -/
theorem wminimum {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) (s : ℤ) :
      (∀ v, Nonneg χ ω s v → IsLeast {r | ExpW χ p φ s v r} (WtW χ p φ s v) ∧ (v ≠ 0 → 0 < WtW χ p φ s v) ∧ ∀ r : ℝ, 0 ≤ r → WtW χ p φ s (r • v) = r * WtW χ p φ s v) ∧
      ∀ v v', Nonneg χ ω s v → Nonneg χ ω s v' → WtW χ p φ s (v + v') ≤ WtW χ p φ s v + WtW χ p φ s v' := by
  have ex := fun v hv => wexp_ex cs χ hM hω p φ (s := s) (v := v) hv
  refine ⟨fun v hv => ?_, fun v v' hv hv' => ?_⟩
  · have hl := wleast cs χ hp hφ (ex v hv)
    refine ⟨hl, fun hne => ?_, fun r hr => ?_⟩
    · obtain ⟨c, hc, h1, h2⟩ := hl.1
      rw [h2]
      by_contra hn
      have h0 := le_antisymm (not_lt.1 hn) (Finset.sum_nonneg fun x hx => mul_nonneg (hc x) (wwt_pos cs χ hp hφ hx).le)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hc x) (wwt_pos cs χ hp hφ hx).le] at h0
      apply hne
      rw [h1]
      refine Finset.sum_eq_zero fun x hx => ?_
      rcases mul_eq_zero.1 (h0 x hx) with h | h
      · rw [h, zero_smul]
      · exact absurd h (wwt_pos cs χ hp hφ hx).ne'
    · rcases hr.eq_or_lt with rfl | hr
      · rw [zero_smul, zero_mul]
        exact le_antisymm (csInf_le (wbdd cs χ hp hφ s 0) (wexp_zero cs χ p φ s)) (le_csInf ⟨0, wexp_zero cs χ p φ s⟩ fun r h => wexp_nonneg cs χ hp hφ h)
      · have h1 := wexp_smul cs χ hl.1 hr.le
        refine le_antisymm (csInf_le (wbdd cs χ hp hφ s _) h1) (le_csInf ⟨_, h1⟩ fun q hq => ?_)
        have h2 := wexp_smul cs χ hq (inv_nonneg.2 hr.le)
        rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h2
        have h3 := hl.2 h2
        rwa [inv_mul_eq_div, le_div_iff₀ hr, mul_comm] at h3
  · exact csInf_le (wbdd cs χ hp hφ s _) (wexp_add cs χ (wleast cs χ hp hφ (ex v hv)).1 (wleast cs χ hp hφ (ex v' hv')).1)

include hM hω in
/-- The estimate for one root and one coordinate. -/
theorem wstar {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) {s : ℤ} {x : ℤ × B} (hx : x ∈ Win χ s) (i : B)
    (hq1 : Pl χ (s, i) → ∀ k k' : ℝ, 1 ≤ k → k ≤ k' → k' ≤ χ.order - 1 → φ (k' + 1) ≤ φ (k + 1) / Real.sin (Real.pi * k / χ.order) * Real.sin (Real.pi * k' / χ.order))
    (hq2 : Pl χ (s + 1, i) → ∀ k k' : ℝ, 0 ≤ k' → k' ≤ k → k ≤ χ.order - 2 → φ (k' + 1) ≤ φ (k + 1) / Real.sin (Real.pi * (k + 1) / χ.order) * Real.sin (Real.pi * (k' + 1) / χ.order)) :
    ∃ r, r ≤ p x.2 * φ ((x.1 : ℝ) - s + 1) ∧
      ExpW χ p φ s (dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i)) r := by
  obtain ⟨hpx, h1, h2⟩ := (mem_Win cs χ).1 hx
  have h2h : 2 ≤ χ.order := SGINST.two_le_order cs χ hM
  have hpos : (0 : ℝ) < χ.order := by positivity
  have w0 := (wwt_pos cs χ hp hφ hx).le
  set d' := dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i) with hd'
  have simp1 : ∀ j, dd χ x = ρr cs (Fs χ s) (simpleRoot j) → ∃ r, r ≤ p x.2 * φ ((x.1 : ℝ) - s + 1) ∧ ExpW χ p φ s d' r := by
    intro j hj
    by_cases e : j = i
    · refine ⟨0, w0, ?_⟩
      have : d' = 0 := by rw [hd', hj, dual cs χ hω, ite_eq_left e, e, one_smul, sub_self]
      rw [this]; exact wexp_zero cs χ p φ s
    · refine ⟨_, le_rfl, ?_⟩
      have : d' = dd χ x := by rw [hd', hj, dual cs χ hω, ite_eq_right e, zero_smul, sub_zero]
      rw [this]; exact wexp_root cs χ p φ hx
  have crd : ∀ y₀ : ℤ × B, Pl χ y₀ → y₀.2 = i → (y₀.1 = s ∨ y₀.1 = s + 1) → ∀ y, Pl χ y → (y.1 = s ∨ y.1 = s + 1) →
      ip M d' (ll χ ω y) = if y = y₀ then 0 else ip M (dd χ x) (ll χ ω y) := by
    intro y₀ hy₀ hi h0 y hy h
    have e1 : ∀ z : ℤ × B, Pl χ z → (z.1 = s ∨ z.1 = s + 1) → ll χ ω z = ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω z.2) := by
      rintro ⟨t, j⟩ hz (rfl | rfl)
      · rfl
      · exact (Fw cs χ hω hz).symm
    rw [e1 y hy h, hd', ip_sub, ip_smul, dual cs χ hω]
    by_cases e : y = y₀
    · rw [ite_eq_left e, ite_eq_left (by rw [e, hi]), ← hi, e]; ring
    · have hne : i ≠ y.2 := by
        intro h'
        apply e
        refine Prod.ext ?_ (by rw [hi, h'])
        rcases h0 with h0 | h0 <;> rcases h with h | h
        · rw [h, h0]
        · exfalso; have a : Pl χ (s, i) := by rw [← h0, ← hi]; exact hy₀
          have b : Pl χ (s + 1, i) := by rw [← h, h']; exact hy
          exact (pl_iff cs χ s i).1 b a
        · exfalso; have a : Pl χ (s + 1, i) := by rw [← h0, ← hi]; exact hy₀
          have b : Pl χ (s, i) := by rw [← h, h']; exact hy
          exact (pl_iff cs χ s i).1 a b
        · rw [h, h0]
      rw [ite_eq_right e, ite_eq_right hne]; ring
  have hsin : ∀ k : ℝ, 0 < k → k < χ.order → 0 < Real.sin (Real.pi * k / χ.order) := fun k a b =>
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [div_lt_iff₀ hpos]; nlinarith [Real.pi_pos])
  by_cases hi : Pl χ (s, i)
  ·
    have hF : ρr cs (Fs χ s) (simpleRoot i) = dd χ (s, i) := rfl
    by_cases hk : x.1 = s
    · refine simp1 x.2 ?_
      unfold dd; rw [hk]
    · obtain ⟨Z, e, hZ, hv⟩ := (remove B W M cs hM χ ω hω s x (s, i) d' hpx hi h1 h2 (crd (s, i) hi rfl (Or.inl rfl))).1 rfl (by omega)
      obtain ⟨L, hL⟩ := form cs χ hP (fun t => Real.sin (Real.pi * ((t : ℝ) - s) / χ.order)) (fun t => by
        push_cast
        rw [show Real.pi * ((t : ℝ) - 1 - s) / χ.order = Real.pi * (t - s) / χ.order - Real.pi / χ.order by ring,
          show Real.pi * ((t : ℝ) + 1 - s) / χ.order = Real.pi * (t - s) / χ.order + Real.pi / χ.order by ring, Real.sin_sub, Real.sin_add]; ring)
      have hx1 : (s : ℝ) + 1 ≤ x.1 := by exact_mod_cast (show s + 1 ≤ x.1 by omega)
      have hx2 : (x.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast h2
      have hLd : L d' = p x.2 * Real.sin (Real.pi * ((x.1 : ℝ) - s) / χ.order) := by
        rw [hd', hF, map_sub, map_smul, hL _ hpx, hL _ hi]; simp
      have hex := wexp_sum cs χ (p := p) (φ := φ) (s := s) Z (fun z => e z • dd χ z) _ (fun z hz => wexp_smul cs χ (wexp_root cs χ p φ ((mem_Win cs χ).2 ⟨(hZ z hz).1, by have := (hZ z hz).2.1; omega, (hZ z hz).2.2.1⟩)) (hZ z hz).2.2.2)
      rw [← hv] at hex
      refine ⟨_, ?_, hex⟩
      have b1 : ∀ z ∈ Z, e z * (p z.2 * φ ((z.1 : ℝ) - s + 1)) ≤
          φ ((x.1 : ℝ) - s + 1) / Real.sin (Real.pi * ((x.1 : ℝ) - s) / χ.order) * (e z * L (dd χ z)) := by
        intro z hz
        obtain ⟨a1, a2, a3, a4⟩ := hZ z hz
        have a2' : (x.1 : ℝ) ≤ z.1 := by exact_mod_cast a2
        have a3' : (z.1 : ℝ) ≤ s + χ.order - 1 := by exact_mod_cast a3
        have := hq1 hi ((x.1 : ℝ) - s) ((z.1 : ℝ) - s) (by linarith) (by linarith) (by linarith)
        rw [hL z a1]
        calc _ = (e z * p z.2) * φ ((z.1 : ℝ) - s + 1) := by ring
          _ ≤ (e z * p z.2) * _ := mul_le_mul_of_nonneg_left this (mul_nonneg a4 (hp _).le)
          _ = _ := by ring
      refine (Finset.sum_le_sum b1).trans (le_of_eq ?_)
      have b2 : ∑ z ∈ Z, e z * L (dd χ z) = L d' := by rw [hv, map_sum]; exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      rw [← Finset.mul_sum, b2, hLd]
      have := (hsin ((x.1 : ℝ) - s) (by linarith) (by linarith)).ne'
      rw [div_mul_eq_mul_div, div_eq_iff this]; ring
  ·
    have hi1 : Pl χ (s + 1, i) := (pl_iff cs χ s i).2 hi
    have him : Pl χ (s - 1, i) := (pl_iff' cs χ s i).2 hi
    have hF : ρr cs (Fs χ s) (simpleRoot i) = -dd χ (s - 1, i) := by
      have := dd_succ cs χ (t := s - 1) (i := i) him
      rwa [sub_add_cancel] at this
    by_cases hk : x.1 = s + χ.order - 1
    · obtain ⟨st, hst⟩ := ex_st cs
      refine simp1 (st x.2) ?_
      have hb := pl_hb cs χ hM hst (t := x.1) (i := x.2) hpx
      rw [show x.1 - (χ.order : ℤ) = s - 1 by omega] at hb
      have e1 := dd_succ cs χ (t := s - 1) (i := st x.2) hb
      rw [sub_add_cancel] at e1
      have e2 := dd_h cs χ hM hst (s - 1, st x.2)
      simp only [st_inv cs hst x.2] at e2
      rw [show s - 1 + (χ.order : ℤ) = x.1 by omega] at e2
      exact e2.trans e1.symm
    · obtain ⟨Z, e, hZ, hv⟩ := (remove B W M cs hM χ ω hω s x (s + 1, i) d' hpx hi1 h1 h2 (crd (s + 1, i) hi1 rfl (Or.inr rfl))).2 rfl (by omega)
      obtain ⟨L, hL⟩ := form cs χ hP (fun t => Real.sin (Real.pi * ((t : ℝ) - s + 1) / χ.order)) (fun t => by
        push_cast
        rw [show Real.pi * ((t : ℝ) - 1 - s + 1) / χ.order = Real.pi * (t - s + 1) / χ.order - Real.pi / χ.order by ring,
          show Real.pi * ((t : ℝ) + 1 - s + 1) / χ.order = Real.pi * (t - s + 1) / χ.order + Real.pi / χ.order by ring, Real.sin_sub, Real.sin_add]; ring)
      have hx1 : (s : ℝ) ≤ x.1 := by exact_mod_cast h1
      have hx2 : (x.1 : ℝ) ≤ s + χ.order - 2 := by exact_mod_cast (show x.1 ≤ s + χ.order - 2 by omega)
      have hLd : L d' = p x.2 * Real.sin (Real.pi * ((x.1 : ℝ) - s + 1) / χ.order) := by
        rw [hd', hF, map_sub, map_smul, map_neg, hL _ hpx, hL _ him]; simp
      have hex := wexp_sum cs χ (p := p) (φ := φ) (s := s) Z (fun z => e z • dd χ z) _ (fun z hz => wexp_smul cs χ (wexp_root cs χ p φ ((mem_Win cs χ).2 ⟨(hZ z hz).1, (hZ z hz).2.1, by have := (hZ z hz).2.2.1; omega⟩)) (hZ z hz).2.2.2)
      rw [← hv] at hex
      refine ⟨_, ?_, hex⟩
      have b1 : ∀ z ∈ Z, e z * (p z.2 * φ ((z.1 : ℝ) - s + 1)) ≤
          φ ((x.1 : ℝ) - s + 1) / Real.sin (Real.pi * ((x.1 : ℝ) - s + 1) / χ.order) * (e z * L (dd χ z)) := by
        intro z hz
        obtain ⟨a1, a2, a3, a4⟩ := hZ z hz
        have a2' : (s : ℝ) ≤ z.1 := by exact_mod_cast a2
        have a3' : (z.1 : ℝ) ≤ x.1 := by exact_mod_cast a3
        have := hq2 hi1 ((x.1 : ℝ) - s) ((z.1 : ℝ) - s) (by linarith) (by linarith) (by linarith)
        rw [hL z a1]
        calc _ = (e z * p z.2) * φ ((z.1 : ℝ) - s + 1) := by ring
          _ ≤ (e z * p z.2) * _ := mul_le_mul_of_nonneg_left this (mul_nonneg a4 (hp _).le)
          _ = _ := by ring
      refine (Finset.sum_le_sum b1).trans (le_of_eq ?_)
      have b2 : ∑ z ∈ Z, e z * L (dd χ z) = L d' := by rw [hv, map_sum]; exact Finset.sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
      rw [← Finset.mul_sum, b2, hLd]
      have := (hsin ((x.1 : ℝ) - s + 1) (by linarith) (by linarith)).ne'
      rw [div_mul_eq_mul_div, div_eq_iff this]; ring

include hM hω in
/-- Lowering one coordinate. -/
theorem wlower {p : B → ℝ} {φ : ℝ → ℝ} {s : ℤ} {v : B →₀ ℝ} {r : ℝ} (hv : ExpW χ p φ s v r)
    (i : B) (hS : ∀ {x : ℤ × B}, x ∈ Win χ s → ∃ r, r ≤ p x.2 * φ ((x.1 : ℝ) - s + 1) ∧
      ExpW χ p φ s (dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i)) r) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i))) :
    ∃ r', r' ≤ r ∧ ExpW χ p φ s (v - τ • ρr cs (Fs χ s) (simpleRoot i)) r' := by
  rcases h0.eq_or_lt with rfl | hpos
  · exact ⟨r, le_rfl, by rw [zero_smul, sub_zero]; exact hv⟩
  obtain ⟨c, hc, h2, h3⟩ := hv
  set m0 := ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) with hm
  have hmp : 0 < m0 := hpos.trans_le h1
  choose q hq hq' using fun x : {x // x ∈ Win χ s} => hS x.2
  set th := τ / m0 with hth
  have t0 : 0 ≤ th := by positivity
  have t1 : 0 ≤ 1 - th := by rw [hth, sub_nonneg, div_le_one hmp]; exact h1
  have hex := wexp_sum cs χ (p := p) (φ := φ) (s := s) (Finset.univ : Finset {x // x ∈ Win χ s}) _ _
    (fun x _ => wexp_smul cs χ (wexp_add cs χ (wexp_smul cs χ (wexp_root cs χ p φ x.2) t1) (wexp_smul cs χ (hq' x) t0)) (hc x.1))
  have hex2 : ExpW χ p φ s (v - τ • ρr cs (Fs χ s) (simpleRoot i))
      (∑ x : {x // x ∈ Win χ s}, c x.1 * ((1 - th) * (p x.1.2 * φ ((x.1.1 : ℝ) - s + 1)) + th * q x)) := by
    convert hex using 1
    have hm2 : m0 = ∑ x ∈ Win χ s, c x * ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) := by
      rw [hm, h2, ip_sum]; exact Finset.sum_congr rfl fun x _ => ip_smul _ _ _
    have e1 : τ = th * m0 := by rw [hth, div_mul_cancel₀ _ hmp.ne']
    rw [e1, hm2, h2, Finset.sum_coe_sort (Win χ s) (fun x => c x • ((1 - th) • dd χ x + th • (dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i)))),
      Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by module
  refine ⟨_, ?_, hex2⟩
  rw [h3, ← Finset.sum_coe_sort (Win χ s)]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hc x.1)
  nlinarith [mul_le_mul_of_nonneg_left (hq x) t0]

include hM hω in
theorem wmono {p : B → ℝ} (hp : ∀ i, 0 < p i) {φ : ℝ → ℝ} (hφ : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u) {s : ℤ} {v v' : B →₀ ℝ} (hv' : Nonneg χ ω s v') (hd : Nonneg χ ω s (v - v'))
    (hS : ∀ i, ip M (v - v') (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) = 0 ∨ ∀ {x : ℤ × B}, x ∈ Win χ s → ∃ r, r ≤ p x.2 * φ ((x.1 : ℝ) - s + 1) ∧
      ExpW χ p φ s (dd χ x - ip M (dd χ x) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) • ρr cs (Fs χ s) (simpleRoot i)) r) : WtW χ p φ s v' ≤ WtW χ p φ s v := by
  classical
  have hv : Nonneg χ ω s v := fun i => by
    have a := hv' i; have b := hd i
    rw [ip_sub] at b; linarith
  let τ : B → ℝ := fun i => ip M (v - v') (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i))
  have hτ : ∀ i, 0 ≤ τ i := hd
  have hl := wleast cs χ hp hφ (wexp_ex cs χ hM hω p φ hv)
  have key : ∀ S : Finset B, ∃ r', r' ≤ WtW χ p φ s v ∧ ExpW χ p φ s (v - ∑ i ∈ S, τ i • ρr cs (Fs χ s) (simpleRoot i)) r' := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨_, le_rfl, by rw [Finset.sum_empty, sub_zero]; exact hl.1⟩
    | insert i S hi ih =>
      obtain ⟨r1, h1, h2⟩ := ih
      have e : ip M (v - ∑ j ∈ S, τ j • ρr cs (Fs χ s) (simpleRoot j)) (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) = ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) := by
        rw [ip_sub, ip_sum, Finset.sum_eq_zero, sub_zero]
        intro j hj
        rw [ip_smul, dual cs χ hω, ite_eq_right (by rintro rfl; exact hi hj), mul_zero]
      have h3 : τ i ≤ ip M v (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i)) := by
        have := hv' i
        simp only [τ]; rw [ip_sub]; unfold ρr; linarith
      obtain ⟨r2, h4, h5⟩ : ∃ r', r' ≤ r1 ∧ ExpW χ p φ s (v - ∑ j ∈ S, τ j • ρr cs (Fs χ s) (simpleRoot j) - τ i • ρr cs (Fs χ s) (simpleRoot i)) r' := by
        rcases hS i with h | h
        · exact ⟨r1, le_rfl, by change ExpW χ p φ s (_ - (ip M (v - v') (ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i))) • _) r1; rw [h, zero_smul, sub_zero]; exact h2⟩
        · exact wlower cs χ hM hω h2 i h (hτ i) (by rw [e]; exact h3)
      refine ⟨r2, h4.trans h1, ?_⟩
      rw [Finset.sum_insert hi, add_comm (τ i • _), ← sub_sub]; exact h5
  obtain ⟨r', h1, h2⟩ := key Finset.univ
  have e : v - ∑ i, τ i • ρr cs (Fs χ s) (simpleRoot i) = v' := by
    refine coord_ext cs χ hω s fun y hy h => ?_
    have e1 : ll χ ω y = ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω y.2) := by
      obtain ⟨t, j⟩ := y
      rcases h with h | h
      · simp only at h; subst h; rfl
      · simp only at h; subst h; exact (Fw cs χ hω hy).symm
    rw [e1, ip_sub, ip_sum, Finset.sum_eq_single y.2]
    · rw [ip_smul, dual cs χ hω, ite_eq_left rfl]; simp only [τ]; rw [ip_sub]; ring
    · intro j _ hj; rw [ip_smul, dual cs χ hω, ite_eq_right hj, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [e] at h2
  exact (csInf_le (wbdd cs χ hp hφ s _) h2).trans h1

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

section Phi

variable {h : ℕ} {q η : ℝ}

theorem eta_ex (h2 : 2 ≤ h) (hq : 0 < q) : ∃ η, Eta h q η := by
  have hp := Real.pi_pos
  have h0 : (0 : ℝ) < h := by positivity
  have h2' : (2 : ℝ) ≤ h := by exact_mod_cast h2
  have hlt : Real.pi / ((h : ℝ) + 1) < Real.pi / h := div_lt_div_of_pos_left hp h0 (by linarith)
  have hc : ContinuousOn (fun η : ℝ => Real.sin (((h : ℝ) + 1) * η) + q * Real.sin (h * η)) (Set.Icc (Real.pi / ((h : ℝ) + 1)) (Real.pi / h)) := by fun_prop
  have e1 : ((h : ℝ) + 1) * (Real.pi / ((h : ℝ) + 1)) = Real.pi := by field_simp
  have e2 : (h : ℝ) * (Real.pi / h) = Real.pi := by field_simp
  have a : 0 < Real.sin (((h : ℝ) + 1) * (Real.pi / ((h : ℝ) + 1))) + q * Real.sin (h * (Real.pi / ((h : ℝ) + 1))) := by
    rw [e1, Real.sin_pi, zero_add]
    refine mul_pos hq (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    calc (h : ℝ) * (Real.pi / ((h : ℝ) + 1)) < ((h : ℝ) + 1) * (Real.pi / ((h : ℝ) + 1)) := by
          apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = Real.pi := e1
  have b : Real.sin (((h : ℝ) + 1) * (Real.pi / h)) + q * Real.sin (h * (Real.pi / h)) < 0 := by
    rw [e2, Real.sin_pi, mul_zero, add_zero, add_mul, e2, one_mul, add_comm, Real.sin_add_pi]
    refine neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    rw [div_lt_iff₀ h0]; nlinarith
  obtain ⟨η, h3, h4⟩ := intermediate_value_Icc' hlt.le hc ⟨b.le, a.le⟩
  refine ⟨η, hq, lt_of_le_of_ne h3.1 fun e => ?_, lt_of_le_of_ne h3.2 fun e => ?_, h4⟩
  · rw [← e] at h4; exact a.ne' h4
  · rw [e] at h4; exact b.ne h4

theorem Eta.pos (H : Eta h q η) : 0 < η := lt_trans (by positivity) H.2.1

theorem Eta.lt (H : Eta h q η) (h2 : 2 ≤ h) : (h : ℝ) * η < Real.pi := by
  have h0 : (0 : ℝ) < h := by positivity
  have := H.2.2.1; rw [lt_div_iff₀ h0] at this; linarith

theorem Eta.sinp (H : Eta h q η) (h2 : 2 ≤ h) {u : ℝ} (h0 : 0 < u) (h1 : u ≤ h) : 0 < Real.sin (u * η) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 H.pos) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 H.pos.le) (H.lt h2))

/-- the formula (phi2) -/
theorem Eta.phi2 (H : Eta h q η) (h2 : 2 ≤ h) (j : ℝ) : ph2 q η j = Real.sin η / Real.sin (h * η) * Real.sin ((h + 1 - j) * η) := by
  have hs := (H.sinp h2 (u := h) (by positivity) le_rfl).ne'
  have h4 := H.2.2.2
  rw [div_mul_eq_mul_div, eq_div_iff hs]
  unfold ph2
  have e1 : ((h : ℝ) + 1) * η = h * η + η := by ring
  have e2 : (j - 1) * η = j * η - η := by ring
  have e3 : ((h : ℝ) + 1 - j) * η = h * η - j * η + η := by ring
  rw [e1, Real.sin_add] at h4
  rw [e2, e3, Real.sin_add (_ - _), Real.sin_sub, Real.sin_sub, Real.cos_sub]
  have := Real.sin_sq_add_cos_sq η
  linear_combination (Real.sin (j * η) * Real.cos η - Real.cos (j * η) * Real.sin η) * h4 - Real.sin (h * η) * Real.sin (j * η) * this

theorem Eta.pos1 (H : Eta h q η) (h2 : 2 ≤ h) : ∀ u : ℝ, 1 ≤ u → u ≤ h → 0 < ph1 η u := fun u a b => H.sinp h2 (by linarith) b

theorem Eta.pos2 (H : Eta h q η) (h2 : 2 ≤ h) : ∀ u : ℝ, 1 ≤ u → u ≤ h → 0 < ph2 q η u := fun u a b => by
  rw [H.phi2 h2]
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  refine mul_pos (div_pos ?_ (H.sinp h2 (by linarith) le_rfl)) (H.sinp h2 (by linarith) (by linarith))
  have := H.sinp h2 (u := 1) one_pos h1; rwa [one_mul] at this

theorem Eta.quo (H : Eta h q η) (h2 : 2 ≤ h) {N N' : ℝ} (h0 : 0 < N') (h1 : N' ≤ N) (h3 : N < h) :
    Real.sin (N' * η) ≤ Real.sin (N * η) / Real.sin (Real.pi * N / h) * Real.sin (Real.pi * N' / h) := by
  have hh0 : (0 : ℝ) < h := by positivity
  have hm := (quot_mono (a := η) (b := Real.pi / h) (H := h) H.pos H.2.2.1 (by field_simp; exact le_rfl)).monotoneOn ⟨h0, h1.trans_lt h3⟩ ⟨h0.trans_le h1, h3⟩ h1
  have hs : 0 < Real.sin (Real.pi * N' / h) := Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by rw [div_lt_iff₀ hh0]; nlinarith [Real.pi_pos])
  have e : ∀ x : ℝ, Real.pi / h * x = Real.pi * x / h := fun x => by ring
  rw [e, e, mul_comm η, mul_comm η, div_le_iff₀ hs] at hm
  exact hm

theorem Eta.q2 (H : Eta h q η) (h2 : 2 ≤ h) : ∀ k k' : ℝ, 1 ≤ k → k ≤ k' → k' ≤ h - 1 → ph2 q η (k' + 1) ≤ ph2 q η (k + 1) / Real.sin (Real.pi * k / h) * Real.sin (Real.pi * k' / h) := by
  intro k k' a b c
  have hh0 : (0 : ℝ) < h := by positivity
  have hc : 0 ≤ Real.sin η / Real.sin (h * η) := by
    have h1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    have := H.sinp h2 (u := 1) one_pos h1; rw [one_mul] at this
    exact (div_pos this (H.sinp h2 hh0 le_rfl)).le
  have := mul_le_mul_of_nonneg_left (H.quo h2 (N := h - k) (N' := h - k') (by linarith) (by linarith) (by linarith)) hc
  have e : ∀ x : ℝ, Real.sin (Real.pi * (h - x) / h) = Real.sin (Real.pi * x / h) := fun x => by rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
  rw [e, e] at this
  rw [H.phi2 h2, H.phi2 h2, show (h : ℝ) + 1 - (k' + 1) = h - k' by ring, show (h : ℝ) + 1 - (k + 1) = h - k by ring]
  calc _ ≤ _ := this
    _ = _ := by ring

theorem Eta.q1 (H : Eta h q η) (h2 : 2 ≤ h) : ∀ k k' : ℝ, 0 ≤ k' → k' ≤ k → k ≤ h - 2 → ph1 η (k' + 1) ≤ ph1 η (k + 1) / Real.sin (Real.pi * (k + 1) / h) * Real.sin (Real.pi * (k' + 1) / h) :=
  fun k k' a b c => H.quo h2 (by linarith) (by linarith) (by linarith)

/-- the formulas (twocost) -/
theorem twocost (q η j : ℝ) : ph1 η j + q * ph1 η (j - 1) = ph2 q η j ∧ ph2 q η j + q * ph2 q η (j + 1) = (1 + q ^ 2 + 2 * q * Real.cos η) * ph1 η j := by
  unfold ph1 ph2
  refine ⟨rfl, ?_⟩
  rw [show (j - 1) * η = j * η - η by ring, show (j + 1) * η = j * η + η by ring, add_sub_cancel_right, Real.sin_add, Real.sin_sub]; ring

end Phi

theorem frm {s : ℤ} (hω : IsFundamentalWeights M ω) {y : ℤ × B} (hy : Pl χ y) (h : y.1 = s ∨ y.1 = s + 1) : ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω y.2) = ll χ ω y := by
  obtain ⟨t, j⟩ := y
  rcases h with h | h
  · simp only at h; subst h; rfl
  · simp only at h; subst h; exact Fw cs χ hω hy

theorem btw_nn (hω : IsFundamentalWeights M ω) {s : ℤ} {v v' : B →₀ ℝ} (h : Btw cs χ ω s v' v) : Nonneg χ ω s v' ∧ Nonneg χ ω s (v - v') := by
  rw [nonneg_iff cs χ hω, nonneg_iff cs χ hω]
  exact ⟨fun y hy h' => (h y hy h').1, fun y hy h' => by rw [ip_sub]; linarith [(h y hy h').2]⟩

variable {p : B → ℝ} (hp : ∀ i, 0 < p i) (hP : (FANPERRON.Gam M).mulVec p = (2 * Real.cos (Real.pi / (χ.order : ℝ))) • p) {q η : ℝ} (hη : Eta χ.order q η)

include hM hω hp hP hη in
/-- Lemma 11.14 (1) -/
theorem mm1 {s : ℤ} {v v' : B →₀ ℝ} (h : Btw cs χ ω s v' v) (he : ∀ y, Pl χ y → y.1 = s + 1 → ip M v' (ll χ ω y) = ip M v (ll χ ω y)) :
    WtW χ p (ph2 q η) s v' ≤ WtW χ p (ph2 q η) s v := by
  have h2 := SGINST.two_le_order cs χ hM
  obtain ⟨a, b⟩ := btw_nn cs χ hω h
  refine wmono cs χ hM hω hp (hη.pos2 h2) a b fun i => ?_
  by_cases hi : Pl χ (s, i)
  · exact Or.inr fun hx => wstar cs χ hM hω hp (hη.pos2 h2) hP hx i (fun _ => hη.q2 h2) fun h' => absurd hi ((pl_iff cs χ s i).1 h')
  · have hi1 := (pl_iff cs χ s i).2 hi
    left; rw [show ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i) = ll χ ω (s + 1, i) from frm cs χ hω hi1 (Or.inr rfl), ip_sub, he _ hi1 rfl, sub_self]

include hM hω hp hP hη in
/-- Lemma 11.14 (2) -/
theorem mm2 {s : ℤ} {v v' : B →₀ ℝ} (h : Btw cs χ ω s v' v) (he : ∀ y, Pl χ y → y.1 = s → ip M v' (ll χ ω y) = ip M v (ll χ ω y)) :
    WtW χ p (ph1 η) s v' ≤ WtW χ p (ph1 η) s v := by
  have h2 := SGINST.two_le_order cs χ hM
  obtain ⟨a, b⟩ := btw_nn cs χ hω h
  refine wmono cs χ hM hω hp (hη.pos1 h2) a b fun i => ?_
  by_cases hi : Pl χ (s, i)
  · left; rw [show ρr cs (Fs χ s) ((1 / 2 : ℝ) • ω i) = ll χ ω (s, i) from frm cs χ hω hi (Or.inl rfl), ip_sub, he _ hi rfl, sub_self]
  · exact Or.inr fun hx => wstar cs χ hM hω hp (hη.pos1 h2) hP hx i (fun h' => absurd h' hi) (fun _ => hη.q1 h2)

variable {C D : Set (ℤ × B)}

include hM hω in
theorem nn_Km {s : ℤ} {v : B →₀ ℝ} (h : Km χ ω m C D s v) : Nonneg χ ω s v := by
  obtain ⟨c, h1, h2, rfl⟩ := h
  unfold Rh; rw [Finsupp.linearCombination_apply]
  intro i
  rw [Finsupp.sum, ip_sum]
  refine Finset.sum_nonneg fun x hx => ?_
  rw [ip_smul]
  have := (h2 x hx).1
  exact mul_nonneg (h1 x) (nn_root cs χ hM hω ((mem_Win cs χ).2 this) i)

include hM hω hst hm hp hP hη in
/-- Proposition 11.15 -/
theorem contr (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) {s : ℤ} {v : B →₀ ℝ} (hv : Km χ ω m C D s v) :
    WtW χ p (ph2 q η) s v + q * WtW χ p (ph2 q η) (s - 1) (dnm χ ω C s v) ≤ (1 + q ^ 2 + 2 * q * Real.cos η) * WtW χ p (ph1 η) s v ∧
    WtW χ p (ph1 η) s v + q * WtW χ p (ph1 η) (s + 1) (upm χ ω D s v) ≤ WtW χ p (ph2 q η) s v := by
  classical
  have h2 := SGINST.two_le_order cs χ hM
  have hq := hη.1
  have hnv := nn_Km cs χ hM hω hv
  obtain ⟨hU, hDn⟩ := K_all cs χ hM hω hst hm hC hD hl hv
  have pC : ∀ x ∈ C, Pl χ x := fun x hx => (hC.1.1 x hx).1
  have pD : ∀ x ∈ D, Pl χ x := fun x hx => (hD.1.1 x hx).1
  constructor
  · obtain ⟨c, hc, h1, h3⟩ := (wleast cs χ hp (hη.pos1 h2) (wexp_ex cs χ hM hω p (ph1 η) hnv)).1
    have m2 : ∀ x, x ∈ (Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2) → x ∈ Win χ (s - 1) := fun x hx => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
      obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
      exact (mem_Win cs χ).2 ⟨q1, by omega, by omega⟩
    have s2 : v = ∑ x ∈ (Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2), c x • dd χ x + ∑ x ∈ (Win χ s).filter (fun x => ¬ x.1 ≤ s + χ.order - 2), c x • dd χ x := by
      conv_lhs => rw [h1]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have n2' := nn_sum cs χ (ω := ω) (s := s - 1) ((Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2)) c hc fun x hx => nn_root cs χ hM hω (m2 x hx)
    set vm := ∑ x ∈ (Win χ s).filter (fun x => x.1 ≤ s + χ.order - 2), c x • dd χ x with hvm
    have late : ∀ x ∈ (Win χ s).filter (fun x => ¬ x.1 ≤ s + χ.order - 2), Pl χ x ∧ x.1 = s + χ.order - 1 := fun x hx => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
      obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
      exact ⟨q1, by omega⟩
    have eq1 : ∀ y, Pl χ y → y.1 = s - 1 + 1 → ip M (dnm χ ω C s v) (ll χ ω y) = ip M vm (ll χ ω y) := fun y hy h => by
      have z : ip M (∑ x ∈ (Win χ s).filter (fun x => ¬ x.1 ≤ s + χ.order - 2), c x • dd χ x) (ll χ ω y) = 0 := by
        rw [ip_sum]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [ip_smul, n3 cs χ hM hω (late x hx).1 hy (Or.inr (Or.inl (by have := (late x hx).2; omega))), mul_zero]
      rw [(dnm_co cs χ hω hM pC s v hy).1 (by omega)]
      conv_lhs => rw [s2]
      rw [ip_add, z, add_zero]
    have hb : Btw cs χ ω (s - 1) (dnm χ ω C s v) vm := by
      intro y hy h
      refine ⟨(nonneg_iff cs χ hω _ _).1 (nn_Km cs χ hM hω hDn) y hy h, ?_⟩
      rcases h with h | h
      · rw [(dnm_co cs χ hω hM pC s v hy).2 h]
        split_ifs
        · rw [sub_self]; exact (nonneg_iff cs χ hω _ _).1 n2' y hy (Or.inl h)
        · rw [sub_zero]
          conv => lhs; rw [s2]
          rw [ip_add]
          refine add_le_of_nonpos_right ?_
          rw [ip_sum]
          refine Finset.sum_nonpos fun x hx => ?_
          rw [ip_smul]
          exact mul_nonpos_of_nonneg_of_nonpos (hc x) (nh cs χ hM hω (late x hx).1 hy (by have := (late x hx).2; omega))
      · exact (eq1 y hy h).le
    have b2 := mm1 cs χ hM hω hp hP hη hb eq1
    have e2 := csInf_le (wbdd cs χ hp (hη.pos2 h2) (s - 1) vm) (wexp_sum cs χ (p := p) (φ := ph2 q η) (s := s - 1) _ (fun x => c x • dd χ x) _ (fun x hx => wexp_smul cs χ (wexp_root cs χ p (ph2 q η) (m2 x hx)) (hc x)))
    have e1 := csInf_le (wbdd cs χ hp (hη.pos2 h2) s v) ⟨c, hc, h1, rfl⟩
    refine (add_le_add e1 (mul_le_mul_of_nonneg_left (b2.trans e2) hq.le)).trans (le_of_eq ?_)
    rw [h3, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 hx
    have r2 : (if x.1 ≤ s + χ.order - 2 then c x * (p x.2 * ph2 q η ((x.1 : ℝ) - ((s - 1 : ℤ) : ℝ) + 1)) else 0) = c x * (p x.2 * ph2 q η ((x.1 : ℝ) - s + 1 + 1)) := by
      split_ifs with g
      · push_cast; rw [show (x.1 : ℝ) - (s - 1) + 1 = x.1 - s + 1 + 1 by ring]
      · have : x.1 = s + χ.order - 1 := by omega
        rw [this]; push_cast
        rw [show (s : ℝ) + χ.order - 1 - s + 1 + 1 = χ.order + 1 by ring, hη.phi2 h2, show (χ.order : ℝ) + 1 - (χ.order + 1) = 0 by ring, zero_mul, Real.sin_zero]; ring
    rw [r2]
    linear_combination c x * p x.2 * (twocost q η ((x.1 : ℝ) - s + 1)).2
  · obtain ⟨c, hc, h1, h3⟩ := (wleast cs χ hp (hη.pos2 h2) (wexp_ex cs χ hM hω p (ph2 q η) hnv)).1
    have m1 : ∀ x, x ∈ (Win χ s).filter (fun x => s + 1 ≤ x.1) → x ∈ Win χ (s + 1) := fun x hx => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
      obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
      exact (mem_Win cs χ).2 ⟨q1, g', by omega⟩
    have s1 : v = ∑ x ∈ (Win χ s).filter (fun x => s + 1 ≤ x.1), c x • dd χ x + ∑ x ∈ (Win χ s).filter (fun x => ¬ s + 1 ≤ x.1), c x • dd χ x := by
      conv_lhs => rw [h1]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have n1' := nn_sum cs χ (ω := ω) (s := s + 1) ((Win χ s).filter (fun x => s + 1 ≤ x.1)) c hc fun x hx => nn_root cs χ hM hω (m1 x hx)
    set vp := ∑ x ∈ (Win χ s).filter (fun x => s + 1 ≤ x.1), c x • dd χ x with hvp
    have erl : ∀ x ∈ (Win χ s).filter (fun x => ¬ s + 1 ≤ x.1), Pl χ x ∧ x.1 = s := fun x hx => by
      obtain ⟨g, g'⟩ := Finset.mem_filter.1 hx
      obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 g
      exact ⟨q1, by omega⟩
    have eq1 : ∀ y, Pl χ y → y.1 = s + 1 → ip M (upm χ ω D s v) (ll χ ω y) = ip M vp (ll χ ω y) := fun y hy h => by
      have z : ip M (∑ x ∈ (Win χ s).filter (fun x => ¬ s + 1 ≤ x.1), c x • dd χ x) (ll χ ω y) = 0 := by
        rw [ip_sum]
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [ip_smul, n3 cs χ hM hω (erl x hx).1 hy (Or.inl (by have := (erl x hx).2; omega)), mul_zero]
      rw [(upm_co cs χ hω hM pD s v hy).1 h]
      conv_lhs => rw [s1]
      rw [ip_add, z, add_zero]
    have hb : Btw cs χ ω (s + 1) (upm χ ω D s v) vp := by
      intro y hy h
      refine ⟨(nonneg_iff cs χ hω _ _).1 (nn_Km cs χ hM hω hU) y hy h, ?_⟩
      rcases h with h | h
      · exact (eq1 y hy h).le
      · have h' := h
        obtain ⟨w, hw, hw1, rfl⟩ := wsh cs χ s hy (by omega)
        rw [(upm_co cs χ hω hM pD s v hw).2 hw1]
        split_ifs
        · rw [sub_self]; exact (nonneg_iff cs χ hω _ _).1 n1' _ hy (Or.inr h)
        · rw [sub_zero]
          conv => lhs; rw [s1]
          rw [ip_add]
          refine add_le_of_nonpos_right ?_
          rw [ip_sum]
          refine Finset.sum_nonpos fun x hx => ?_
          rw [ip_smul]
          have := (erl x hx).2
          exact mul_nonpos_of_nonneg_of_nonpos (hc x) (n2 cs χ hM hω (erl x hx).1 hy (by omega) (by omega))
    have b2 := mm2 cs χ hM hω hp hP hη hb eq1
    have e2 := csInf_le (wbdd cs χ hp (hη.pos1 h2) (s + 1) vp) (wexp_sum cs χ (p := p) (φ := ph1 η) (s := s + 1) _ (fun x => c x • dd χ x) _ (fun x hx => wexp_smul cs χ (wexp_root cs χ p (ph1 η) (m1 x hx)) (hc x)))
    have e1 := csInf_le (wbdd cs χ hp (hη.pos1 h2) s v) ⟨c, hc, h1, rfl⟩
    refine (add_le_add e1 (mul_le_mul_of_nonneg_left (b2.trans e2) hq.le)).trans (le_of_eq ?_)
    rw [h3, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨q1, q2, q3⟩ := (mem_Win cs χ).1 hx
    have r2 : (if s + 1 ≤ x.1 then c x * (p x.2 * ph1 η ((x.1 : ℝ) - ((s + 1 : ℤ) : ℝ) + 1)) else 0) = c x * (p x.2 * ph1 η ((x.1 : ℝ) - s + 1 - 1)) := by
      split_ifs with g
      · push_cast; rw [show (x.1 : ℝ) - (s + 1) + 1 = x.1 - s + 1 - 1 by ring]
      · have : x.1 = s := by omega
        rw [this]; unfold ph1; rw [show (s : ℝ) - s + 1 - 1 = 0 by ring, zero_mul, Real.sin_zero]; ring
    rw [r2]
    linear_combination c x * p x.2 * (twocost q η ((x.1 : ℝ) - s + 1)).1

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- The step from a complement `b` to the complement `b₁`. -/
def Stp (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b₁ : ℤ × B) : Prop :=
  Cpl χ ω st m N b₁ ∧ b.1 + 2 ≤ b₁.1 ∧ b₁.1 ≤ b.1 + χ.order ∧
    (∃ (c : ℝ) (g : (ℤ × B) →₀ ℝ), 0 < c ∧ (∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1) ∧ c • dd χ b₁ = -dd χ b + Rh χ g ∧
      ip M (dd χ b) (ll χ ω b₁) = -1 / c) ∧
    ∀ b', Cpl χ ω st m N b' → b.1 ≤ b'.1 → b'.1 < b₁.1 → b' = b

end Defs

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "HK" => hk cs χ st

local notation "LL" => per χ m

local notation "hh" => ((Bicolouring.order χ : ℕ) : ℤ)

variable {C D : Set (ℤ × B)} {θ κ : ((ℤ × B) →₀ ℝ) →ₗ[ℝ] ((ℤ × B) →₀ ℝ)}

local notation "GG" => SGINST.gal cs χ hM

local notation "TT" => FUSSP1.tw cs χ hM m

local notation "εε" => ((-1 : ℝ) ^ m)

/-- the places of a cluster of the roots -/
def Pt (S : ℤ → Finset (B →₀ ℝ)) : Set (ℤ × B) := {x | Pl χ x ∧ SGINST.rt cs χ x.1 x.2 ∈ S x.1}

include hM hω hst in
theorem pt_mcl {S : ℤ → Finset (B →₀ ℝ)} (hC : MGAL.MClu (GG) (per χ m) εε S) (hsh : ∀ (k t : ℤ) (a : B →₀ ℝ), a ∈ S t → (TT).S k a ∈ S (t + k * LL)) : MCl χ ω st m (Pt cs χ S) := by
  refine ⟨⟨fun x hx => ⟨hx.1, fun k => ⟨shk_pl cs χ hM hω hst hx.1 k, ?_⟩⟩, fun x hx y hy hne h0 h1 => ?_⟩, fun C' hC' hs => Set.Subset.antisymm (fun x hx => ?_) hs⟩
  · rw [rt_shk cs χ hM hω hst]; exact hsh k _ _ hx.2
  · rw [ipdl cs χ hM hω hx.1]
    rcases eq_or_lt_of_le h0 with h | h
    · refine (GG).wt_orth (hC.sub _ hx.2) ?_ fun e => hne (place_eq cs χ (by omega) e)
      have h7 := hC.sub _ hy.2; have h8 : y.1 = x.1 := by omega
      have h9 := h7; rw [h8] at h9 ⊢; exact h9
    · exact hC.van _ _ _ _ hy.2 hx.2 (by omega) (by omega)
  · by_contra hn
    refine dd_ne cs χ hM hω (hC'.1 x hx).1 ?_
    have h1 := hC.span x.1 (ρ (χ.prod false) (dd χ x)) fun s h1 h2 a ha => by
      obtain ⟨i, hi, rfl⟩ := (SGINST.mem_Frm cs χ).mp (hC.sub _ ha)
      have := hC'.2 (s, i) (hs ⟨hi, ha⟩) x hx (fun e => hn (e ▸ ⟨hi, ha⟩)) (by dsimp only; omega) (by dsimp only; omega)
      rwa [ipv cs χ hM hω (y := (s, i)) hi] at this
    rw [← c0c0 cs χ (dd χ x), h1, map_zero]

open Classical in
/-- the roots of `N` at the time `t` -/
noncomputable def Nr (N : Set (ℤ × B)) (t : ℤ) : Finset (B →₀ ℝ) := (Finset.univ.filter fun j => (t, j) ∈ N).image fun j => SGINST.rt cs χ t j

theorem mem_Nr {N : Set (ℤ × B)} {t : ℤ} {a : B →₀ ℝ} : a ∈ Nr cs χ N t ↔ ∃ j, (t, j) ∈ N ∧ SGINST.rt cs χ t j = a := by
  unfold Nr; simp [Finset.mem_image]

theorem rt_Nr {N : Set (ℤ × B)} {x : ℤ × B} : SGINST.rt cs χ x.1 x.2 ∈ Nr cs χ N x.1 ↔ x ∈ N := by
  rw [mem_Nr]
  exact ⟨fun ⟨j, h1, h2⟩ => by rwa [place_eq cs χ (x := (x.1, j)) (y := x) rfl h2] at h1, fun h => ⟨x.2, h, rfl⟩⟩

variable {N : Set (ℤ × B)}

include hM hω hst hm in
theorem mcl_span (hC : MCl χ ω st m C) (t : ℤ) (v : B →₀ ℝ) (h : ∀ a ∈ C, t ≤ a.1 → a.1 < t + LL → ip M v (ll χ ω a) = 0) : v = 0 := by
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  exact of_span cs χ hM hω hst hz t v h

include hM hω hst hm in
theorem cpl_nin (hn : {x ∈ N | 0 ≤ x.1 ∧ x.1 < LL}.ncard + 1 = Fintype.card B) {b : ℤ × B} (hN : Comp χ ω st m N) (hb : Cpl χ ω st m N b) : b ∉ N := by
  intro h
  have e : (N ∪ Set.range fun k : ℤ => SH k b) = N := Set.union_eq_left.2 (by rintro _ ⟨k, rfl⟩; exact (hN.1 b h).2 k)
  have h1 := hb.2
  rw [e] at h1
  obtain ⟨z, hz, h2⟩ := mcl_lst cs χ hM hω hst (by omega) h1
  have := of_card cs χ hM hz
  rw [← h2] at this; omega

include hM hω hst in
theorem Nr_sub (hN : Comp χ ω st m N) (t : ℤ) : Nr cs χ N t ⊆ (GG).Fr t := by
  rw [Finset.subset_iff]
  intro a ha
  obtain ⟨j, h1, h2⟩ := (mem_Nr cs χ).1 ha
  have h3 := mem_fr cs χ hM (x := (t, j)) (hN.1 (t, j) h1).1
  dsimp only at h3
  rw [h2] at h3
  exact h3

include hM hω hst in
theorem Nr_sh (hN : Comp χ ω st m N) (k t : ℤ) (a : B →₀ ℝ) (ha : a ∈ Nr cs χ N t) : (TT).S k a ∈ Nr cs χ N (t + k * LL) := by
  obtain ⟨j, h1, rfl⟩ := (mem_Nr cs χ).1 ha
  have := (rt_Nr cs χ).2 ((hN.1 _ h1).2 k)
  rwa [rt_shk cs χ hM hω hst] at this

include hM hω hst in
theorem Nr_deck (hN : Comp χ ω st m N) (t : ℤ) (a : B →₀ ℝ) (ha : a ∈ Nr cs χ N t) : εε • (GG).c a ∈ Nr cs χ N (t + LL) := by
  have := Nr_sh cs χ hM hω hst hN 1 _ _ ha
  rw [(TT).one] at this
  rwa [one_mul] at this

include hM hω hst in
theorem Nr_deck' (hN : Comp χ ω st m N) (t : ℤ) (a : B →₀ ℝ) (ha : a ∈ Nr cs χ N (t + LL)) : ∃ e ∈ Nr cs χ N t, a = εε • (GG).c e := by
  have := Nr_sh cs χ hM hω hst hN (-1) _ _ ha
  have e : t + LL + -1 * LL = t := by ring
  rw [e] at this
  refine ⟨_, this, ?_⟩
  rw [← (TT).one, ← (TT).add, add_neg_cancel, (TT).zero]

include hM hω hst in
theorem Nr_van (hN : Comp χ ω st m N) (s s' : ℤ) (a e : B →₀ ℝ) (ha : a ∈ Nr cs χ N s) (he : e ∈ Nr cs χ N s') (h1 : s < s') (h2 : s' < s + LL) : (GG).B ((GG).X e) a = 0 := by
  obtain ⟨j, h3, rfl⟩ := (mem_Nr cs χ).1 ha
  obtain ⟨j', h4, rfl⟩ := (mem_Nr cs χ).1 he
  have := hN.2 _ h4 _ h3 (fun e => by have := congrArg Prod.fst e; dsimp only at this; omega) (by dsimp only; omega) (by dsimp only; omega)
  rwa [ipdl cs χ hM hω (hN.1 _ h4).1] at this

include hM hω hst hm in
theorem Nr_line {b : ℤ × B} (hb : Cpl χ ω st m N b) (t : ℤ) : ∃ ψ : (B →₀ ℝ) →ₗ[ℝ] ℝ, ∀ v, (∀ s, t ≤ s → s < t + LL → ∀ e ∈ Nr cs χ N s, (GG).B ((GG).X e) v = 0) → ψ v = 0 → v = 0 := by
  have hL := per_pos (m := m) cs χ
  obtain ⟨k, k1, k2⟩ := shk_win (st := st) (m := m) cs χ t b
  refine ⟨(GG).B ((GG).X (SGINST.rt cs χ (SH k b).1 (SH k b).2)), fun v h1 h2 => ?_⟩
  have h3 := mcl_span cs χ hM hω hst hm hb.2 t (ρ (χ.prod false) v) fun a ha a1 a2 => by
    have pa := (hb.2.1.1 a ha).1
    rw [ipv cs χ hM hω pa, c0c0]
    rcases ha with ha | ⟨k', rfl⟩
    · exact h1 a.1 a1 a2 _ ((rt_Nr cs χ).2 ha)
    · have : k' = k := by
        change t ≤ (SH k' b).1 at a1
        change (SH k' b).1 < _ at a2
        rw [shk_fst] at a1 a2 k1 k2
        have b1 : (k' - k) * LL < 1 * LL := by linarith
        have b2 : -1 * LL < (k' - k) * LL := by linarith
        have := lt_of_mul_lt_mul_right b1 hL.le
        have := lt_of_mul_lt_mul_right b2 hL.le
        omega
      rw [this]; exact h2
  rw [← c0c0 cs χ v, h3, map_zero]

include hM hω in
theorem Nr_cb {b : ℤ × B} (hb : Cpl χ ω st m N b) (hbN : b ∉ N) (s : ℤ) (h1 : b.1 ≤ s) (h2 : s < b.1 + LL) (e : B →₀ ℝ) (he : e ∈ Nr cs χ N s) :
    (GG).B ((GG).X e) (SGINST.rt cs χ b.1 b.2) = 0 := by
  obtain ⟨j, h3, rfl⟩ := (mem_Nr cs χ).1 he
  have h4 : (s, j) ∈ N ∪ Set.range fun k : ℤ => SH k b := Or.inl h3
  have := hb.2.1.2 (s, j) h4 b (Or.inr ⟨0, shk_zero cs χ b⟩) (fun e => hbN (e ▸ h3)) (by dsimp only; omega) (by dsimp only; omega)
  rwa [ipdl cs χ hM hω (hb.2.1.1 _ h4).1] at this

include hM hω hst hm in
theorem cop_mk (hN : Comp χ ω st m N) {b : ℤ × B} (hb : Cpl χ ω st m N b) (hbN : b ∉ N) : MGAL.Cop (TT) (Nr cs χ N) b.1 (SGINST.rt cs χ b.1 b.2) :=
  { sub := Nr_sub cs χ hM hω hst hN
    deck' := Nr_deck' cs χ hM hω hst hN
    van := Nr_van cs χ hM hω hst hN
    line := Nr_line cs χ hM hω hst hm hb
    fr := mem_fr cs χ hM hb.1
    cb := Nr_cb cs χ hM hω hb hbN
    deck := Nr_deck cs χ hM hω hst hN
    nb := fun h => hbN ((rt_Nr cs χ).1 h) }

include hM hω hst in
theorem cop_bk (hN : Comp χ ω st m N) {b : ℤ × B} (hb : Pl χ b) (hC : MGAL.Cop (TT) (Nr cs χ N) b.1 (SGINST.rt cs χ b.1 b.2)) : Cpl χ ω st m N b := by
  have hL := per_pos (m := m) cs χ
  have hε : εε ≠ 0 := FUSSP1.eps_ne m
  have h1 := hC.clu hε hL
  have h2 := pt_mcl cs χ hM hω hst h1 fun k t a ha => h1.shift (TT) hε k ha
  refine ⟨hb, ?_⟩
  convert h2 using 1
  ext x
  constructor
  · rintro (h | ⟨k, rfl⟩)
    · exact ⟨(hN.1 x h).1, (MGAL.mem_Dn hL).2 (Or.inl ((rt_Nr cs χ).2 h))⟩
    · exact ⟨shk_pl cs χ hM hω hst hb k, (MGAL.mem_Dn hL).2 (Or.inr ⟨k, rfl, rt_shk cs χ hM hω hst k b⟩)⟩
  · rintro ⟨h, h'⟩
    rcases (MGAL.mem_Dn hL).1 h' with h' | ⟨k, h3, h4⟩
    · exact Or.inl ((rt_Nr cs χ).1 h')
    · exact Or.inr ⟨k, (place_eq cs χ h3 (h4.trans (rt_shk cs χ hM hω hst k b).symm)).symm⟩

include hM hω hst hm in
theorem stp_mk (hN : Comp χ ω st m N) (hn : {x ∈ N | 0 ≤ x.1 ∧ x.1 < LL}.ncard + 1 = Fintype.card B) {b b₁ : ℤ × B} (hb : Cpl χ ω st m N b) (hb₁ : Cpl χ ω st m N b₁)
    (h : MGAL.Nxt (GG) LL (Nr cs χ N) b.1 (SGINST.rt cs χ b.1 b.2) b₁.1 (SGINST.rt cs χ b₁.1 b₁.2)) : Stp χ ω st m N b b₁ := by
  classical
  have hL := per_ge cs χ hM hm
  have hc := cop_mk cs χ hM hω hst hm hN hb (cpl_nin cs χ hM hω hst hm hn hN hb)
  have hp : ip M (dd χ b) (ll χ ω b₁) = -1 := by
    rw [ipdl cs χ hM hω hb₁.1]
    exact MGAL.Nxt.pair hc (by rw [SGINST.gal_h]; exact hL) h
  have l1 := h.lt
  have l2 := h.le
  rw [SGINST.gal_h] at l2
  refine ⟨hb₁, ?_, l2, ?_, fun b' hb' h1 h2 => ?_⟩
  · by_contra h'
    rw [n3 cs χ hM hω hb.1 hb₁.1 (Or.inl (by omega))] at hp; norm_num at hp
  · obtain ⟨c, hc0, e⟩ := h.ex
    refine ⟨1, ∑ s ∈ Finset.Ioo b.1 b₁.1, ∑ j ∈ Finset.univ.filter (fun j => (s, j) ∈ N), Finsupp.single (s, j) (c s (SGINST.rt cs χ s j)), one_pos, ?_, ?_, by rw [hp]; norm_num⟩
    · have hg : ∑ s ∈ Finset.Ioo b.1 b₁.1, ∑ j ∈ Finset.univ.filter (fun j => (s, j) ∈ N), Finsupp.single (s, j) (c s (SGINST.rt cs χ s j)) ∈ As N fun t => b.1 < t ∧ t < b₁.1 :=
        Submodule.sum_mem _ fun s hs => Submodule.sum_mem _ fun j hj => sg_mem (I := fun t => b.1 < t ∧ t < b₁.1) (Finset.mem_filter.1 hj).2 (Finset.mem_Ioo.1 hs) _
      exact fun e he => mem_As.1 hg e (Finsupp.mem_support_iff.1 he)
    · have e' := congrArg (ρ (χ.prod false)) e
      rw [map_add, ← dd_rt, ← dd_rt, map_sum] at e'
      rw [one_smul, eq_neg_add_iff_add_eq, e', map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum, map_sum]
      unfold Nr
      rw [Finset.sum_image fun i _ j _ hij => congrArg Prod.snd (place_eq cs χ (x := (s, i)) (y := (s, j)) rfl hij)]
      exact Finset.sum_congr rfl fun j _ => by rw [Rh_single, map_smul, dd_rt]
  · have hc' := cop_mk cs χ hM hω hst hm hN hb' (cpl_nin cs χ hM hω hst hm hn hN hb')
    obtain ⟨q1, q2⟩ := h.gap b'.1 _ h1 h2 hc'.fr hc'.cb
    exact place_eq cs χ q1 q2

include hM hω hst hm in
/-- Lemma 11.20 -/
theorem next_x (hN : Comp χ ω st m N) (hn : {x ∈ N | 0 ≤ x.1 ∧ x.1 < LL}.ncard + 1 = Fintype.card B) :
    ∃ f : ℤ × B → ℤ × B, (∀ b, Cpl χ ω st m N b → Stp χ ω st m N b (f b)) ∧ Set.BijOn f {b | Cpl χ ω st m N b} {b | Cpl χ ω st m N b} := by
  have hL := per_ge cs χ hM hm
  have hL' : 2 * ((GG).h : ℤ) + 2 ≤ LL := by rw [SGINST.gal_h]; exact hL
  have hε : εε ≠ 0 := FUSSP1.eps_ne m
  have cp := fun {b} (hb : Cpl χ ω st m N b) => cop_mk cs χ hM hω hst hm hN hb (cpl_nin cs χ hM hω hst hm hn hN hb)
  have pk : ∀ {t : ℤ} {a : B →₀ ℝ}, a ∈ (GG).Fr t → ∃ b : ℤ × B, Pl χ b ∧ b.1 = t ∧ SGINST.rt cs χ b.1 b.2 = a := fun ha => by
    obtain ⟨i, h1, h2⟩ := (SGINST.mem_Frm cs χ).1 ha; exact ⟨(_, i), h1, rfl, h2.symm⟩
  have ex : ∀ b, ∃ b₁, Cpl χ ω st m N b → Stp χ ω st m N b b₁ := fun b => by
    by_cases hb : Cpl χ ω st m N b
    · obtain ⟨τ, a, h1, h2⟩ := (cp hb).next (SGINST.cov cs χ hM) hL'
      obtain ⟨b₁, p1, rfl, rfl⟩ := pk h1.fr
      exact ⟨b₁, fun _ => stp_mk cs χ hM hω hst hm hN hn hb (cop_bk cs χ hM hω hst hN p1 h1) h2⟩
    · exact ⟨b, fun h => absurd h hb⟩
  choose f hf using ex
  refine ⟨f, hf, fun b hb => (hf b hb).1, fun b hb b' hb' h => ?_, fun b hb => ?_⟩
  · rcases le_total b.1 b'.1 with h1 | h1
    · exact ((hf b hb).2.2.2.2 b' hb' h1 (by have := (hf b' hb').2.1; rw [h]; omega)).symm
    · exact (hf b' hb').2.2.2.2 b hb h1 (by have := (hf b hb).2.1; rw [← h]; omega)
  · obtain ⟨τ, a, h1, h2⟩ := (cp hb).prev (SGINST.cov cs χ hM) hε hL'
    obtain ⟨b₀, p1, rfl, rfl⟩ := pk h1.fr
    have h3 := cop_bk cs χ hM hω hst hN p1 h1
    have s1 := stp_mk cs χ hM hω hst hm hN hn h3 hb h2
    have s2 := hf b₀ h3
    refine ⟨b₀, h3, ?_⟩
    rcases lt_trichotomy (f b₀).1 b.1 with h | h | h
    · have := s1.2.2.2.2 _ s2.1 (by have := s2.2.1; omega) h
      have h4 := s2.2.1; rw [this] at h4; omega
    · exact (hf b hb).2.2.2.2 _ s2.1 h.ge (by have := (hf b hb).2.1; omega)
    · have := s2.2.2.2.2 _ hb (by have := s1.2.1; omega) h
      have h4 := s1.2.1; rw [this] at h4; omega

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "SH" => FUSSPL.shk χ st m

local notation "LL" => per χ m

local notation "sg" => FUSSPL.sgv

local notation "c0" => χ.prod false

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "Vx" => FUSS.FussVtx B

local notation "CP" => FUSSRED.Cop Bool (FUSS.FussVtx B)

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)

open Classical in
/-- the vertex of `CPF^(m)(W)` of a class -/
noncomputable def Ps (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (v : Set ((ℤ × B) × (B →₀ ℝ))) : FUSS.FussVtx B :=
  if h : v.Nonempty then vt (pr cs χ h.some.1) h.some.2 else vt (0, 0) 0

/-- `v` is a vertex `[x; g l_x]` -/
def IsV (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (v : Set ((ℤ × B) × (B →₀ ℝ))) : Prop := ∃ x g, Pl χ x ∧ v = cls χ st m x (ρ g (ll χ ω x))

theorem sg_zp (k : ℤ) (y : B →₀ ℝ) : sg (m * k) y = (((-1 : ℝ) ^ m) ^ k) • y := by
  rw [← zpow_natCast (-1 : ℝ) m, ← zpow_mul]
  by_cases h : Even ((m : ℤ) * k)
  · rw [FUSSPL.sgv_even h, h.neg_one_zpow, one_smul]
  · rw [FUSSPL.sgv_odd h, (Int.not_even_iff_odd.1 h).neg_one_zpow, neg_one_smul]

include hω in
theorem ll_lw {x : ℤ × B} (hx : Pl χ x) (g : W) : ρ g (ll χ ω x) = ρ (g * c0) (FUSSP1.lw χ (pr cs χ x)) := by
  rw [ll_xv cs χ hω hx, ← mulA]; rfl

include hM hω hst in
/-- each element of the class `[x; g l_x]` is a pair of the same kind -/
theorem cls_el {x : ℤ × B} (hx : Pl χ x) (g : W) {q : (ℤ × B) × (B →₀ ℝ)} (hq : q ∈ cls χ st m x (ρ g (ll χ ω x))) :
    ∃ k : ℤ, ∃ g' : W, q.1 = SH k x ∧ q.2 = ρ g' (ll χ ω q.1) ∧ q.2 = sg (m * k) (ρ g (ll χ ω x)) ∧ Pl χ q.1 := by
  obtain ⟨k, rfl⟩ := hq
  refine ⟨k, g * (gam χ ^ k)⁻¹, rfl, ?_, rfl, shk_pl cs χ hM hω hst hx k⟩
  dsimp only
  rw [shk_ll cs χ hM hω hst, FUSSPL.sgv_map, ← mulA, inv_mul_cancel_right]

theorem cls_ne (x : ℤ × B) (y : B →₀ ℝ) : (cls χ st m x y).Nonempty := ⟨_, 0, rfl⟩

include hV hM hω hst in
theorem vt_eq {x : ℤ × B} (hx : Pl χ x) (g : W) (k : ℤ) : vt (pr cs χ (SH k x)) (sg (m * k) (ρ g (ll χ ω x))) = vt (pr cs χ x) (ρ g (ll χ ω x)) := by
  obtain ⟨-, g', -, h2, -, h4⟩ := cls_el cs χ hM hω hst hx g (q := (SH k x, sg (m * k) (ρ g (ll χ ω x)))) ⟨k, rfl⟩
  dsimp only at h2 h4
  rw [h2, ll_lw cs χ hω h4, ll_lw cs χ hω hx]
  refine ((hV.eqv _ _ (pr_pl cs χ hx) (pr_pl cs χ h4) _ _).2 ⟨k, pr_shk cs χ hM hω hst k x, ?_⟩).symm
  dsimp only
  rw [← ll_lw cs χ hω h4, ← h2, ← ll_lw cs χ hω hx, sg_zp]

include hV hM hω hst in
theorem Ps_cls {x : ℤ × B} (hx : Pl χ x) (g : W) : Ps cs χ vt (cls χ st m x (ρ g (ll χ ω x))) = vt (pr cs χ x) (ρ g (ll χ ω x)) := by
  have hn := cls_ne (st := st) (m := m) cs χ x (ρ g (ll χ ω x))
  unfold Ps
  rw [dif_pos hn]
  obtain ⟨k, g', h1, h2, h3, h4⟩ := cls_el cs χ hM hω hst hx g hn.some_mem
  rw [h3, h1]; exact vt_eq cs χ hM hω hst hV hx g k

theorem cls_sh {x : ℤ × B} (y : B →₀ ℝ) (k : ℤ) (hst : ∀ i, ρ (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) : cls χ st m (SH k x) (sg (m * k) y) = cls χ st m x y := by
  ext q; constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j + k, by rw [shk_shk cs χ hst, FUSSPL.sgv_add, mul_add]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j - k, by rw [shk_shk cs χ hst, FUSSPL.sgv_add, ← mul_add, sub_add_cancel]⟩

include hV hM hω hst in
theorem Ps_inj {v v' : Cl} (hv : IsV cs χ ω st m v) (hv' : IsV cs χ ω st m v') (h : Ps cs χ vt v = Ps cs χ vt v') : v = v' := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  obtain ⟨x', g', hx', rfl⟩ := hv'
  rw [Ps_cls cs χ hM hω hst hV hx, Ps_cls cs χ hM hω hst hV hx', ll_lw cs χ hω hx, ll_lw cs χ hω hx'] at h
  obtain ⟨k, h1, h2⟩ := (hV.eqv _ _ (pr_pl cs χ hx) (pr_pl cs χ hx') _ _).1 h
  dsimp only at h1 h2
  rw [← pr_shk cs χ hM hω hst] at h1
  rw [← ll_lw cs χ hω hx, ← ll_lw cs χ hω hx', ← sg_zp] at h2
  rw [h2, pr_inj cs χ h1, cls_sh cs χ _ _ hst]

include hV hM hω hst in
theorem rv_Ps {v : Cl} (hv : IsV cs χ ω st m v) (b : Bool) : rv χ m (b, v) = FUSSRAY.ray χ m b (Ps cs χ vt v) := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  have hn := cls_ne (st := st) (m := m) cs χ x (ρ g (ll χ ω x))
  unfold rv Ps
  rw [dif_pos hn, dif_pos hn]
  obtain ⟨k, g', h1, h2, h3, h4⟩ := cls_el cs χ hM hω hst hx g hn.some_mem
  have h5 := hV.ray (pr cs χ hn.some.1) (pr_pl cs χ h4) (g' * c0) b
  rw [← ll_lw cs χ hω h4, ← h2] at h5
  rw [h5]; rfl

include hM hω hst in
/-- the vectors do not depend on the lift -/
theorem rv_cls {x : ℤ × B} (hx : Pl χ x) (g : W) (b : Bool) : rv χ m (b, cls χ st m x (ρ g (ll χ ω x))) =
    ROTCM.rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (ρ g (ll χ ω x), 0) := by
  by_cases h0 : 1 ≤ m
  · obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ h0
    rw [rv_Ps cs χ hM hω hst hV ⟨x, g, hx, rfl⟩, Ps_cls cs χ hM hω hst hV hx, ll_lw cs χ hω hx, hV.ray _ (pr_pl cs χ hx)]; rfl
  · obtain rfl : m = 0 := by omega
    have hn := cls_ne (st := st) (m := 0) cs χ x (ρ g (ll χ ω x))
    unfold rv
    rw [dif_pos hn]
    obtain ⟨k, g', h1, h2, h3, h4⟩ := cls_el cs χ hM hω hst hx g hn.some_mem
    rw [h3, FUSSPL.sgv_even (by simp)]
    simp

include hV hM hω hst in
theorem lkd_iff {v v' : Cl} (hv : IsV cs χ ω st m v) (hv' : IsV cs χ ω st m v') : Lkd χ ω st m v v' ↔ FUSSFAN.LK cs χ m vt (Ps cs χ vt v) (Ps cs χ vt v') := by
  constructor
  · rintro ⟨x, x', g, hx, hx', h1, h2, rfl, rfl, h3⟩
    refine ⟨pr cs χ x, pr cs χ x', g * c0, pr_pl cs χ hx, pr_pl cs χ hx', h1, by change x'.1 - x.1 < per χ m; omega, ?_, ?_, ?_⟩
    · refine h3.imp id fun h => ?_
      rw [pr_gf cs χ hM hω hx'] at h; linarith
    · rw [Ps_cls cs χ hM hω hst hV hx, ← ll_lw cs χ hω hx]
    · rw [Ps_cls cs χ hM hω hst hV hx', ← ll_lw cs χ hω hx']
  · rintro ⟨p, p', w, hp, hp', h1, h2, h3, h4, h5⟩
    obtain ⟨x, hx, rfl⟩ := pl_pr cs χ hp
    obtain ⟨x', hx', rfl⟩ := pl_pr cs χ hp'
    have e : ∀ {x : ℤ × B}, Pl χ x → ρ w (FUSSP1.lw χ (pr cs χ x)) = ρ (w * c0) (ll χ ω x) := fun hx => by
      rw [ll_lw cs χ hω hx, mul_assoc, HXT190.colour_prod_sq, mul_one]
    rw [e hx, ← Ps_cls cs χ hM hω hst hV hx] at h4
    rw [e hx', ← Ps_cls cs χ hM hω hst hV hx'] at h5
    refine ⟨x, x', w * c0, hx, hx', h1, ?_, Ps_inj cs χ hM hω hst hV hv ⟨_, _, hx, rfl⟩ h4, Ps_inj cs χ hM hω hst hV hv' ⟨_, _, hx', rfl⟩ h5, ?_⟩
    · have : x'.1 - x.1 < per χ m := h2
      omega
    · refine h3.imp id fun h => ?_
      rw [pr_gf cs χ hM hω hx', h, mul_zero]

/-- `A0` is the set of the vertices of the classes in `A` -/
def Co (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (A0 : Finset (FUSS.FussVtx B)) : Prop :=
  (∀ v ∈ A, IsV cs χ ω st m v) ∧ ∀ w, w ∈ A0 ↔ ∃ v ∈ A, Ps cs χ vt v = w

theorem fct_isV {C : Set (ℤ × B)} (hC : MCl χ ω st m C) (g : W) (s : ℤ) : ∀ v ∈ Fct χ ω st m C g s, IsV cs χ ω st m v := by
  rintro v ⟨a, ha, -, -, rfl⟩; exact ⟨a, g, (hC.1.1 a ha).1, rfl⟩

include hV hM hω hst hm in
theorem fct_fa {C : Set (ℤ × B)} (hC : MCl χ ω st m C) (g : W) (s : ℤ) : ∃ A0, FUSSFAN.Fa cs χ m A0 ∧ Co cs χ ω st m vt (Fct χ ω st m C g s) A0 := by
  obtain ⟨z, hz, rfl⟩ := mcl_lst cs χ hM hω hst (by omega) hC
  have hp := per_pos (m := m) cs χ
  choose x hx hxz using of_list cs χ hM hz
  choose k k1 k2 using fun i => shk_win (st := st) (m := m) cs χ s (x i)
  have hu : ∀ i, SH (k i) (x i) ∈ Of cs χ hM m z := fun i => (hC.1.1 _ (hx i)).2 _
  have hpl : ∀ i, Pl χ (SH (k i) (x i)) := fun i => (hC.1.1 _ (hu i)).1
  have hfa := FUSSFAN.win_fa cs χ hV (z := fun i => pr cs χ (SH (k i) (x i))) (s := s) (g := g * c0) (fun i => ⟨pr_pl cs χ (hpl i), k1 i, k2 i⟩) fun i j hne hle => by
    have := hC.1.2 _ (hu j) _ (hu i) (fun e => hne (by rw [e])) (by have : (SH (k i) (x i)).1 ≤ (SH (k j) (x j)).1 := hle; omega) (by have := k1 i; have := k2 j; omega)
    rw [pr_gf cs χ hM hω (hpl j)] at this
    linarith
  have hinj : Function.Injective fun i => vt (pr cs χ (SH (k i) (x i))) (ρ (g * c0) (FUSSP1.lw χ (pr cs χ (SH (k i) (x i))))) := fun i j h => by
    obtain ⟨n, h1, -⟩ := (hV.eqv _ _ (pr_pl cs χ (hpl i)) (pr_pl cs χ (hpl j)) _ _).1 h
    dsimp only at h1
    rw [← pr_shk cs χ hM hω hst, shk_shk cs χ hst] at h1
    have h2 := congrArg (SH (-k j)) (pr_inj cs χ h1)
    rw [shk_shk cs χ hst, shk_shk cs χ hst, neg_add_cancel, shk_zero] at h2
    have h3 := congrArg (pr cs χ) h2
    rw [pr_shk cs χ hM hω hst, hxz, hxz] at h3
    exact (hz.inj (FUSSP1.same_lbl cs χ m (hz.lbl i) (hz.lbl j) h3).2).symm
  refine ⟨_, ⟨hfa, by rw [Finset.card_image_of_injective _ hinj]; rfl⟩, fct_isV cs χ hC g s, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨_, ⟨_, hu i, k1 i, by have := k2 i; omega, rfl⟩, by rw [Ps_cls cs χ hM hω hst hV (hpl i), ll_lw cs χ hω (hpl i)]⟩
  · rintro ⟨_, ⟨a, ha, a1, a2, rfl⟩, rfl⟩
    obtain ⟨n, n1, n2⟩ := shk_win (st := st) (m := m) cs χ 0 a
    obtain ⟨i, hi⟩ := of_win cs χ hM hz ((hC.1.1 _ ha).2 n) n1 (by linarith)
    have e1 : x i = SH n a := pr_inj cs χ ((hxz i).trans hi.symm)
    have e2 : SH (k i) (x i) = SH (k i + n) a := by rw [e1, shk_shk cs χ hst]
    have e3 : k i + n = 0 := by
      have b1 := k1 i; have b2 := k2 i
      rw [e2, shk_fst] at b1 b2
      have b3 : (k i + n) * LL < 1 * LL := by omega
      have b4 : -1 * LL < (k i + n) * LL := by omega
      have := lt_of_mul_lt_mul_right b3 hp.le
      have := lt_of_mul_lt_mul_right b4 hp.le
      omega
    rw [e3, shk_zero] at e2
    refine ⟨i, Finset.mem_univ _, ?_⟩
    have hap := (hC.1.1 _ ha).1
    rw [Ps_cls cs χ hM hω hst hV hap, ll_lw cs χ hω hap, e2]

include hV hM hω hst hm in
theorem fa_fct {A0 : Finset Vx} (h : FUSSFAN.Fa cs χ m A0) : ∃ C g, MCl χ ω st m C ∧ Co cs χ ω st m vt (Fct χ ω st m C g 0) A0 := by
  obtain ⟨z, u, hz, rfl⟩ := (hV.full A0).1 h
  have hC := of_mcl cs χ hM hω hst hz
  have e : ∀ {x : ℤ × B}, Pl χ x → ρ u (FUSSP1.lw χ (pr cs χ x)) = ρ (u * c0) (ll χ ω x) := fun hx => by
    rw [ll_lw cs χ hω hx, mul_assoc, HXT190.colour_prod_sq, mul_one]
  refine ⟨_, u * c0, hC, fct_isV cs χ hC _ 0, fun w => ?_⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    obtain ⟨x, hx, hxz⟩ := of_list cs χ hM hz i
    have h1 := (hz.lbl i).2
    rw [← hxz] at h1 ⊢
    have h2 : x.1 < per χ m := h1.2
    exact ⟨_, ⟨x, hx, h1.1, by omega, rfl⟩, by rw [Ps_cls cs χ hM hω hst hV hx.1, e hx.1]⟩
  · rintro ⟨_, ⟨a, ha, a1, a2, rfl⟩, rfl⟩
    obtain ⟨i, hi⟩ := of_win cs χ hM hz ha a1 (by omega)
    exact ⟨i, Finset.mem_univ _, by rw [Ps_cls cs χ hM hω hst hV ha.1, ← e ha.1, hi]⟩

include hV hM hω hst hm in
theorem lkp_pr {C D : Set (ℤ × B)} {A A' : Set Cl} (h : LkP χ ω st m C D A A') : ∃ A0 A0', FUSSFAN.Pr cs χ m vt A0 A0' ∧ Co cs χ ω st m vt A A0 ∧ Co cs χ ω st m vt A' A0' := by
  obtain ⟨hC, hD, ⟨g, s, rfl⟩, ⟨g', s', rfl⟩, hl⟩ := h
  obtain ⟨A0, h1, h2⟩ := fct_fa cs χ hM hω hst hm hV hC g s
  obtain ⟨A0', h3, h4⟩ := fct_fa cs χ hM hω hst hm hV hD g' s'
  refine ⟨A0, A0', ⟨h1, h3, fun v hv v' hv' => ?_⟩, h2, h4⟩
  obtain ⟨a, ha, rfl⟩ := (h2.2 v).1 hv
  obtain ⟨a', ha', rfl⟩ := (h4.2 v').1 hv'
  exact (lkd_iff cs χ hM hω hst hV (h2.1 a ha) (h4.1 a' ha')).1 (hl a ha a' ha')

include hV hM hω hst hm in
theorem pr_lkp {A0 A0' : Finset Vx} (h : FUSSFAN.Pr cs χ m vt A0 A0') : ∃ C D A A', LkP χ ω st m C D A A' ∧ Co cs χ ω st m vt A A0 ∧ Co cs χ ω st m vt A' A0' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨C, g, hC, c1⟩ := fa_fct cs χ hM hω hst hm hV h1
  obtain ⟨D, g', hD, c2⟩ := fa_fct cs χ hM hω hst hm hV h2
  refine ⟨C, D, _, _, ⟨hC, hD, ⟨g, 0, rfl⟩, ⟨g', 0, rfl⟩, fun v hv v' hv' => ?_⟩, c1, c2⟩
  exact (lkd_iff cs χ hM hω hst hV (c1.1 v hv) (c2.1 v' hv')).2 (h3 _ ((c1.2 _).2 ⟨v, hv, rfl⟩) _ ((c2.2 _).2 ⟨v', hv', rfl⟩))

/-- the vertex of a copy -/
noncomputable def Th (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (a : Bool × Set ((ℤ × B) × (B →₀ ℝ))) : FUSSRED.Cop Bool (FUSS.FussVtx B) := ⟨a.1, Ps cs χ vt a.2⟩

/-- `c` is the set of the vertices of `S` -/
def Cw (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (S : Set (Bool × Set ((ℤ × B) × (B →₀ ℝ)))) (c : Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) : Prop :=
  (∀ a ∈ S, IsV cs χ ω st m a.2) ∧ ∀ w, w ∈ c ↔ ∃ a ∈ S, Th cs χ vt a = w

variable {cs χ}

theorem Co.cw {A A' : Set Cl} {A0 A0' : Finset Vx} (h : Co cs χ ω st m vt A A0) (h' : Co cs χ ω st m vt A' A0') : Cw cs χ ω st m vt (Vs A A') (FUSSFAN.cc A0 A0') := by
  refine ⟨?_, fun w => ?_⟩
  · rintro a (⟨-, ha⟩ | ⟨-, ha⟩)
    · exact h.1 _ ha
    · exact h'.1 _ ha
  · rw [FUSSFAN.mem_cc, h.2, h'.2]
    obtain ⟨b, w⟩ := w
    constructor
    · rintro (⟨hb, v, hv, hw⟩ | ⟨hb, v, hv, hw⟩) <;> dsimp only at hb hw <;> subst hb <;> subst hw
      · exact ⟨(false, v), Or.inl ⟨rfl, hv⟩, rfl⟩
      · exact ⟨(true, v), Or.inr ⟨rfl, hv⟩, rfl⟩
    · rintro ⟨⟨b', v⟩, hv, e⟩
      obtain ⟨rfl, rfl⟩ := FUSSRED.Cop.mk.inj e
      rcases hv with ⟨hb, hv⟩ | ⟨hb, hv⟩
      · exact Or.inl ⟨hb, v, hv, rfl⟩
      · exact Or.inr ⟨hb, v, hv, rfl⟩

variable {S S' : Set (Bool × Set ((ℤ × B) × (B →₀ ℝ)))} {c c' : Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))}

include hV hM hω hst in
theorem Cw.inj (h : Cw cs χ ω st m vt S c) (h' : Cw cs χ ω st m vt S' c') {a a' : Bool × Cl} (ha : a ∈ S) (ha' : a' ∈ S') (e : Th cs χ vt a = Th cs χ vt a') : a = a' := by
  obtain ⟨e1, e2⟩ := FUSSRED.Cop.mk.inj e
  exact Prod.ext e1 (Ps_inj cs χ hM hω hst hV (h.1 a ha) (h'.1 a' ha') e2)

theorem Cw.mem (h : Cw cs χ ω st m vt S c) {a : Bool × Cl} (ha : a ∈ S) : Th cs χ vt a ∈ c := (h.2 _).2 ⟨a, ha, rfl⟩

include hV hM hω hst in
theorem Cw.mem' (h : Cw cs χ ω st m vt S c) (h' : Cw cs χ ω st m vt S' c') {a : Bool × Cl} (ha : a ∈ S') (hc : Th cs χ vt a ∈ c) : a ∈ S := by
  obtain ⟨a', h1, h2⟩ := (h.2 _).1 hc
  rwa [h.inj hM hω hst hV h' h1 ha h2] at h1

include hV hM hω hst in
theorem Cw.sub (h : Cw cs χ ω st m vt S c) (h' : Cw cs χ ω st m vt S' c') : S ⊆ S' ↔ c ⊆ c' := by
  rw [Finset.subset_iff]
  constructor
  · intro hs w hw
    obtain ⟨a, ha, rfl⟩ := (h.2 w).1 hw
    exact h'.mem (hs ha)
  · exact fun hs a ha => h'.mem' hM hω hst hV h ha (hs (h.mem ha))

include hV hM hω hst in
theorem Cw.eq (h : Cw cs χ ω st m vt S c) (h' : Cw cs χ ω st m vt S' c') : S = S' ↔ c = c' := by
  rw [Set.Subset.antisymm_iff, Finset.Subset.antisymm_iff, h.sub hM hω hst hV h', h'.sub hM hω hst hV h]

include hV hM hω hst in
theorem Cw.er (h : Cw cs χ ω st m vt S c) {a : Bool × Cl} (ha : a ∈ S) : Cw cs χ ω st m vt (S \ {a}) (c.erase (Th cs χ vt a)) := by
  refine ⟨fun b hb => h.1 b hb.1, fun w => ?_⟩
  rw [Finset.mem_erase, h.2]
  constructor
  · rintro ⟨hne, b, hb, rfl⟩
    exact ⟨b, ⟨hb, fun e => hne (by rw [e])⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun e => hb.2 (h.inj hM hω hst hV h hb.1 ha e), b, hb.1, rfl⟩

include hV hM hω hst in
theorem Cw.ray (h : Cw cs χ ω st m vt S c) {a : Bool × Cl} (ha : a ∈ S) : rv χ m a = FUSSRAY.ray χ m (Th cs χ vt a).cp (Th cs χ vt a).vx := rv_Ps cs χ hM hω hst hV (h.1 a ha) a.1

include hV hM hω hst in
theorem Cw.card (h : Cw cs χ ω st m vt S c) : S.ncard = c.card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun a _ => Th cs χ vt a) (fun a ha => h.mem ha) (fun a b ha hb e => h.inj hM hω hst hV h ha hb e) fun w hw => ?_
  obtain ⟨a, h1, h2⟩ := (h.2 w).1 hw
  exact ⟨a, h1, h2⟩

include hV hM hω hst in
theorem Cw.im (h : Cw cs χ ω st m vt S c) : rv χ m '' S = (fun a : CP => FUSSRAY.ray χ m a.cp a.vx) '' (c : Set CP) := by
  ext z; constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, h.mem ha, (h.ray hM hω hst hV ha).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (h.2 w).1 hw
    exact ⟨a, ha, h.ray hM hω hst hV ha⟩

include hV hM hω hst in
theorem Cw.cone (h : Cw cs χ ω st m vt S c) {z : (B →₀ ℝ) × (B →₀ ℝ)} (hz : z ∈ Cn χ m S) : z ∈ F75.coneOf (fun a : CP => FUSSRAY.ray χ m a.cp a.vx) c := by
  classical
  obtain ⟨l, h1, h2, rfl⟩ := hz
  refine ⟨fun w => ∑ a ∈ l.support.filter fun a => Th cs χ vt a = w, l a, fun w _ => Finset.sum_nonneg fun a _ => h1 a, ?_⟩
  unfold Finsupp.sum
  rw [← Finset.sum_fiberwise_of_maps_to (g := Th cs χ vt) (t := c) fun a ha => h.mem (h2 a ha)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ha
  change l a • rv χ m a = _
  rw [h.ray hM hω hst hV (h2 a h3), h4]

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation cs

local notation "c0" => χ.prod false

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

local notation "Vx" => FUSS.FussVtx B

local notation "CP" => FUSSRED.Cop Bool (FUSS.FussVtx B)

set_option quotPrecheck false in
local notation "RR" => fun a : FUSSRED.Cop Bool (FUSS.FussVtx B) => FUSSRAY.ray χ m a.cp a.vx

variable {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt)

section Sums

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq ι]

theorem sm1 (r : ι → E) (t l : ι → ℝ) {c F G : Finset ι} (hF : F ⊆ c) (hG : G ⊆ c) :
    ∑ w ∈ c, ((if w ∈ F then t w else 0) - if w ∈ G then l w else 0) • r w = ∑ w ∈ F, t w • r w - ∑ w ∈ G, l w • r w := by
  simp only [sub_smul, ite_smul, zero_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hF, Finset.inter_eq_right.2 hG]

theorem sm2 (r : ι → E) {c : Finset ι} {a b : ι} (ha : a ∈ c) (hb : b ∈ c) :
    ∑ w ∈ c, ((if w = a then (1 : ℝ) else 0) - if w = b then 1 else 0) • r w = r a - r b := by
  simp only [sub_smul, ite_smul, zero_smul, one_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' c a, Finset.sum_ite_eq' c b, ite_eq_left ha, ite_eq_left hb]

theorem sm3 (r : ι → E) {c : Finset ι} {a b d : ι} (ha : a ∈ c) (hb : b ∈ c) (hd : d ∈ c) (x : ℝ) :
    ∑ w ∈ c, (((if w = a then (1 : ℝ) else 0) + if w = b then 1 else 0) - if w = d then x else 0) • r w = r a + r b - x • r d := by
  simp only [sub_smul, add_smul, ite_smul, zero_smul, one_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' c a, Finset.sum_ite_eq' c b, Finset.sum_ite_eq' c d, ite_eq_left ha, ite_eq_left hb, ite_eq_left hd]

theorem sm4 (r : ι → E) {c F : Finset ι} (hF : F ⊆ c) : ∑ w ∈ c, (if w ∈ F then (1 : ℝ) else 0) • r w = ∑ w ∈ F, r w := by
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hF]

end Sums

theorem Vs_sub {α : Type} {A A' E E' : Set α} : Vs A A' ⊆ Vs E E' ↔ A ⊆ E ∧ A' ⊆ E' := by
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases h (show (false, v) ∈ Vs A A' from Or.inl ⟨rfl, hv⟩) with h1 | h1
      · exact h1.2
      · exact absurd h1.1 (by simp)
    · rcases h (show (true, v) ∈ Vs A A' from Or.inr ⟨rfl, hv⟩) with h1 | h1
      · exact absurd h1.1 (by simp)
      · exact h1.2
  · rintro ⟨h1, h2⟩ a (⟨e, h⟩ | ⟨e, h⟩)
    · exact Or.inl ⟨e, h1 h⟩
    · exact Or.inr ⟨e, h2 h⟩

theorem Vs_inj {α : Type} {A A' E E' : Set α} (h : Vs A A' = Vs E E') : A = E ∧ A' = E' := by
  obtain ⟨a, b⟩ := Vs_sub.1 h.le
  obtain ⟨c, d⟩ := Vs_sub.1 h.ge
  exact ⟨Set.Subset.antisymm a c, Set.Subset.antisymm b d⟩

theorem pr_card {A0 A0' : Finset Vx} (h : FUSSFAN.Pr cs χ m vt A0 A0') : (FUSSFAN.cc A0 A0').card = 2 * Fintype.card B := by
  rw [FUSSFAN.cc_card, h.1.2, h.2.1.2, two_mul]

include hM hω hst hm in
/-- Proposition 11.22 -/
theorem walls {C D : Set (ℤ × B)} {A A' : Set Cl} (h : LkP χ ω st m C D A A') : (Vs A A').ncard = 2 * Fintype.card B ∧ ∀ a ∈ Vs A A',
    ∃ C₁ D₁ E E' e, LkP χ ω st m C₁ D₁ E E' ∧ e ∉ Vs A A' ∧ Vs E E' = insert e (Vs A A' \ {a}) ∧
      (∀ C₂ D₂ F F', LkP χ ω st m C₂ D₂ F F' → Vs A A' \ {a} ⊆ Vs F F' → (F = A ∧ F' = A') ∨ (F = E ∧ F' = E')) ∧
      ∃ ℓ : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ℝ, LinearMap.ker ℓ = Submodule.span ℝ (rv χ m '' (Vs A A' \ {a})) ∧ 0 < ℓ (rv χ m a) ∧ ℓ (rv χ m e) < 0 ∧
        (∀ z ∈ Cn χ m (Vs A A'), 0 ≤ ℓ z) ∧ ∀ z ∈ Cn χ m (Vs E E'), ℓ z ≤ 0 := by
  classical
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) (by omega)
  obtain ⟨A0, A0', hP, k1, k2⟩ := lkp_pr cs χ hM hω hst hm hV h
  have cw := k1.cw k2
  have hcard := (cw.card hM hω hst hV).trans (pr_card cs χ hP)
  refine ⟨hcard, fun a ha => ?_⟩
  have hw := cw.mem ha
  obtain ⟨⟨c', ⟨hf, hne, hsub⟩, huq⟩, hsep⟩ := FUSSFAN.wall cs χ hM hV hm hP hw
  obtain ⟨ℓ, l1, l2, l3⟩ := hsep c' hf hne hsub
  obtain ⟨E0, E0', hE, rfl⟩ := (FUSSFAN.fac_iff cs χ).1 hf
  obtain ⟨C₁, D₁, E, E', hL, j1, j2⟩ := pr_lkp cs χ hM hω hst hm hV hE
  have cw' := j1.cw j2
  have cwe := cw.er hM hω hst hV ha
  have hcard' := (cw'.card hM hω hst hV).trans (pr_card cs χ hE)
  have hs : Vs A A' \ {a} ⊆ Vs E E' := (cwe.sub hM hω hst hV cw').2 hsub
  have hSne : Vs E E' ≠ Vs A A' := fun e => hne ((cw'.eq hM hω hst hV cw).1 e)
  have hn : 0 < Fintype.card B := Fintype.card_pos_iff.2 hM.1
  have fS : (Vs A A').Finite := Set.finite_of_ncard_pos (by omega)
  have h1 : (Vs E E' \ (Vs A A' \ {a})).ncard = 1 := by
    rw [Set.ncard_diff hs (fS.subset Set.diff_subset), Set.ncard_diff_singleton_of_mem ha]; omega
  obtain ⟨e, he⟩ := Set.ncard_eq_one.1 h1
  have heE : e ∈ Vs E E' \ (Vs A A' \ {a}) := by rw [he]; rfl
  have hins : Vs E E' = insert e (Vs A A' \ {a}) := by rw [Set.insert_eq, ← he, Set.diff_union_of_subset hs]
  have heS : e ∉ Vs A A' := fun h2 => by
    have : e = a := by by_contra h3; exact heE.2 ⟨h2, h3⟩
    rw [this, Set.insert_diff_singleton, Set.insert_eq_of_mem ha] at hins
    exact hSne hins
  have r0 : ∀ b ∈ Vs A A' \ {a}, ℓ (rv χ m b) = 0 := fun b hb => by rw [cwe.ray hM hω hst hV hb]; exact l2 _ (cwe.mem hb)
  have ra : ℓ (rv χ m a) = 1 := by rw [cw.ray hM hω hst hV ha]; exact l1
  have re : ℓ (rv χ m e) < 0 := by
    rw [cw'.ray hM hω hst hV heE.1]
    exact l3 _ (cw'.mem heE.1) fun h2 => heS (cw.mem' hM hω hst hV cw' heE.1 h2)
  refine ⟨C₁, D₁, E, E', e, hL, heS, hins, fun C₂ D₂ F F' hF hFs => ?_, ℓ, ?_, by rw [ra]; norm_num, re, ?_, ?_⟩
  · obtain ⟨F0, F0', hP2, q1, q2⟩ := lkp_pr cs χ hM hω hst hm hV hF
    have cf := q1.cw q2
    by_cases h2 : Vs F F' = Vs A A'
    · exact Or.inl (Vs_inj h2)
    · refine Or.inr (Vs_inj ((cf.eq hM hω hst hV cw').2 (huq _ ⟨(FUSSFAN.fac_iff cs χ).2 ⟨_, _, hP2, rfl⟩, fun e => h2 ((cf.eq hM hω hst hV cw).2 e), (cwe.sub hM hω hst hV cf).1 hFs⟩)))
  · refine le_antisymm (fun z hz => ?_) ?_
    · have hi := FUSSFAN.ind' cs χ hM hV hm hP
      have hsp := hi.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe]; exact FUSSFAN.crd cs χ hM hV hm hP)
      have hz' : z ∈ Submodule.span ℝ (insert (rv χ m a) (rv χ m '' (Vs A A' \ {a}))) := by
        rw [← Set.image_insert_eq, Set.insert_diff_singleton, Set.insert_eq_of_mem ha, cw.im hM hω hst hV]
        have e1 : (fun a : CP => FUSSRAY.ray χ m a.cp a.vx) '' (↑(FUSSFAN.cc A0 A0') : Set CP) = Set.range fun a : FUSSFAN.cc A0 A0' => FUSSRAY.ray χ m (a : CP).cp (a : CP).vx := by
          ext y; constructor
          · rintro ⟨b, hb, rfl⟩; exact ⟨⟨b, hb⟩, rfl⟩
          · rintro ⟨b, rfl⟩; exact ⟨b, b.2, rfl⟩
        rw [e1, hsp]; exact Submodule.mem_top
      obtain ⟨r, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hz'
      have hy0 : ℓ y = 0 := by
        have : Submodule.span ℝ (rv χ m '' (Vs A A' \ {a})) ≤ LinearMap.ker ℓ := Submodule.span_le.2 (by rintro _ ⟨b, hb, rfl⟩; exact r0 b hb)
        exact this hy
      have h3 : ℓ (r • rv χ m a + y) = 0 := hz
      rw [map_add, map_smul, ra, hy0, smul_eq_mul, mul_one, add_zero] at h3
      rw [h3, zero_smul, zero_add]; exact hy
    · exact Submodule.span_le.2 (by rintro _ ⟨b, hb, rfl⟩; exact r0 b hb)
  · rintro z ⟨l, h2, h3, rfl⟩
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_nonneg fun b hb => ?_
    rw [map_smul, smul_eq_mul]
    refine mul_nonneg (h2 b) ?_
    by_cases h4 : b = a
    · rw [h4, ra]; norm_num
    · rw [r0 b ⟨h3 b hb, h4⟩]
  · rintro z ⟨l, h2, h3, rfl⟩
    unfold Finsupp.sum
    rw [map_sum]
    refine Finset.sum_nonpos fun b hb => ?_
    rw [map_smul, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (h2 b) ?_
    have h5 := h3 b hb
    rw [hins] at h5
    rcases h5 with rfl | h5
    · exact re.le
    · exact (r0 b h5).le

local notation "ww" => FUSSFAN.w0 cs χ

/-- the real vertices -/
noncomputable def rl (vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FUSS.FussVtx B) (m : ℕ) (i : B) : FUSSRED.Cop Bool (FUSS.FussVtx B) := ⟨FUSSFAN.ka cs χ m i, FUSSFAN.vv cs χ m vt i⟩

include hω in
theorem w0_om (i : B) : ww i = ρ c0 ((1 / 2 : ℝ) • ω i) := by
  have h1 : Pl χ (FUSSP1.t0 cs χ i, i) := FUSSP1.col_t0 cs χ i
  have h2 : ll χ ω (FUSSP1.t0 cs χ i, i) = (1 / 2 : ℝ) • ω i := by
    unfold FUSSP1.t0
    by_cases h : χ.colour i
    · rw [ite_eq_left h]
      have := Fw (ω := ω) cs χ hω (s := 0) (j := i) (by rw [h]; rfl)
      rw [Fs_zero, F16.Glue.geometricRepresentation_one_apply] at this
      exact this.symm
    · rw [ite_eq_right h]
      unfold ll; dsimp only
      rw [Fs_zero, F16.Glue.geometricRepresentation_one_apply]
  rw [← h2, ll_xv cs χ hω h1, c0c0]; rfl

include hM hV hm in
/-- a cone that contains a positive combination of the real vectors contains all real vectors -/
theorem real_in {A0 A0' : Finset Vx} (h : FUSSFAN.Pr cs χ m vt A0 A0') {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hz : ((∑ i, t i • ww i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ F75.coneOf RR (FUSSFAN.cc A0 A0')) : ∀ i, rl cs χ vt m i ∈ FUSSFAN.cc A0 A0' := by
  classical
  obtain ⟨hc⟩ := FUSSFAN.cert cs χ hM hV hm
  have hF := F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hc
  have hP0 := FUSSFAN.Pr0 cs χ hM hV hm
  set F0 : Finset CP := Finset.univ.image (rl cs χ vt m) with hF0
  have hinj : Function.Injective (rl cs χ vt m) := fun i j e => FUSSFAN.vv_inj cs χ hM hV hm (FUSSRED.Cop.mk.inj e).2
  have hsub : F0 ⊆ FUSSFAN.cc (FUSSFAN.A0 cs χ m vt) (FUSSFAN.A0 cs χ m vt) := by
    rw [Finset.subset_iff]
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    have h1 : FUSSFAN.vv cs χ m vt i ∈ FUSSFAN.A0 cs χ m vt := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [FUSSFAN.mem_cc]
    unfold rl
    cases FUSSFAN.ka cs χ m i
    · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr ⟨rfl, h1⟩
  have m1 : F0 ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, hP0, hsub⟩
  have m2 : FUSSFAN.cc A0 A0' ∈ FUSSFAN.Xi cs χ m vt := (FUSSFAN.mem_Xi cs χ).2 ⟨_, _, h, le_rfl⟩
  have hsum : ∀ t : B → ℝ, ((∑ i, t i • ww i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ i, t i • RR (rl cs χ vt m i) := fun t => by
    have e : ∀ i, RR (rl cs χ vt m i) = (ww i, 0) := fun i => FUSSFAN.ray_v cs χ hM hV hm i
    simp only [e]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; rfl
    · rw [Prod.snd_sum]; simp
  choose f hf using fun w : CP => (show ∃ i : B, w ∈ F0 → rl cs χ vt m i = w from by
    by_cases hw : w ∈ F0
    · obtain ⟨i, -, e⟩ := Finset.mem_image.1 hw; exact ⟨i, fun _ => e⟩
    · exact ⟨Classical.choice hM.1, fun h => absurd h hw⟩)
  have ff : ∀ i, f (rl cs χ vt m i) = i := fun i => hinj (hf _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hz0 : ((∑ i, t i • ww i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ w ∈ F0, t (f w) • RR w := by
    rw [hsum, hF0, Finset.sum_image fun i _ j _ e => hinj e]
    exact Finset.sum_congr rfl fun i _ => by rw [ff]
  have hz1 : ((∑ i, t i • ww i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ F75.coneOf RR F0 := ⟨fun w => t (f w), fun w _ => (ht _).le, hz0⟩
  have hz2 : ((∑ i, t i • ww i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ F75.coneOf RR (F0 ∩ FUSSFAN.cc A0 A0') := by
    exact (hF.2.2.2.1 _ m1 _ m2).subset ⟨hz1, hz⟩
  obtain ⟨l, -, hl⟩ := hz2
  intro i
  by_contra hn
  set c1 := FUSSFAN.cc (FUSSFAN.A0 cs χ m vt) (FUSSFAN.A0 cs χ m vt) with hc1
  have key : ∑ w ∈ c1, ((if w ∈ F0 then t (f w) else 0) - if w ∈ F0 ∩ FUSSFAN.cc A0 A0' then l w else 0) • FUSSRAY.ray χ m w.cp w.vx = 0 := by
    refine (sm1 RR (fun w => t (f w)) l hsub (Finset.inter_subset_left.trans hsub)).trans ?_
    exact sub_eq_zero.2 (hz0.symm.trans hl)
  have hi : rl cs χ vt m i ∈ F0 := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have := FUSSFAN.ind cs χ hM hV hm hP0 _ key _ (hsub hi)
  rw [ite_eq_left hi, ite_eq_right (fun e => hn (Finset.mem_inter.1 e).2), sub_zero, ff] at this
  exact (ht i).ne' this

include hM hV hm in
/-- the vectors of a cone with all real vectors -/
theorem signs {A0 A0' : Finset Vx} (h : FUSSFAN.Pr cs χ m vt A0 A0') (hr : ∀ i, rl cs χ vt m i ∈ FUSSFAN.cc A0 A0') :
    ∃ ε : B → Bool, RR '' (↑(FUSSFAN.cc A0 A0') : Set CP) = (Set.range fun i => ((ww i, 0) : (B →₀ ℝ) × (B →₀ ℝ))) ∪
      Set.range fun i => ROTCM.rotL B ((if ε i then 1 else -1) * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (ww i, 0) := by
  classical
  have er : ∀ i, RR (rl cs χ vt m i) = (ww i, 0) := fun i => FUSSFAN.ray_v cs χ hM hV hm i
  have hinj : Function.Injective (rl cs χ vt m) := fun i j e => FUSSFAN.vv_inj cs χ hM hV hm (FUSSRED.Cop.mk.inj e).2
  set c := FUSSFAN.cc A0 A0' with hc
  have ind := FUSSFAN.ind cs χ hM hV hm h
  have hp0 : ((∑ j, ww j, 0) : (B →₀ ℝ) × (B →₀ ℝ)) = ∑ w ∈ c, (if w ∈ Finset.univ.image (rl cs χ vt m) then (1 : ℝ) else 0) • FUSSRAY.ray χ m w.cp w.vx := by
    have hsub : Finset.univ.image (rl cs χ vt m) ⊆ c := by
      rw [Finset.subset_iff]; intro w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw; exact hr i
    refine Eq.trans ?_ (sm4 RR hsub).symm
    rw [Finset.sum_image fun i _ j _ e => hinj e]
    rw [Finset.sum_congr rfl fun i _ => er i]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
    · rw [Prod.snd_sum]; simp
  have hst := (FUSSFAN.star cs χ hM hV hm h _ (fun a _ => by split_ifs <;> norm_num) hp0.symm).2
  have rinj : ∀ a ∈ c, ∀ b ∈ c, RR a = RR b → a = b := fun a ha b hb e => by
    by_contra hne
    have := ind (fun w => (if w = a then 1 else 0) - if w = b then 1 else 0) (by
      exact (sm2 RR ha hb).trans (sub_eq_zero.2 e)) a ha
    simp [hne] at this
  set F0 : Finset CP := Finset.univ.image (rl cs χ vt m) with hF0
  have hsub : F0 ⊆ c := by
    rw [Finset.subset_iff]; intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw; exact hr i
  set U := c \ F0 with hU
  have hUc : U.card = Fintype.card B := by
    rw [hU, Finset.card_sdiff_of_subset hsub, hc, pr_card cs χ h, hF0, Finset.card_image_of_injective _ hinj, Finset.card_univ]; omega
  have hNR : ∀ a, ∃ (i : B) (τ : Bool), a ∈ U → RR a = ROTCM.rotL B ((if τ then 1 else -1) * (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (ww i, 0) := fun a => by
    by_cases ha : a ∈ U
    · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      rcases hst a h1 with ⟨i, hi⟩ | ⟨i, τ, hi⟩
      · refine absurd ?_ h2
        rw [rinj a h1 _ (hr i) (hi.trans (er i).symm)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact ⟨i, τ, fun _ => hi⟩
    · exact ⟨Classical.choice hM.1, true, fun h => absurd h ha⟩
  choose f τ hf using hNR
  have finj : ∀ a ∈ U, ∀ b ∈ U, f a = f b → a = b := fun a ha b hb e => by
    by_contra hne
    obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 ha
    obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb
    have h1 := hf a ha
    have h2 := hf b hb
    rw [← e] at h2
    by_cases hτ : τ a = τ b
    · rw [← hτ] at h2; exact hne (rinj a a1 b b1 (h1.trans h2.symm))
    · have r1 := hr (f a)
      have na : rl cs χ vt m (f a) ≠ a := fun e => a2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have nb : rl cs χ vt m (f a) ≠ b := fun e => b2 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      set θ := Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) with hθ
      have h3 : RR a + RR b = (2 * Real.cos θ) • RR (rl cs χ vt m (f a)) := by
        rw [er, h1, h2]
        have : (τ a = true ∧ τ b = false) ∨ (τ a = false ∧ τ b = true) := by revert hτ; cases τ a <;> cases τ b <;> simp
        rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> simp only [ROTCM.rotL_apply, ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul, Real.cos_neg, Real.sin_neg, smul_zero, sub_zero, add_zero] <;>
          refine Prod.ext ?_ ?_ <;> simp [two_mul, add_smul]
      have := ind (fun w => ((if w = a then 1 else 0) + if w = b then 1 else 0) - if w = rl cs χ vt m (f a) then 2 * Real.cos θ else 0) (by
        exact (sm3 RR a1 b1 r1 _).trans (sub_eq_zero.2 h3)) a a1
      simp [hne, na.symm] at this
  have fsur : ∀ i : B, ∃ a ∈ U, f a = i := fun i => by
    have h1 : U.image f = Finset.univ := Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn fun a ha b hb e => finj a ha b hb e, hUc])
    have := Finset.mem_univ i
    rw [← h1] at this
    exact Finset.mem_image.1 this
  choose g hg hgf using fsur
  have gf : ∀ a ∈ U, g (f a) = a := fun a ha => finj _ (hg _) a ha (hgf _)
  refine ⟨fun i => τ (g i), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    by_cases h1 : a ∈ F0
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      exact Or.inl ⟨i, (er i).symm⟩
    · have h2 : a ∈ U := Finset.mem_sdiff.2 ⟨ha, h1⟩
      refine Or.inr ⟨f a, ?_⟩
      simp only [gf a h2]
      exact (hf a h2).symm
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, hr i, er i⟩
    · refine ⟨g i, (Finset.mem_sdiff.1 (hg i)).1, ?_⟩
      have := hf (g i) (hg i)
      rw [hgf] at this
      exact this

include hV hM hω in
/-- the vector of a vertex moved by `c_0` -/
theorem ray_c0 {v : Vx} (hv : v ∈ F16.verts (P1OF.cpfL cs χ m)) (b : Bool) : FUSSRAY.ray χ m b (R3EVEN.fuAct cs c0 v) = FUSSRAY.wL cs c0 (FUSSRAY.ray χ m b v) := by
  obtain ⟨x, g, hx, rfl⟩ := (hV.vert v).1 hv
  rw [hV.act x hx.1, hV.ray x hx.1, hV.ray x hx.1]
  unfold FUSSRAY.wL
  simp only [ROTCM.rotL_apply, LinearMap.prodMap_apply, map_smul, map_zero, map_sub, map_add, ← mulA]

include hM hω hst hm in
/-- Lemma 11.25, the vectors -/
theorem star_ex {C D : Set (ℤ × B)} {A A' : Set Cl} (h : LkP χ ω st m C D A A') {t : B → ℝ} (ht : ∀ i, 0 < t i)
    (hz : ((∑ i, t i • (1 / 2 : ℝ) • ω i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ Cn χ m (Vs A A')) : ∃ ε, Sgn χ m ω A A' ε := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨A0, A0', hP, k1, k2⟩ := lkp_pr cs χ hM hω hst hm hV h
  have cw := k1.cw k2
  have hP1 := FUSSFAN.Pr_W cs χ hV hm1 hP c0
  have fv : ∀ w ∈ FUSSFAN.cc A0 A0', w.vx ∈ F16.verts (P1OF.cpfL cs χ m) := fun w hw => by
    rcases FUSSFAN.mem_cc.1 hw with ⟨-, h⟩ | ⟨-, h⟩
    · exact FUSSFAN.fa_vert cs χ hM hV hm1 hP.1.1 h
    · exact FUSSFAN.fa_vert cs χ hM hV hm1 hP.2.1.1 h
  set T : CP → CP := FUSSRED.lft fun _ => R3EVEN.fuAct cs c0 with hT
  have hTc : (FUSSFAN.cc A0 A0').image T = FUSSFAN.cc (A0.image (R3EVEN.fuAct cs c0)) (A0'.image (R3EVEN.fuAct cs c0)) := FUSSFAN.im_lft _ _ _
  have hTr : ∀ w ∈ FUSSFAN.cc A0 A0', RR (T w) = FUSSRAY.wL cs c0 (RR w) := fun w hw => ray_c0 cs χ hM hω hV (fv w hw) w.cp
  have wl : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), FUSSRAY.wL cs c0 (FUSSRAY.wL cs c0 z) = z := fun z => Prod.ext (c0c0 cs χ z.1) (c0c0 cs χ z.2)
  have hinjT : Set.InjOn T (↑(FUSSFAN.cc A0 A0') : Set CP) := by
    refine Finset.card_image_iff.1 ?_
    rw [hTc, pr_card cs χ hP1, pr_card cs χ hP]
  have hz1 : ((∑ i, t i • FUSSFAN.w0 cs χ i, 0) : (B →₀ ℝ) × (B →₀ ℝ)) ∈ F75.coneOf RR (FUSSFAN.cc (A0.image (R3EVEN.fuAct cs c0)) (A0'.image (R3EVEN.fuAct cs c0))) := by
    obtain ⟨l, l1, l2⟩ := cw.cone hM hω hst hV hz
    have hinv : ∀ w ∈ FUSSFAN.cc A0 A0', ∃ w' ∈ FUSSFAN.cc A0 A0', T w' = T w := fun w hw => ⟨w, hw, rfl⟩
    refine ⟨fun w => ∑ u ∈ (FUSSFAN.cc A0 A0').filter (fun u => T u = w), l u, fun w _ => Finset.sum_nonneg fun u hu => l1 u (Finset.mem_filter.1 hu).1, ?_⟩
    have e1 := congrArg (FUSSRAY.wL cs c0) l2
    have e2 : FUSSRAY.wL cs c0 (∑ i, t i • (1 / 2 : ℝ) • ω i, 0) = (∑ i, t i • FUSSFAN.w0 cs χ i, 0) := by
      refine Prod.ext ?_ (map_zero (ρ c0))
      change ρ c0 (∑ i, t i • (1 / 2 : ℝ) • ω i) = ∑ i, t i • FUSSFAN.w0 cs χ i
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, w0_om cs χ hω]
    rw [e2, map_sum] at e1
    rw [e1, ← hTc, Finset.sum_image hinjT]
    refine Finset.sum_congr rfl fun w hw => ?_
    have e3 : (FUSSFAN.cc A0 A0').filter (fun u => T u = T w) = {w} := by
      ext u; rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hinjT h.1 hw h.2, fun h => by rw [h]; exact ⟨hw, rfl⟩⟩
    dsimp only
    rw [e3, Finset.sum_singleton, map_smul]
    exact congrArg (l w • ·) (hTr w hw).symm
  obtain ⟨ε, hε⟩ := signs cs χ hM hm hV hP1 (real_in cs χ hM hm hV hP1 ht hz1)
  have e0 : ∀ i, FUSSRAY.wL cs c0 (FUSSFAN.w0 cs χ i, 0) = ((1 / 2 : ℝ) • ω i, 0) := fun i => by
    refine Prod.ext ?_ (map_zero (ρ c0))
    change ρ c0 (FUSSFAN.w0 cs χ i) = _
    rw [w0_om cs χ hω, c0c0]
  have hro : ∀ (θ : ℝ) z, FUSSRAY.wL cs c0 (ROTCM.rotL B θ z) = ROTCM.rotL B θ (FUSSRAY.wL cs c0 z) := fun θ z => by
    unfold FUSSRAY.wL
    simp only [ROTCM.rotL_apply, LinearMap.prodMap_apply, map_smul, map_sub, map_add]
  refine ⟨ε, (cw.card hM hω hst hV).trans (pr_card cs χ hP), fun a ha b hb e => ?_, ?_⟩
  · rw [cw.ray hM hω hst hV ha, cw.ray hM hω hst hV hb] at e
    have := (FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).2.1 _ (fv _ (cw.mem ha)) (Th cs χ vt a).cp
    obtain ⟨e1, e2⟩ := this.2 _ (fv _ (cw.mem hb)) (Th cs χ vt b).cp 1 one_pos (by rw [one_smul]; exact e)
    refine cw.inj hM hω hst hV cw ha hb ?_
    unfold Th at e1 e2 ⊢; dsimp only at e1 e2; rw [e1, e2]
  · rw [cw.im hM hω hst hV]
    have h1 : RR '' (↑(FUSSFAN.cc A0 A0') : Set CP) = FUSSRAY.wL cs c0 '' (RR '' (↑(FUSSFAN.cc (A0.image (R3EVEN.fuAct cs c0)) (A0'.image (R3EVEN.fuAct cs c0))) : Set CP)) := by
      rw [← hTc]
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨T w, Finset.mem_coe.2 (Finset.mem_image_of_mem T hw), rfl⟩, by rw [hTr w hw, wl]⟩
      · rintro ⟨_, ⟨w', hw', rfl⟩, rfl⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw')
        exact ⟨w, hw, by rw [hTr w hw, wl]⟩
    rw [h1, hε, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    congr 1
    · exact congrArg Set.range (funext fun i => e0 i)
    · refine congrArg Set.range (funext fun i => ?_)
      rw [Function.comp_apply, hro, e0]; rfl

include hM hω hst hm in
/-- the pair is determined by its vectors -/
theorem star_uq {C D C' D' : Set (ℤ × B)} {A A' E E' : Set Cl} (h : LkP χ ω st m C D A A') (h' : LkP χ ω st m C' D' E E')
    (e : rv χ m '' Vs A A' = rv χ m '' Vs E E') : A = E ∧ A' = E' := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm1
  obtain ⟨A0, A0', hP, k1, k2⟩ := lkp_pr cs χ hM hω hst hm hV h
  obtain ⟨E0, E0', hQ, j1, j2⟩ := lkp_pr cs χ hM hω hst hm hV h'
  have cw := k1.cw k2
  have cw' := j1.cw j2
  have fv : ∀ {A0 A0' : Finset Vx}, FUSSFAN.Pr cs χ m vt A0 A0' → ∀ w ∈ FUSSFAN.cc A0 A0', w.vx ∈ F16.verts (P1OF.cpfL cs χ m) := fun hP w hw => by
    rcases FUSSFAN.mem_cc.1 hw with ⟨-, h⟩ | ⟨-, h⟩
    · exact FUSSFAN.fa_vert cs χ hM hV hm1 hP.1.1 h
    · exact FUSSFAN.fa_vert cs χ hM hV hm1 hP.2.1.1 h
  rw [cw.im hM hω hst hV, cw'.im hM hω hst hV] at e
  have key : ∀ {c c' : Finset CP}, (∀ w ∈ c, w.vx ∈ F16.verts (P1OF.cpfL cs χ m)) → (∀ w ∈ c', w.vx ∈ F16.verts (P1OF.cpfL cs χ m)) →
      RR '' (c : Set CP) = RR '' (c' : Set CP) → ∀ w ∈ c, w ∈ c' := fun {c c'} h1 h2 e w hw => by
    have : RR w ∈ RR '' (c' : Set CP) := by rw [← e]; exact ⟨w, hw, rfl⟩
    obtain ⟨u, hu, hr⟩ := this
    obtain ⟨e1, e2⟩ := ((FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).2.1 _ (h1 w hw) w.cp).2 _ (h2 u hu) u.cp 1 one_pos (by rw [one_smul]; exact hr.symm)
    obtain ⟨b, v⟩ := w
    obtain ⟨b', v'⟩ := u
    dsimp only at e1 e2
    rw [e1, e2]; exact hu
  refine Vs_inj ((cw.eq hM hω hst hV cw').2 (Finset.Subset.antisymm ?_ ?_))
  · rw [Finset.subset_iff]; exact fun w hw => key (fv hP) (fv hQ) e w hw
  · rw [Finset.subset_iff]; exact fun w hw => key (fv hQ) (fv hP) e.symm w hw

end VIII11C

namespace VIII11C

open F1 F16 F74 FANPLACE FANWEIGHT FANCONE

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
  (hM : IsIrreducible M) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {st : B → B}
  (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i)) {m : ℕ} (hm : 2 ≤ m)

variable {C D : Set (ℤ × B)}

include hM hω hst in
theorem c_pieces : PIECES χ ω := fun s ι J c x Z e y hc hx hZ hy => pieces cs χ hM hω hst hc (fun j hj => (mem_Win cs χ).2 (hx j hj)) rfl hZ hy

include hM hω hst hm in
theorem c_cuts (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : CUTS χ ω m C D := by
  obtain ⟨θ, κ, H⟩ := lk_ex cs χ hM hω hst hm hC hD hl
  have ho := h2 cs χ hM
  have hL := per_ge cs χ hM hm
  refine ⟨fun b _ => ⟨_, H.t1 b, fun w hw => tl_uniq cs χ hM hω hC.1 hw (H.t1 b)⟩, fun s => ⟨fun w hw w' hw' e => ?_, fun w hw => ?_⟩⟩
  · have a1 := ((H.cut cs χ hM hω hm).1 hw).1
    have a2 := ((H.cut cs χ hM hω hm).1 hw').1
    exact win_inj cs χ hM hω hC.1 (t := s - χ.order) (As_mono (fun t h => ⟨by omega, by omega⟩) a1) (As_mono (fun t h => ⟨by omega, by omega⟩) a2) e
  · obtain ⟨⟨u, u1, u2⟩, w', w1, w2⟩ := ops cs χ hM hω hst hm H hw
    exact ⟨⟨u, u1, fun v hv => prj_uniq cs χ hM hω hm H hv u1⟩, fun v hv => by rw [prj_uniq cs χ hM hω hm H hv u1, u2],
      ⟨w', w1, fun v hv => prj_uniq cs χ hM hω hm H hv w1⟩, fun v hv => by rw [prj_uniq cs χ hM hω hm H hv w1, w2]⟩

include hM hω hst hm in
theorem c_mx (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : MX χ ω st m C D := fun s x hx => by
  obtain ⟨θ, κ, H⟩ := lk_ex cs χ hM hω hst hm hC hD hl
  exact ⟨X1 cs χ hM hω hst hm hC.1 hD.1 hx, X2 cs χ hM hω hst hm H hx, X3 cs χ hM hω hst hm hC hD hx⟩

include hM hω hst hm in
theorem c_mcones (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : MCONES χ ω st m C D := by
  classical
  refine ⟨fun s v => canon_ex cs χ hM hω s v, fun s x hx => ⟨fun h => ?_, fun h => ?_⟩, fun s v hv => K_all cs χ hM hω hst hm hC hD hl hv⟩
  · obtain ⟨h1, -, h2⟩ := up_x cs χ hM hω hst hm hC hD hl hx h
    refine ⟨⟨fun j => if (s, j) ∈ D then ip M (dd χ x) (ll χ ω (s + 2, j)) else 0, fun j => by dsimp only; split_ifs with h3; exacts [h1 j h3, le_rfl], ?_⟩, fun Z e hZ => (h2 Z e hZ).2⟩
    unfold upm
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h3 : (s, j) ∈ D
    · rw [ite_eq_left h3, ite_eq_left h3]; dsimp only; rw [ite_eq_left h3]
    · rw [ite_eq_right h3, ite_eq_right h3]
  · obtain ⟨h1, -, h2⟩ := dn_x cs χ hM hω hst hm hC hD hl hx h
    refine ⟨⟨fun j => if (s - 1, j) ∈ C then ip M (dd χ x) (ll χ ω (s - 1, j)) else 0, fun j => by dsimp only; split_ifs with h3; exacts [h1 j h3, le_rfl], ?_⟩, h2⟩
    unfold dnm
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h3 : (s - 1, j) ∈ C
    · rw [ite_eq_left h3, ite_eq_left h3]; dsimp only; rw [ite_eq_left h3, hk_one, dd_h cs χ hM hst (s - 1, j), smul_neg]
    · rw [ite_eq_right h3, ite_eq_right h3, neg_zero]

include hM hω hst hm in
theorem c_mspan (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : MSPAN χ ω m C D := fun s => by
  obtain ⟨θ, κ, H⟩ := lk_ex cs χ hM hω hst hm hC hD hl
  rw [← span_x cs χ hM hω hst hm H s]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro v ⟨c, h1, h2, rfl⟩
    unfold Rh; rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, h2 x hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩; exact Km_root cs χ hx

include hM hω in
theorem c_weights : WEIGHTS χ ω := by
  have h2 := SGINST.two_le_order cs χ hM
  refine ⟨?_, fun q hq => eta_ex h2 hq, fun p q η hp hη φ hφ => ?_⟩
  · obtain ⟨st, -, -, ⟨p, h1, h2⟩, -⟩ := FANPERRON.unitProof_FANPERRON B W M cs hM χ
    exact ⟨p, h1, h2⟩
  · have hpos : ∀ u : ℝ, 1 ≤ u → u ≤ χ.order → 0 < φ u := by
      rcases hφ with rfl | rfl
      · exact hη.pos1 h2
      · exact hη.pos2 h2
    exact ⟨hpos, fun s => wminimum cs χ hM hω hp.1 hpos s⟩

include hM hω in
theorem c_mmono : MMONO χ ω := fun p q η hp hη s v v' hb => ⟨mm1 cs χ hM hω hp.1 hp.2 hη hb, mm2 cs χ hM hω hp.1 hp.2 hη hb⟩

include hM hω hst hm in
theorem c_mcontract (hC : MCl χ ω st m C) (hD : MCl χ ω st m D) (hl : ML χ ω m C D) : MCONTRACT χ ω m C D :=
  fun p q η hp hη s v hv => contr cs χ hM hω hst hm hp.1 hp.2 hη hC hD hl hv

include hM hω hst hm in
theorem c_mnext : MNEXT χ ω st m := fun N hN hn => by
  obtain ⟨f, h1, h3⟩ := next_x cs χ hM hω hst hm hN hn
  refine ⟨f, fun b hb => ?_, h3⟩
  obtain ⟨a1, a2, a3, ⟨c, g, g1, g2, g3, g4⟩, -⟩ := h1 b hb
  refine ⟨a1, a2, a3, c, g, g1, g2, ?_, g4⟩
  rw [g3]; unfold Rh; rw [Finsupp.linearCombination_apply]

include hM hω hst in
theorem c_morth : MORTH χ ω st := fun x t hx => by
  have key : ∀ {a b : ℤ}, (∃ k : ℤ, a = b + k * χ.order) → a ≡ b [ZMOD χ.order] := fun ⟨k, h⟩ => by
    rw [h]; exact Int.modEq_iff_dvd.2 ⟨-k, by ring⟩
  obtain ⟨a, b⟩ := orth cs χ hM hω hst hx t
  exact ⟨fun h => key (a h).1, fun h => key (b h), fun h => ((orth cs χ hM hω hst hx 0).1 h).2 rfl⟩

end VIII11C

namespace VIII11C

theorem unitProof_VIII11C : UNIT_VIII11C := by
  intro B W _ _ M _ _ cs hM χ ω hω st hst m hm
  refine ⟨c_pieces cs χ hM hω hst, fun C D A A' h => ?_, c_weights cs χ hM hω, c_mmono cs χ hM hω, c_mnext cs χ hM hω hst hm, fun x g b hx => rv_cls cs χ hM hω hst hx g b,
    fun C D A A' h => walls cs χ hM hω hst hm h, c_morth cs χ hM hω hst, fun C D A A' h c hc hz => star_ex cs χ hM hω hst hm h hc hz,
    fun C D A A' C' D' E E' ε h h' s s' => star_uq cs χ hM hω hst hm h h' (s.2.2.trans s'.2.2.symm)⟩
  have hl : ML χ ω m C D := lkp_ml cs χ hM hω hst h
  exact ⟨c_cuts cs χ hM hω hst hm h.1 h.2.1 hl, c_mx cs χ hM hω hst hm h.1 h.2.1 hl, c_mcones cs χ hM hω hst hm h.1 h.2.1 hl, c_mspan cs χ hM hω hst hm h.1 h.2.1 hl,
    c_mcontract cs χ hM hω hst hm h.1 h.2.1 hl⟩

end VIII11C
