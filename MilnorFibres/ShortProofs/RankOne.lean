/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
set_option autoImplicit false
set_option linter.all false

noncomputable section
open MvPolynomial (eval pderiv)
namespace MilnorFibres.RankOne

/-!
# Example 2.3: the complex and the Milnor fibre in rank one

From the paper on parking complexes and Milnor fibres of reflection groups. Let `n = 1`. The claims, in the order of the text:

(a) `h = 2`, `D = 2m + 2`, there are `D` vertices, and the facets are the single vertices.
(b) The vectors `ρ₁(v)` are the `ζ^(m t₀ + 2j) ω₁`, `0 ≤ j < D`, `ζ = e^(πi/D)`, where `1 ∈ I_(t₀)`; different vertices have different vectors.
(c) The good forms are the `c x^D` with `c ≠ 0`, and `{c x^D = 1}` is one orbit of `μ_D`.
(d) The element `-1 ∈ W` and the element `e^(πi) ∈ μ_D` act in the same way on the vertices, and also on `ℂ`.
(e) So the vertices and the points of `{c x^D = 1}` are isomorphic `W × μ_D`-sets, where `e^(2πi/D)` acts on the vertices as `R` or as `R⁻¹`.

HAND PROOF. The places are the integers `t` with `t ≡ t₀` modulo 2, and `R` moves a place by `-2` and changes the sign of the vector; a label is a place modulo `D = 2m + 2`, so there are `m + 1` labels, and a vertex is a label with one of the two vectors `±ω₁`.
(a) Two different labels are compatible only if `⟨d_y, l_x⟩ = 0` for places `x, y` in one window. In rank one `⟨d_y, l_x⟩ = ±1`. So the clusters are the single labels. A label has one place in each window of length `D`, so the facet of a cluster and an element of `W` is one vertex, and each vertex occurs. There are
`2(m + 1) = D` vertices.
(b) A place `t = t₀ + 2k` with the vector `±ω₁` has `ρ₁ = ζ^(mt) (±ω₁)`, and `-1 = ζ^D`. As `mk · 2 = D k - 2k`, the values are `ζ^(m t₀ + 2j) ω₁` for all `j` modulo `D`. There are `D` values and `D` vertices, so `ρ₁` is injective.
(c) A form of degree `D` in one variable is `c x^D`; its derivative `cD x^(D-1)` has only the zero `0` if and only if `c ≠ 0`. If `c x₀^D = 1`, then `c x^D = 1` if and only if `(x/x₀)^D = 1`.
(d) `ζ^(2(m+1)) = ζ^D = -1`. By (b) it is sufficient to compare the vectors: `R` multiplies `ρ₁` by `ζ²`, and `-1 ∈ W` multiplies it by `-1`.
(e) Put `b = ζ^(m t₀) ω₁`. Then `v ↦ ρ₁(v)/b` is a bijection from the vertices to `μ_D`; it carries `R` to the multiplication by `ζ²` and `-1` to the multiplication by `-1`. The composition with `z ↦ z x₀` is the isomorphism of (e) for `R`. The composition with `z ↦ z⁻¹ x₀` is the one for `R⁻¹`, as `(-1)⁻¹ = -1`.

FIDELITY. The file has the definition of the complex by places from Section 2.2 of the paper for `n = 1`, and nothing else: `W = {1, -1}` (`ℤˣ`), the simple root `α = √2`, the fundamental weight `ω₁ = 1/√2`, the Coxeter word `c` of the two-colouring with `1 ∈ I_(t₀)`, `t₀ ∈ {0, 1}`, the elements `F_t`, the places
`Place`, the coroots `d` and the weights `l`, the shift `[k]`, the labels, the compatibility `Compat` of two labels, the clusters as the maximal sets of pairwise compatible labels, the vertices as the classes of the pairs of a place and a vector of the orbit, and the facets as the lifts of a cluster to a window
`[s, s + D)` with an element of `W`. (a) holds for each window. The points of the geometric realization are the vertices, as all facets are single vertices; so an isomorphism of the sets of vertices is an isomorphism of the `G`-spaces. `R` is a permutation of finite order, and in (e) the two maps `e` are given on the elements
`(u, e^(2πik/D))` of `W × μ_D` with `k ≥ 0`: `e(R^k u v) = e^(±2πik/D) u e(v)`. The level is each `m ≥ 0`. No other difference from the paper.

READER VERDICTS

* `rank_one`: SAME as the printed statement 2.3: D vertices, single-vertex facets, the vectors rho_1, the good forms cx^D, one orbit, the element -1, and the isomorphisms of G-sets for R and for R^-1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

/-- the degree `D = mh + 2`, with `h = 2` -/
def D (m : ℕ) : ℕ := m * 2 + 2
/-- `ζ = exp(πi/D)` -/
def ze (m : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / (D m : ℂ))
/-- the action of `W = {1, -1}` on `V = ℝ`: the number `±1` -/
def sg (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)
/-- the simple root, `⟨α, α⟩ = 2` -/
def al : ℝ := √2
/-- the dual vector `ω₁`, `⟨ω₁, α⟩ = 1` -/
def om : ℝ := (√2)⁻¹

variable (m : ℕ) (t₀ : Fin 2)

/-- `c_t` is the simple reflection for `t ≡ t₀` modulo 2, and `1` for the other colour -/
def c (t : ℤ) : ℤˣ := if (t - (t₀ : ℕ)) % 2 = 0 then -1 else 1
/-- `F_t`, given by `F_0 = 1` and `F_{t+1} = F_t c_t` (`F_zero`, `F_succ`) -/
def F (t : ℤ) : ℤˣ := (-1) ^ ((t + 1 - (t₀ : ℕ)) / 2)
/-- a place: a pair `(t, 1)` with `1 ∈ I_t` -/
abbrev Place : Type := {t : ℤ // (t - (t₀ : ℕ)) % 2 = 0}
variable {t₀}
/-- `d_x = F_t α` -/
def d (x : Place t₀) : ℝ := sg (F t₀ x.1) * al
/-- `l_x = F_t ω₁` -/
def l (x : Place t₀) : ℝ := sg (F t₀ x.1) * om
/-- `x[r] = (t + rh, 1)` -/
def br (r : ℤ) (x : Place t₀) : Place t₀ := ⟨x.1 + r * 2, by have := x.2; omega⟩
/-- the `k`-th power of the shift, `t ↦ t + kD` -/
def shk (k : ℤ) (x : Place t₀) : Place t₀ := ⟨x.1 + k * (D m : ℤ), by
  have h := x.2
  have e : x.1 + k * (D m : ℤ) - (t₀ : ℕ) = (x.1 - (t₀ : ℕ)) + 2 * (k * (m + 1)) := by unfold D; push_cast; ring
  rw [e, Int.add_mul_emod_self_left]; exact h⟩
variable (t₀)

/-- `m`-labels: the orbits of the shift -/
def labS : Setoid (Place t₀) where
  r x x' := ∃ k : ℤ, x' = shk m k x
  iseqv := ⟨fun x => ⟨0, Subtype.ext (by simp [shk])⟩, fun {x x'} ⟨k, h⟩ => ⟨-k, Subtype.ext (by rw [h]; simp [shk])⟩,
    fun {x x' x''} ⟨k, h⟩ ⟨k', h'⟩ => ⟨k + k', Subtype.ext (by rw [h', h]; simp only [shk]; ring)⟩⟩
def Label : Type := Quotient (labS m t₀)
variable {t₀}
def lab (x : Place t₀) : Label m t₀ := Quotient.mk (labS m t₀) x
variable {m}
/-- two different labels are compatible if `⟨d_y, l_x⟩ = 0` for lifts `x`, `y` with `0 ≤ t_x - t_y ≤ D - 1` -/
def Compat (L L' : Label m t₀) : Prop := L ≠ L' ∧ ∃ x y : Place t₀, lab m x = L ∧ lab m y = L' ∧ 0 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ D m - 1 ∧ d y * l x = 0
/-- an `m`-cluster: a maximal set of pairwise compatible labels -/
def IsCluster (C : Set (Label m t₀)) : Prop := C.Pairwise Compat ∧ ∀ C' : Set (Label m t₀), C'.Pairwise Compat → C ⊆ C' → C' = C
variable (m t₀)

/-- the pairs of a place `x` and a vector `y ∈ W l_x` -/
abbrev Pair : Type := {p : Place t₀ × ℝ // ∃ u : ℤˣ, p.2 = sg u * l p.1}
variable {t₀}

theorem sg_mul (u v : ℤˣ) : sg (u * v) = sg u * sg v := by simp [sg]
theorem sg_one : sg 1 = 1 := by simp [sg]
theorem sg_neg (u : ℤˣ) : sg (-u) = -sg u := by simp [sg]
theorem sg_cases (u : ℤˣ) : sg u = 1 ∨ sg u = -1 := by rcases Int.units_eq_one_or u with h | h <;> simp [h, sg]
theorem sg_sq (u : ℤˣ) : sg u * sg u = 1 := by rcases sg_cases u with h | h <;> rw [h] <;> norm_num
theorem sg_ne (u : ℤˣ) : sg u ≠ 0 := fun h => by have := sg_sq u; rw [h] at this; norm_num at this
theorem om_ne : om ≠ 0 := inv_ne_zero (by positivity)
theorem al_ne : al ≠ 0 := by unfold al; positivity
theorem al_sq : al * al = 2 := Real.mul_self_sqrt (by norm_num)
theorem om_al : om * al = 1 := inv_mul_cancel₀ al_ne

theorem F_zero : F t₀ 0 = 1 := by
  have h : ((0 : ℤ) + 1 - (t₀ : ℕ)) / 2 = 0 := by have := t₀.2; omega
  unfold F; rw [h, zpow_zero]
theorem F_succ (t : ℤ) : F t₀ (t + 1) = F t₀ t * c t₀ t := by
  unfold F c
  split_ifs with h
  · rw [show (t + 1 + 1 - (t₀ : ℕ)) / 2 = (t + 1 - (t₀ : ℕ)) / 2 + 1 by omega, zpow_add_one]
  · rw [show (t + 1 + 1 - (t₀ : ℕ)) / 2 = (t + 1 - (t₀ : ℕ)) / 2 by omega, mul_one]
theorem F_two (t k : ℤ) : F t₀ (t + k * 2) = (-1) ^ k * F t₀ t := by
  unfold F
  rw [show (t + k * 2 + 1 - (t₀ : ℕ)) / 2 = k + (t + 1 - (t₀ : ℕ)) / 2 by omega, zpow_add]
/-- `d_{x[r]} = (-1)^r d_x`, `l_{x[r]} = (-1)^r l_x` -/
theorem br_vec (r : ℤ) (x : Place t₀) : d (br r x) = sg ((-1) ^ r) * d x ∧ l (br r x) = sg ((-1) ^ r) * l x := by
  unfold d l br
  simp only [F_two, sg_mul, mul_assoc, and_self]
/-- the shift is the place two times after `x[m]` -/
theorem sh_eq (x : Place t₀) : (shk m 1 x).1 = (br m x).1 + 2 := by simp only [shk, br, D]; push_cast; ring

variable (t₀)
/-- the relation given by `[sh x; (-1)^m y] = [x; y]` -/
def verS : Setoid (Pair t₀) where
  r p q := ∃ k : ℤ, q.1.1 = shk m k p.1.1 ∧ q.1.2 = sg ((-1) ^ ((m : ℤ) * k)) * p.1.2
  iseqv := ⟨fun p => ⟨0, Subtype.ext (by simp [shk]), by simp [sg_one]⟩,
    fun {p q} ⟨k, h, h'⟩ => ⟨-k, Subtype.ext (by rw [h]; simp [shk]), by
      rw [h', ← mul_assoc, ← sg_mul, ← zpow_add]; simp [sg_one]⟩,
    fun {p q r} ⟨k, h, h'⟩ ⟨k', g, g'⟩ => ⟨k + k', Subtype.ext (by rw [g, h]; simp only [shk]; ring), by
      rw [g', h', ← mul_assoc, ← sg_mul, ← zpow_add, mul_add, add_comm]⟩⟩
/-- the vertices of `CPF^(m)(W)`: the classes `[x; y]` -/
def Vertex : Type := Quotient (verS m t₀)
variable {t₀}
def mk (p : Pair t₀) : Vertex m t₀ := Quotient.mk (verS m t₀) p

/-- the action of `W`: `u [x; y] = [x; u y]` -/
def wP (u : ℤˣ) (p : Pair t₀) : Pair t₀ := ⟨(p.1.1, sg u * p.1.2), by obtain ⟨v, h⟩ := p.2; exact ⟨u * v, by change sg u * p.1.2 = _; rw [h, sg_mul, mul_assoc]⟩⟩
def wV (u : ℤˣ) : Vertex m t₀ → Vertex m t₀ := Quotient.map (sa := verS m t₀) (sb := verS m t₀) (wP u) fun p q ⟨k, h, h'⟩ => ⟨k, h, by
  change sg u * q.1.2 = _ * (sg u * p.1.2); rw [h']; ring⟩
/-- the rotation: `R [x; y] = [x[-1]; -y]` -/
def RP (p : Pair t₀) : Pair t₀ := ⟨(br (-1) p.1.1, -p.1.2), by
  obtain ⟨v, h⟩ := p.2
  refine ⟨v, ?_⟩
  change -p.1.2 = sg v * l (br (-1) p.1.1)
  rw [h, (br_vec _ _).2]
  have : sg ((-1) ^ (-1 : ℤ)) = -1 := by simp [sg]
  rw [this]; ring⟩
def RV : Vertex m t₀ → Vertex m t₀ := Quotient.map (sa := verS m t₀) (sb := verS m t₀) RP fun p q ⟨k, h, h'⟩ => ⟨k, by
  change br (-1) q.1.1 = shk m k (br (-1) p.1.1); rw [h]; exact Subtype.ext (by simp only [br, shk]; ring), by
  change -q.1.2 = _ * (-p.1.2); rw [h']; ring⟩

theorem ze_ne : ze m ≠ 0 := Complex.exp_ne_zero _
theorem ze_D : ze m ^ (D m : ℤ) = -1 := by
  have h : (D m : ℂ) ≠ 0 := by unfold D; exact_mod_cast (by omega : m * 2 + 2 ≠ 0)
  unfold ze
  rw [zpow_natCast, ← Complex.exp_nat_mul, mul_div_cancel₀ _ h, Complex.exp_pi_mul_I]
theorem ze_kD (k : ℤ) : ze m ^ (k * (D m : ℤ)) = ((sg ((-1) ^ k) : ℝ) : ℂ) := by
  rw [mul_comm, zpow_mul, ze_D]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩ <;> simp [sg, zpow_add₀, zpow_add, zpow_mul]
theorem ze_prim : IsPrimitiveRoot (ze m) (2 * D m) := by
  have h := Complex.isPrimitiveRoot_exp (2 * D m) (by unfold D; omega)
  have h1 : (D m : ℂ) ≠ 0 := by unfold D; exact_mod_cast (by omega : m * 2 + 2 ≠ 0)
  convert h using 1
  unfold ze; congr 1; push_cast; field_simp
theorem ze_eq {k k' : ℤ} (h : ze m ^ k = ze m ^ k') : ((2 * D m : ℕ) : ℤ) ∣ k - k' := by
  refine (ze_prim m).zpow_eq_one_iff_dvd _ |>.1 ?_
  rw [zpow_sub₀ (ze_ne m), h, div_self (zpow_ne_zero _ (ze_ne m))]

/-- `ρ₁ [x; y] = ζ^(m t_x) y` -/
def rhP (p : Pair t₀) : ℂ := ze m ^ ((m : ℤ) * p.1.1.1) * (p.1.2 : ℂ)
def rh : Vertex m t₀ → ℂ := Quotient.lift (s := verS m t₀) (rhP m) fun p q ⟨k, h, h'⟩ => by
  unfold rhP
  rw [h', h]
  simp only [shk]
  rw [show (m : ℤ) * (p.1.1.1 + k * (D m : ℤ)) = m * p.1.1.1 + (m * k) * D m by ring, zpow_add₀ (ze_ne m), ze_kD]
  push_cast
  have := congrArg (fun r : ℝ => (r : ℂ)) (sg_sq ((-1) ^ ((m : ℤ) * k)))
  push_cast at this
  linear_combination -(ze m ^ ((m : ℤ) * p.1.1.1) * (p.1.2 : ℂ)) * this
/-- `ρ₂ = ζ ρ₁` -/
def rh2 (v : Vertex m t₀) : ℂ := ze m * rh m v

theorem rh_mk (p : Pair t₀) : rh m (mk m p) = ze m ^ ((m : ℤ) * p.1.1.1) * (p.1.2 : ℂ) := rfl

/-- each vector `y` is `±ω₁` -/
theorem y_om (p : Pair t₀) : ∃ b : ℤ, p.1.2 = sg ((-1) ^ b) * om := by
  obtain ⟨u, h⟩ := p.2
  rw [h, l, ← mul_assoc, ← sg_mul]
  rcases Int.units_eq_one_or (u * F t₀ p.1.1.1) with h | h
  · exact ⟨0, by rw [h, zpow_zero]⟩
  · exact ⟨1, by rw [h, zpow_one]⟩

theorem rh_inj : Function.Injective (rh m (t₀ := t₀)) := by
  intro v v' h
  induction v using Quotient.inductionOn with
  | _ p =>
  induction v' using Quotient.inductionOn with
  | _ q =>
  change rh m (mk m p) = rh m (mk m q) at h
  obtain ⟨b, hb⟩ := y_om p
  obtain ⟨b', hb'⟩ := y_om q
  have ho : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 om_ne
  rw [rh_mk, rh_mk, hb, hb'] at h
  push_cast at h
  rw [← mul_assoc, ← mul_assoc, ← ze_kD, ← ze_kD, ← zpow_add₀ (ze_ne m), ← zpow_add₀ (ze_ne m)] at h
  have h1 := ze_eq m (mul_right_cancel₀ ho h)
  have hx := p.1.1.2
  have hx' := q.1.1.2
  obtain ⟨a, ha⟩ : ∃ a : ℤ, q.1.1.1 = p.1.1.1 + 2 * a := ⟨(q.1.1.1 - p.1.1.1) / 2, by omega⟩
  obtain ⟨e, he⟩ := h1
  have hD : ((D m : ℕ) : ℤ) = 2 * (m + 1) := by unfold D; push_cast; ring
  have h2 : ((m : ℤ) + 1) ∣ a := by
    refine ⟨a + 2 * e - b + b', ?_⟩
    rw [ha] at he; push_cast at he; rw [hD] at he
    have h3 : (2 : ℤ) * a = 2 * ((m + 1) * (a + 2 * e - b + b')) := by linear_combination he
    linarith
  obtain ⟨k, hk⟩ := h2
  refine Quotient.sound (s := verS m t₀) ⟨k, Subtype.ext ?_, ?_⟩
  · simp only [shk]; rw [ha, hk, hD]; ring
  · have h5 : b' = m * k + b - 2 * e - 2 * (m * k) := by
      have h6 : ((m : ℤ) + 1) * (b' + m * k - b + 2 * e) = 0 := by
        rw [ha, hk] at he; push_cast at he; rw [hD] at he
        have h3 : (4 : ℤ) * ((m + 1) * (b' + m * k - b + 2 * e)) = 0 := by linear_combination -2 * he
        linarith
      have := (mul_eq_zero.1 h6).resolve_left (by positivity)
      linarith
    rw [hb, hb', ← mul_assoc, ← sg_mul, ← zpow_add]
    congr 2
    rw [h5, show (m : ℤ) * k + b - 2 * e - 2 * (m * k) = (m * k + b) + 2 * (-e - m * k) by ring, zpow_add, zpow_mul]
    simp

theorem rh_range : Set.range (rh m (t₀ := t₀)) = {z | ∃ j < D m, z = ze m ^ (m * (t₀ : ℕ) + 2 * j) * (om : ℂ)} := by
  have hD : ((D m : ℕ) : ℤ) = 2 * (m + 1) := by unfold D; push_cast; ring
  have hDp : (0 : ℤ) < D m := by rw [hD]; positivity
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    induction v using Quotient.inductionOn with
    | _ p =>
    change ∃ j < D m, rh m (mk m p) = _
    obtain ⟨b, hb⟩ := y_om p
    have hx := p.1.1.2
    obtain ⟨a, ha⟩ : ∃ a : ℤ, p.1.1.1 = (t₀ : ℕ) + 2 * a := ⟨(p.1.1.1 - (t₀ : ℕ)) / 2, by omega⟩
    have hj0 : 0 ≤ (m * a + (m + 1) * b) % (D m : ℤ) := Int.emod_nonneg _ hDp.ne'
    have hj1 : (m * a + (m + 1) * b) % (D m : ℤ) < D m := Int.emod_lt_of_pos _ hDp
    have h1 := Int.emod_add_mul_ediv (m * a + (m + 1) * b) (D m : ℤ)
    generalize (m * a + (m + 1) * b) % (D m : ℤ) = j at hj0 hj1 h1
    generalize (m * a + (m + 1) * b) / (D m : ℤ) = q at h1
    refine ⟨j.toNat, by omega, ?_⟩
    rw [rh_mk, hb]
    push_cast
    rw [← mul_assoc, ← ze_kD, ← zpow_add₀ (ze_ne m)]
    congr 1
    rw [← zpow_natCast]
    push_cast
    rw [Int.toNat_of_nonneg hj0]
    have h2 : (m : ℤ) * p.1.1.1 + b * (D m : ℤ) = (m * (t₀ : ℕ) + 2 * j) + (2 * q) * D m := by
      rw [ha]; rw [hD] at h1 ⊢; linear_combination -2 * h1
    rw [h2, zpow_add₀ (ze_ne m), ze_kD, zpow_mul]
    simp [sg]
  · rintro ⟨j, -, rfl⟩
    let x : Place t₀ := ⟨(t₀ : ℕ) - 2 * j, by omega⟩
    refine ⟨mk m ⟨(x, sg ((-1) ^ j) * om), (-1) ^ j * F t₀ x.1, ?_⟩, ?_⟩
    · change _ = _ * (sg _ * om)
      rw [sg_mul, ← mul_assoc, mul_assoc (sg _) (sg _) (sg _), sg_sq, mul_one]
    · change ze m ^ ((m : ℤ) * ((t₀ : ℕ) - 2 * j)) * ((sg ((-1) ^ j) * om : ℝ) : ℂ) = _
      have h0 : ((sg ((-1) ^ j) : ℝ) : ℂ) = ze m ^ ((j : ℤ) * (D m : ℤ)) := by rw [ze_kD, zpow_natCast]
      push_cast
      rw [h0, ← mul_assoc, ← zpow_add₀ (ze_ne m), ← zpow_natCast]
      congr 2
      rw [hD]; push_cast; ring

theorem rh_w (u : ℤˣ) (v : Vertex m t₀) : rh m (wV m u v) = (sg u : ℂ) * rh m v := by
  induction v using Quotient.inductionOn with
  | _ p => change ze m ^ ((m : ℤ) * p.1.1.1) * ((sg u * p.1.2 : ℝ) : ℂ) = _ * (ze m ^ ((m : ℤ) * p.1.1.1) * (p.1.2 : ℂ)); push_cast; ring
theorem rh_R (v : Vertex m t₀) : rh m (RV m v) = ze m ^ 2 * rh m v := by
  induction v using Quotient.inductionOn with
  | _ p =>
    change ze m ^ ((m : ℤ) * (p.1.1.1 + -1 * 2)) * ((-p.1.2 : ℝ) : ℂ) = _ * (ze m ^ ((m : ℤ) * p.1.1.1) * (p.1.2 : ℂ))
    have hD : ((D m : ℕ) : ℤ) = 2 * (m + 1) := by unfold D; push_cast; ring
    have h := ze_D m
    rw [show (m : ℤ) * (p.1.1.1 + -1 * 2) = m * p.1.1.1 + 2 - D m by rw [hD]; ring, zpow_sub₀ (ze_ne m), h, zpow_add₀ (ze_ne m)]
    push_cast
    have h2 : ze m ^ (2 : ℤ) = ze m ^ 2 := by rw [← zpow_natCast]; norm_num
    generalize ze m ^ ((m : ℤ) * p.1.1.1) = A
    rw [h2]; ring
theorem rh_Rk (k : ℕ) (v : Vertex m t₀) : rh m ((RV m)^[k] v) = ze m ^ (2 * k) * rh m v := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', rh_R, ih, ← mul_assoc, ← pow_add]; congr 2; ring

/-- the facet `[C, u]` for the window `[s, s + D - 1]` -/
def facet (s : ℤ) (C : Set (Label m t₀)) (u : ℤˣ) : Set (Vertex m t₀) :=
  {v | ∃ a : Place t₀, s ≤ a.1 ∧ a.1 ≤ s + D m - 1 ∧ lab m a ∈ C ∧ v = mk m ⟨(a, sg u * l a), u, rfl⟩}

variable {m}
theorem no_compat (L L' : Label m t₀) : ¬ Compat L L' := fun ⟨_, x, y, _, _, _, _, h⟩ =>
  mul_ne_zero (mul_ne_zero (sg_ne _) al_ne) (mul_ne_zero (sg_ne _) om_ne) h
theorem cluster_iff (C : Set (Label m t₀)) : IsCluster C ↔ ∃ L, C = {L} := by
  have hs : ∀ C : Set (Label m t₀), C.Pairwise Compat → C.Subsingleton := fun C h L hL L' hL' => by
    by_contra hn; exact no_compat _ _ (h hL hL' hn)
  constructor
  · rintro ⟨h1, h2⟩
    have hne : C.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      have x : Place t₀ := ⟨(t₀ : ℕ), by simp⟩
      have := h2 {lab m x} (Set.pairwise_singleton _ _) (by rw [hn]; exact Set.empty_subset _)
      rw [hn] at this
      exact Set.singleton_ne_empty _ this
    obtain ⟨L, hL⟩ := hne
    exact ⟨L, (hs C h1).eq_singleton_of_mem hL⟩
  · rintro ⟨L, rfl⟩
    exact ⟨Set.pairwise_singleton _ _, fun C' h h' => (hs C' h).eq_singleton_of_mem (h' rfl)⟩
/-- each label has exactly one lift in each window -/
theorem lift_uniq (s : ℤ) (L : Label m t₀) : ∃ a : Place t₀, (s ≤ a.1 ∧ a.1 ≤ s + D m - 1 ∧ lab m a = L) ∧ ∀ a' : Place t₀, s ≤ a'.1 → a'.1 ≤ s + D m - 1 → lab m a' = L → a' = a := by
  have hDp : (0 : ℤ) < D m := by unfold D; positivity
  induction L using Quotient.inductionOn with
  | _ x =>
  have h0 := Int.emod_add_mul_ediv (x.1 - s) (D m : ℤ)
  have h1 := Int.emod_nonneg (x.1 - s) hDp.ne'
  have h2 := Int.emod_lt_of_pos (x.1 - s) hDp
  have e : (shk m (-((x.1 - s) / D m)) x).1 = s + (x.1 - s) % (D m : ℤ) := by simp only [shk]; linear_combination -h0
  refine ⟨shk m (-((x.1 - s) / D m)) x, ⟨by rw [e]; omega, by rw [e]; omega, ?_⟩, fun a h3 h4 h5 => ?_⟩
  · exact (Quotient.sound (s := labS m t₀) ⟨_, rfl⟩ : lab m x = _).symm
  · obtain ⟨k, hk⟩ := Quotient.exact (s := labS m t₀) h5
    have hk1 : x.1 = a.1 + k * D m := congrArg Subtype.val hk
    have : (x.1 - s) / D m = k := by
      rw [Int.ediv_eq_iff_of_pos hDp]
      constructor <;> nlinarith
    refine Subtype.ext ?_
    rw [this]; simp only [shk]; rw [hk1]; ring
/-- the facets are the single vertices -/
theorem facet_iff (s : ℤ) (A : Set (Vertex m t₀)) : (∃ C u, IsCluster C ∧ A = facet m s C u) ↔ ∃ v, A = {v} := by
  constructor
  · rintro ⟨C, u, hC, rfl⟩
    obtain ⟨L, rfl⟩ := (cluster_iff C).1 hC
    obtain ⟨a, ⟨h1, h2, h3⟩, h4⟩ := lift_uniq s L
    refine ⟨mk m ⟨(a, sg u * l a), u, rfl⟩, Set.ext fun v => ⟨?_, ?_⟩⟩
    · rintro ⟨a', k1, k2, k3, rfl⟩
      obtain rfl := h4 a' k1 k2 k3
      rfl
    · rintro rfl
      exact ⟨a, h1, h2, h3, rfl⟩
  · rintro ⟨v, rfl⟩
    induction v using Quotient.inductionOn with
    | _ p =>
    obtain ⟨a, ⟨h1, h2, h3⟩, h4⟩ := lift_uniq s (lab m p.1.1)
    obtain ⟨k, hk⟩ := Quotient.exact (s := labS m t₀) h3.symm
    let y := sg ((-1) ^ ((m : ℤ) * k)) * p.1.2
    obtain ⟨u, hu⟩ : ∃ u : ℤˣ, y = sg u * l a := by
      obtain ⟨b, hb⟩ := y_om p
      refine ⟨(-1) ^ ((m : ℤ) * k) * (-1) ^ b * F t₀ a.1, ?_⟩
      change _ * p.1.2 = _ * (sg _ * om)
      rw [hb, sg_mul, sg_mul]
      linear_combination -(sg ((-1) ^ ((m : ℤ) * k)) * sg ((-1) ^ b) * om) * sg_sq (F t₀ a.1)
    have hv : mk m p = mk m ⟨(a, sg u * l a), u, rfl⟩ := Quotient.sound (s := verS m t₀) ⟨k, hk, hu.symm⟩
    refine ⟨{lab m p.1.1}, u, (cluster_iff _).2 ⟨_, rfl⟩, ?_⟩
    change {mk m p} = _
    rw [hv]
    refine Set.ext fun w => ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨a, h1, h2, h3, rfl⟩
    · rintro ⟨a', k1, k2, k3, rfl⟩
      obtain rfl := h4 a' k1 k2 k3
      rfl

/-! ## Good forms in one variable -/

/-- Definition 2.4 for `n = 1`: `P` is homogeneous of degree `D`, invariant under `W = {1, -1}`, and its only critical point is `0` -/
def IsGood (m : ℕ) (P : MvPolynomial (Fin 1) ℂ) : Prop :=
  P.IsHomogeneous (D m) ∧ (∀ (u : ℤˣ) (x : Fin 1 → ℂ), eval (fun i => (sg u : ℂ) * x i) P = eval x P) ∧ ∀ x : Fin 1 → ℂ, (∀ i, eval x (pderiv i P) = 0) ↔ x = 0

theorem good_iff (P : MvPolynomial (Fin 1) ℂ) : IsGood m P ↔ ∃ c : ℂ, c ≠ 0 ∧ P = MvPolynomial.C c * MvPolynomial.X 0 ^ D m := by
  have hd : ∀ (c : ℂ) (x : Fin 1 → ℂ) i, eval x (pderiv i (MvPolynomial.C c * MvPolynomial.X 0 ^ D m)) = c * (D m * x 0 ^ (D m - 1)) := fun c x i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this
    rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
  have hD0 : (D m : ℂ) ≠ 0 := by unfold D; exact_mod_cast (by omega : m * 2 + 2 ≠ 0)
  constructor
  · rintro ⟨h1, -, h3⟩
    have hP : P = MvPolynomial.C (P.coeff (Finsupp.single 0 (D m))) * MvPolynomial.X 0 ^ D m := by
      ext e
      have he : e = Finsupp.single 0 (e 0) := Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; simp
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
      split_ifs with h
      · rw [← h, mul_one]
      · rw [mul_zero]
        by_contra hn
        have := h1 hn
        rw [he] at this
        have h6 : e 0 = D m := by simpa [Finsupp.weight_apply] using this
        exact h (by rw [he, h6])
    refine ⟨_, fun h0 => ?_, hP⟩
    rw [h0] at hP
    have := (h3 fun _ => 1).1 fun i => by rw [hP, hd]; simp
    exact one_ne_zero (congrFun this 0)
  · rintro ⟨c, hc, rfl⟩
    refine ⟨?_, fun u x => ?_, fun x => ?_⟩
    · simpa using (MvPolynomial.isHomogeneous_C (Fin 1) c).mul ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 1)).pow (D m))
    · simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_pow]
      have : (sg u : ℂ) ^ D m = 1 := by
        rcases sg_cases u with h | h
        · rw [h]; simp
        · rw [h]; push_cast; exact Even.neg_one_pow ⟨m + 1, by unfold D; ring⟩
      rw [this, one_mul]
    · constructor
      · intro h
        have := h 0
        rw [hd] at this
        have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc)).resolve_left hD0
        refine funext fun i => ?_
        rw [Subsingleton.elim i 0]
        exact pow_eq_zero_iff (by unfold D; omega) |>.1 h1
      · rintro rfl i
        rw [hd]; simp [D]

theorem orbit {c : ℂ} (hc : c ≠ 0) : ∃ x₀ : ℂ, x₀ ≠ 0 ∧ {x : ℂ | c * x ^ D m = 1} = {x | ∃ z : ℂ, z ^ D m = 1 ∧ x = z * x₀} := by
  have hD : D m ≠ 0 := by unfold D; omega
  obtain ⟨x₀, h0⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero hD)
  have hx : x₀ ≠ 0 := by rintro rfl; rw [zero_pow hD] at h0; exact inv_ne_zero hc h0.symm
  refine ⟨x₀, hx, Set.ext fun x => ⟨fun h => ⟨x / x₀, ?_, (div_mul_cancel₀ _ hx).symm⟩, ?_⟩⟩
  · have h : c * x ^ D m = 1 := h
    rw [div_pow, h0, div_inv_eq_mul, mul_comm]; exact h
  · rintro ⟨z, hz, rfl⟩
    change c * _ = 1
    rw [mul_pow, hz, h0, one_mul, mul_inv_cancel₀ hc]

theorem ze_all {z : ℂ} (hz : z ^ D m = 1) : ∃ j < D m, z = ze m ^ (2 * j) := by
  have h : IsPrimitiveRoot (ze m ^ 2) (D m) := (ze_prim m).pow (by unfold D; omega) rfl
  haveI : NeZero (D m) := ⟨by unfold D; omega⟩
  obtain ⟨j, hj, e⟩ := h.eq_pow_of_pow_eq_one hz
  exact ⟨j, hj, by rw [← e, pow_mul]⟩
theorem ze_root (j : ℕ) : (ze m ^ (2 * j)) ^ D m = 1 := by
  rw [← pow_mul, show 2 * j * D m = 2 * D m * j by ring, pow_mul, (ze_prim m).pow_eq_one, one_pow]

variable (m t₀)
/-- **Example 2.3.** -/
theorem rank_one :
    -- `D` vertices, and the facets are the single vertices (for each choice of the window)
    D m = 2 * m + 2 ∧ Nat.card (Vertex m t₀) = D m ∧ (∀ (s : ℤ) (A : Set (Vertex m t₀)), (∃ C u, IsCluster C ∧ A = facet m s C u) ↔ ∃ v, A = {v}) ∧
    -- the vectors `ρ₁(v)`
    Function.Injective (rh m (t₀ := t₀)) ∧ Set.range (rh m (t₀ := t₀)) = {z | ∃ j < D m, z = ze m ^ (m * (t₀ : ℕ) + 2 * j) * (om : ℂ)} ∧
    -- the good forms
    (∀ P : MvPolynomial (Fin 1) ℂ, IsGood m P ↔ ∃ c : ℂ, c ≠ 0 ∧ P = MvPolynomial.C c * MvPolynomial.X 0 ^ D m) ∧
    -- `{c x^D = 1}` is one orbit of `μ_D`
    (∀ c : ℂ, c ≠ 0 → ∃ x₀ : ℂ, x₀ ≠ 0 ∧ {x : ℂ | c * x ^ D m = 1} = {x | ∃ z : ℂ, z ^ D m = 1 ∧ x = z * x₀}) ∧
    -- `-1 ∈ W` and `exp(πi) = exp(2πi (m+1)/D) ∈ μ_D` act in the same way on the vertices, and as `x ↦ -x` on `ℂ`
    (ze m ^ (2 * (m + 1)) = -1 ∧ (∀ v : Vertex m t₀, wV m (-1) v = (RV m)^[m + 1] v) ∧ (∀ x : ℂ, (sg (-1) : ℂ) * x = ze m ^ (2 * (m + 1)) * x)) ∧
    -- the `G`-sets are isomorphic, for `R` and for its inverse
    ∀ c : ℂ, c ≠ 0 →
      (∃ e : Vertex m t₀ ≃ {x : ℂ // c * x ^ D m = 1}, ∀ (u : ℤˣ) (k : ℕ) v, (e ((RV m)^[k] (wV m u v)) : ℂ) = ze m ^ (2 * k) * ((sg u : ℂ) * e v)) ∧
      ∃ e : Vertex m t₀ ≃ {x : ℂ // c * x ^ D m = 1}, ∀ (u : ℤˣ) (k : ℕ) v, (e ((RV m)^[k] (wV m u v)) : ℂ) = (ze m ^ (2 * k))⁻¹ * ((sg u : ℂ) * e v) := by
  have hDe : D m = 2 * (m + 1) := by unfold D; ring
  have hm1 : ze m ^ (2 * (m + 1)) = -1 := by rw [← hDe, ← zpow_natCast]; exact ze_D m
  have ho : (om : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 om_ne
  let b : ℂ := ze m ^ (m * (t₀ : ℕ)) * om
  have hb : b ≠ 0 := mul_ne_zero (pow_ne_zero _ (ze_ne m)) ho
  -- the quotients `ρ₁(v)/b` are the `D`-th roots of unity
  have hq : ∀ v : Vertex m t₀, (rh m v / b) ^ D m = 1 := fun v => by
    have : rh m v ∈ Set.range (rh m (t₀ := t₀)) := ⟨v, rfl⟩
    rw [rh_range] at this
    obtain ⟨j, -, h⟩ := this
    have : rh m v / b = ze m ^ (2 * j) := by rw [h, div_eq_iff hb, pow_add]; ring
    rw [this, ze_root]
  have hq2 : ∀ z : ℂ, z ^ D m = 1 → ∃ v : Vertex m t₀, rh m v / b = z := fun z hz => by
    obtain ⟨j, hj, rfl⟩ := ze_all hz
    have : ze m ^ (m * (t₀ : ℕ) + 2 * j) * (om : ℂ) ∈ Set.range (rh m (t₀ := t₀)) := by rw [rh_range]; exact ⟨j, hj, rfl⟩
    obtain ⟨v, hv⟩ := this
    exact ⟨v, by rw [hv, div_eq_iff hb, pow_add]; ring⟩
  have hsg : ∀ u : ℤˣ, ((sg u : ℂ))⁻¹ = sg u := fun u => by rcases sg_cases u with h | h <;> rw [h] <;> norm_num
  have hsg' : ∀ u : ℤˣ, (sg u : ℂ) ^ D m = 1 := fun u => by
    rcases sg_cases u with h | h
    · rw [h]; simp
    · rw [h, hDe, pow_mul]; norm_num
  have hE : ∀ (c : ℂ), c ≠ 0 → ∀ i : Bool, ∃ e : Vertex m t₀ ≃ {x : ℂ // c * x ^ D m = 1}, ∃ x₀ : ℂ, ∀ v, (e v : ℂ) = (if i then (rh m v / b)⁻¹ else rh m v / b) * x₀ := fun c hc i => by
    obtain ⟨x₀, hx, hO⟩ := orbit (m := m) hc
    have hz : ∀ v : Vertex m t₀, (if i then (rh m v / b)⁻¹ else rh m v / b) ^ D m = 1 := fun v => by
      split_ifs
      · rw [inv_pow, hq, inv_one]
      · exact hq v
    let f : Vertex m t₀ → {x : ℂ // c * x ^ D m = 1} := fun v => ⟨(if i then (rh m v / b)⁻¹ else rh m v / b) * x₀, by
      have : (if i then (rh m v / b)⁻¹ else rh m v / b) * x₀ ∈ {x : ℂ | c * x ^ D m = 1} := by rw [hO]; exact ⟨_, hz v, rfl⟩
      exact this⟩
    refine ⟨Equiv.ofBijective f ⟨fun v v' h => ?_, fun x => ?_⟩, x₀, fun v => rfl⟩
    · have h1 := mul_right_cancel₀ hx (congrArg Subtype.val h : _ * x₀ = _ * x₀)
      refine rh_inj m ?_
      cases i
      · exact (div_left_inj' hb).1 (by simpa using h1)
      · exact (div_left_inj' hb).1 (inv_injective (by simpa using h1))
    · have : x.1 ∈ {x : ℂ | c * x ^ D m = 1} := x.2
      rw [hO] at this
      obtain ⟨z, hz1, hz2⟩ := this
      cases i
      · obtain ⟨v, hv⟩ := hq2 z hz1
        exact ⟨v, Subtype.ext (by change (if false = true then _ else _) * x₀ = x.1; rw [if_neg (by decide), hv, hz2])⟩
      · obtain ⟨v, hv⟩ := hq2 z⁻¹ (by rw [inv_pow, hz1, inv_one])
        exact ⟨v, Subtype.ext (by change (if true = true then _ else _) * x₀ = x.1; rw [if_pos rfl, hv, inv_inv, hz2])⟩
  refine ⟨by unfold D; ring, ?_, facet_iff, rh_inj m, rh_range m, good_iff, fun c hc => orbit hc, ⟨hm1, fun v => rh_inj m ?_, fun x => by rw [hm1]; simp [sg]⟩, fun c hc => ⟨?_, ?_⟩⟩
  · obtain ⟨e, -⟩ := hE 1 one_ne_zero false
    haveI : NeZero (D m) := ⟨by unfold D; omega⟩
    rw [Nat.card_congr e]
    let g : {x : ℂ // 1 * x ^ D m = 1} ≃ {x : ℂ // x ∈ Polynomial.nthRootsFinset (D m) (1 : ℂ)} := Equiv.subtypeEquivRight fun x => by
      rw [one_mul, Polynomial.mem_nthRootsFinset (NeZero.pos _)]
    rw [Nat.card_congr g, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact ((ze_prim m).pow (by unfold D; omega) rfl : IsPrimitiveRoot (ze m ^ 2) (D m)).card_nthRootsFinset
  · rw [rh_w, rh_Rk, hm1]; simp [sg]
  · obtain ⟨e, x₀, he⟩ := hE c hc false
    refine ⟨e, fun u k v => ?_⟩
    rw [he, he, rh_Rk, rh_w]; simp only [Bool.false_eq_true, if_false]; ring
  · obtain ⟨e, x₀, he⟩ := hE c hc true
    refine ⟨e, fun u k v => ?_⟩
    rw [he, he, rh_Rk, rh_w]; simp only [if_true]
    rw [mul_div_assoc, mul_div_assoc, mul_inv, mul_inv, hsg]; ring

end MilnorFibres.RankOne
end
#print axioms MilnorFibres.RankOne.rank_one
