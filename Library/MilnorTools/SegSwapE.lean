/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.ParkingComplex.Step79.Main
public import Library.ParkingComplex.Step80.Opt77
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step72.Time
public import Library.MilnorTools.EarDiagonalAvoids

@[expose] public section

/-!
# The Coxeter system `D_n` on the arcs of a punctured polygon

HAND PROOF. The first part defines the ideal triangulations of the once punctured `n`-gon in the universal cover (`PT`) and the punctured arcs (`Rad`). The rest is linear algebra for the Coxeter matrix `coxD` of `D_n` on the nodes `0, …, n - 1`, `n ≥ 3`.
(1) `prod_coord`: the product of the reflections of one colour changes a coordinate `v_j` of this colour to `-v_j` plus the sum of the coordinates at the neighbours.
(2) Vectors `U_m`, `m` an integer, are defined by a square wave with the half period `n - 1`, and `E` is the vector with the entries `±1/2` at the two nodes of the fork. The wave satisfies the relations of a frieze at the nodes of each colour, at the start and at the fork (`gU_white`, `gU_black`, `gU_neg_one`, `gU_top`). So the Coxeter element carries `U_m` to `U_(m+1)`
and `E` to `-E` (`cox_U`, `cox_E`), and `U_(m+n-1) = -U_m` (`U_add`).
(3) `simple_white`, `simple_black`, `simple_fork`, `simple_form`: each simple root is `±(U_m - U_m')` or `±(U_m ± E)`. This is a check of the wave by cases.
(4) `order_D`: the simple roots span, so by (2) the Coxeter element has the order `2n - 2`. `irrD`: the diagram is connected, so the system is irreducible.

FIDELITY. This is a support file. It states no printed result of the paper. The case analysis on the wave is by computation with inequalities of integers.
-/

set_option maxHeartbeats 400000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

namespace PuncArea

macro "fl" : tactic => `(tactic| first
  | (simp only [inC, inD, ltCD]; omega)
  | (simp [inC, inD, ltCD, *]; done)
  | (simp [inC, inD, ltCD, *]; omega))

variable {n : ℤ} {X : ℤ → ℝ × ℝ}

end PuncArea

namespace PuncArea

/-- An ideal triangulation of the once-punctured n-gon, drawn in the universal cover (vertices ℤ, the puncture is
`none`).  The triangles are indexed by their middle vertex k: the triangle of k is (l k, k, r k).  Its long side (l k, r k) is a diagonal
(r k an integer) or a radius (r k = none), and modulo n each diagonal and each radius is the long side of exactly one triangle.
If there is only one radius (x, puncture), then the loop (x, x+n) is one of the long sides, and the triangle (x, x+n, puncture) inside the loop
is a triangle of the structure (the self-folded triangle). -/
structure PT (n : ℤ) where
  l : ℤ → ℤ
  r : ℤ → Option ℤ
  l_shift : ∀ k, l (k+n) = l k + n
  r_shift : ∀ k, r (k+n) = (r k).map (· + n)
  l_lt : ∀ k, l k < k
  r_gt : ∀ k y, r k = some y → k < y
  /-- a diagonal has length at most n (length n: the loop) -/
  width : ∀ k y, r k = some y → y ≤ l k + n
  /-- two consecutive radii are at most n apart -/
  width' : ∀ k, k ≤ l k + n
  /-- the triangle on the other side of the long side -/
  up : ∀ k, (∃ y, r k = some y ∧ l y = l k) ∨ r (l k) = r k
  /-- the inner triangle at a left side that is not an edge of the polygon -/
  left_in : ∀ j, l j ≠ j - 1 → ∃ k, l k = l j ∧ r k = some j
  /-- the next triangle at a right side that is not an edge of the polygon -/
  right_in : ∀ j, r j ≠ some (j+1) → ∃ k, l k = j ∧ r k = r j
  /-- each edge of the polygon is a side of a triangle -/
  side : ∀ x, l (x+1) = x ∨ r x = some (x+1)
  /-- the sides do not cross -/
  nc : ∀ x y p q, ((l y = x) ∨ (r x = some y)) → ((∃ z, q = some z ∧ l z = p) ∨ r p = q) → x < p → p < y →
    ∃ z, q = some z ∧ z ≤ y

variable {n : ℤ}

end PuncArea

namespace PuncArea

variable {n : ℤ}

open Classical in
/-- indicator -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

section field

variable (D : PT n) (f : ℤ → ℝ × ℝ)

/-- radial part: half of the sum over one period of radii before the place z -/
noncomputable def Rad (z : ℤ) : ℝ × ℝ := (1/2 : ℝ) • ∑ᶠ j, ind (D.r j = none ∧ z - n ≤ D.l j ∧ D.l j < z) • f j

variable {D f}

end field

end PuncArea

set_option maxHeartbeats 800000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

namespace TYPED

open F16

open scoped BigOperators

def adj (n : ℕ) (i j : Fin n) : Prop :=
  ((i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ i.val + 1 < n ∧ j.val + 1 < n) ∨
  (i.val + 3 = n ∧ j.val + 1 = n) ∨ (j.val + 3 = n ∧ i.val + 1 = n)

instance (n : ℕ) : DecidableRel (adj n) := fun i j => by unfold adj; infer_instance

lemma adj_comm {n : ℕ} (i j : Fin n) : adj n i j ↔ adj n j i := by
  unfold adj; constructor <;> intro h <;> omega

/-- The Coxeter matrix of `D_n` on the 0-based nodes: `1` on the diagonal, `3` on an edge, `2` otherwise. -/
def dM (n : ℕ) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if i = j then 1 else if adj n i j then 3 else 2

/-- The Coxeter matrix of `D_n` (Mathlib's `CoxeterMatrix.D` at this pin is a different matrix). -/
def coxD (n : ℕ) : CoxeterMatrix (Fin n) where
  M := dM n
  isSymm := Matrix.IsSymm.ext fun i j => by
    simp only [dM, Matrix.of_apply]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      simp only [adj_comm j i]
  diagonal i := by simp [dM]
  off_diagonal i j h := by
    simp only [dM, Matrix.of_apply, if_neg h]
    split_ifs <;> decide

variable {N : ℕ}

theorem coxD_apply (i j : Fin N) : coxD N i j = if i = j then 1 else if adj N i j then 3 else 2 := rfl

theorem formD (i j : Fin N) :
    F16.CoxeterMatrix.geometricForm (coxD N) (simpleRoot i) (simpleRoot j) =
      if i = j then 1 else if adj N i j then -(1/2) else 0 := by
  rw [F16.Glue.geometricForm_simpleRoot_simpleRoot, coxD_apply]
  split_ifs with h1 h2
  · simp
  · rw [show ((3:ℕ):ℝ) = 3 by norm_num, Real.cos_pi_div_three]
  · rw [show ((2:ℕ):ℝ) = 2 by norm_num, Real.cos_pi_div_two, neg_zero]

theorem adj_ne {i j : Fin N} (h : adj N i j) : i ≠ j := by
  rintro rfl; unfold adj at h; omega

/-- the sum of the coefficients at the neighbours -/
noncomputable def nb (v : Fin N →₀ ℝ) (j : Fin N) : ℝ := ∑ k, if adj N j k then v k else 0

theorem form_nb (v : Fin N →₀ ℝ) (j : Fin N) :
    2 * F16.CoxeterMatrix.geometricForm (coxD N) (simpleRoot j) v = 2 * v j - nb v j := by
  induction v using Finsupp.induction_linear with
  | zero => simp [nb]
  | add f g hf hg =>
    have : nb (f + g) j = nb f j + nb g j := by
      unfold nb; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [map_add, mul_add, hf, hg, this, Finsupp.add_apply]; ring
  | single k a =>
    have e : (Finsupp.single k a : Fin N →₀ ℝ) = a • simpleRoot k := by simp [simpleRoot]
    have h : nb (Finsupp.single k a) j = if adj N j k then a else 0 := by
      unfold nb
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h, e, map_smul, formD, smul_eq_mul]
    simp only [Finsupp.smul_apply, simpleRoot, Finsupp.single_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      have : ¬ adj N j j := fun h => adj_ne h rfl
      simp [this]
    · rw [if_neg hjk, if_neg (Ne.symm hjk)]
      split_ifs <;> ring

variable {W : Type} [Group W] {cs : CoxeterSystem (coxD N) W}

theorem fsum_apply {ι : Type*} (s : Finset ι) (f : ι → Fin N →₀ ℝ) (j : Fin N) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j :=
  map_sum (Finsupp.lapply j : (Fin N →₀ ℝ) →ₗ[ℝ] ℝ) f s

/-- the coordinates of a colour product -/
theorem prod_coord (χ : Bicolouring cs) (b : Bool) (v : Fin N →₀ ℝ) (j : Fin N) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) v j = if χ.colour j = b then - v j + nb v j else v j := by
  rw [F44.Bridge.prod_apply, Finsupp.sub_apply, fsum_apply, Finset.sum_filter]
  have : ∀ i : Fin N, (if χ.colour i = b then ((2 * F16.CoxeterMatrix.geometricForm (coxD N) (simpleRoot i) v) • simpleRoot i) j else 0) =
      if i = j then (if χ.colour j = b then 2 * v j - nb v j else 0) else 0 := by
    intro i
    rw [form_nb]
    by_cases hij : i = j
    · subst hij; simp [simpleRoot]
    · simp [simpleRoot, Finsupp.single_apply, hij]
  rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> ring

def idx (i : Fin N) : ℤ := if i.val + 1 = N then i.val - 1 else i.val

/-- the neighbour sum of a vector with a profile g -/
theorem nb_eval (hN : 3 ≤ N) {v : Fin N →₀ ℝ} {g : ℤ → ℝ} (h1 : ∀ k : Fin N, k.val + 3 ≤ N → v k = g k.val)
    (h2 : v ⟨N-2, by omega⟩ + v ⟨N-1, by omega⟩ = g (N-2)) (h0 : g (-1) = 0) (j : Fin N) :
    nb v j = if j.val + 3 ≤ N then g (idx j - 1) + g (idx j + 1) else g (N-3) := by
  have hj := j.isLt
  unfold nb
  rw [← Finset.sum_filter]
  by_cases c1 : j.val + 3 ≤ N
  · rw [if_pos c1]
    have hi : idx j = j.val := by unfold idx; rw [if_neg (by omega)]
    rw [hi]
    by_cases c2 : j.val + 3 = N
    · have e2 : g ((j.val:ℤ) + 1) = v ⟨N-2, by omega⟩ + v ⟨N-1, by omega⟩ := by rw [h2]; congr 1; omega
      rw [e2]
      by_cases c3 : j.val = 0
      · have : Finset.univ.filter (fun k => adj N j k) = {⟨N-2, by omega⟩, ⟨N-1, by omega⟩} := by
          ext k; have := k.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk]
          unfold adj; constructor <;> intro hh <;> omega
        rw [this, Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega), c3]
        simp [h0]
      · have : Finset.univ.filter (fun k => adj N j k) = {⟨j.val-1, by omega⟩, ⟨N-2, by omega⟩, ⟨N-1, by omega⟩} := by
          ext k; have := k.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk]
          unfold adj; constructor <;> intro hh <;> omega
        rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
          Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega), h1 _ (by simp only; omega)]
        congr 2; simp only; omega
    · by_cases c3 : j.val = 0
      · have : Finset.univ.filter (fun k => adj N j k) = {⟨1, by omega⟩} := by
          ext k; have := k.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk]
          unfold adj; constructor <;> intro hh <;> omega
        rw [this, Finset.sum_singleton, h1 _ (by simp only; omega), c3]
        simp [h0]
      · have : Finset.univ.filter (fun k => adj N j k) = {⟨j.val-1, by omega⟩, ⟨j.val+1, by omega⟩} := by
          ext k; have := k.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk]
          unfold adj; constructor <;> intro hh <;> omega
        rw [this, Finset.sum_pair (by simp only [ne_eq, Fin.ext_iff]; omega), h1 _ (by simp only; omega), h1 _ (by simp only; omega)]
        congr 2 <;> simp only <;> omega
  · rw [if_neg c1]
    have : Finset.univ.filter (fun k => adj N j k) = {⟨N-3, by omega⟩} := by
      ext k; have := k.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.val_mk]
      unfold adj; constructor <;> intro hh <;> omega
    rw [this, Finset.sum_singleton, h1 _ (by simp only; omega)]
    congr 1; simp only; omega

/-- square wave with the half period M -/
def sw (M t : ℤ) : ℤ := if t % (2*M) < M then 1 else -1

theorem sw_of {M t : ℤ} (r q : ℤ) (h : t = r + 2*M*q) (h0 : 0 ≤ r) (h1 : r < 2*M) : sw M t = if r < M then 1 else -1 := by
  unfold sw
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]

theorem sw_res {M : ℤ} (hM : 0 < M) (t : ℤ) : ∃ r q, t = r + 2*M*q ∧ 0 ≤ r ∧ r < 2*M :=
  ⟨t % (2*M), t / (2*M), (Int.emod_add_mul_ediv t _).symm, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem sw_add {M : ℤ} (hM : 0 < M) (t : ℤ) : sw M (t + M) = - sw M t := by
  obtain ⟨r, q, h, h0, h1⟩ := sw_res hM t
  rw [sw_of r q h h0 h1]
  by_cases c : r < M
  · rw [sw_of (r+M) q (by rw [h]; ring) (by omega) (by omega), if_pos c, if_neg (by omega)]
  · rw [sw_of (r-M) (q+1) (by rw [h]; ring) (by omega) (by omega), if_neg c, if_pos (by omega)]; rfl

/-- values of the square wave on four half periods -/
theorem sw_cases {M t : ℤ} (hM : 0 < M) (h1 : -(2*M) ≤ t) (h2 : t < 3*M) :
    (-(2*M) ≤ t ∧ t < -M ∧ sw M t = 1) ∨ (-M ≤ t ∧ t < 0 ∧ sw M t = -1) ∨ (0 ≤ t ∧ t < M ∧ sw M t = 1) ∨
      (M ≤ t ∧ t < 2*M ∧ sw M t = -1) ∨ (2*M ≤ t ∧ t < 3*M ∧ sw M t = 1) := by
  by_cases c1 : t < -M
  · exact Or.inl ⟨h1, c1, by rw [sw_of (t+2*M) (-1) (by ring) (by omega) (by omega), if_pos (by omega)]⟩
  by_cases c2 : t < 0
  · exact Or.inr (Or.inl ⟨by omega, c2, by rw [sw_of (t+2*M) (-1) (by ring) (by omega) (by omega), if_neg (by omega)]⟩)
  by_cases c3 : t < M
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, c3, by rw [sw_of t 0 (by ring) (by omega) (by omega), if_pos (by omega)]⟩))
  by_cases c4 : t < 2*M
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4, by rw [sw_of t 0 (by ring) (by omega) (by omega), if_neg (by omega)]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h2, by rw [sw_of (t-2*M) 1 (by ring) (by omega) (by omega), if_pos (by omega)]⟩)))

/-- left end of the arc of the node with number t -/
def ax (κ t : ℤ) : ℤ := -((t + κ + 3)/2)

/-- the profile of U_m -/
noncomputable def gU (M κ m t : ℤ) : ℝ := ((sw M (ax κ t + t + 1 - m) - sw M (ax κ t - m) : ℤ) : ℝ) / 2

noncomputable def U (N : ℕ) (κ m : ℤ) : Fin N →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => (if i.val + 3 ≤ N then 1 else 1/2) * gU ((N:ℤ)-1) κ m (idx i)

noncomputable def E (N : ℕ) : Fin N →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun i => if i.val + 2 = N then -(1/2) else if i.val + 1 = N then 1/2 else 0

theorem U_apply (κ m : ℤ) (i : Fin N) : U N κ m i = (if i.val + 3 ≤ N then 1 else 1/2) * gU ((N:ℤ)-1) κ m (idx i) := rfl

theorem E_apply (i : Fin N) : E N i = if i.val + 2 = N then -(1/2) else if i.val + 1 = N then 1/2 else 0 := rfl

theorem U_add (hN : 3 ≤ N) (κ m : ℤ) : U N κ (m + (N-1)) = - U N κ m := by
  ext i
  rw [Finsupp.neg_apply, U_apply, U_apply]
  have h : ∀ t, sw ((N:ℤ)-1) (t - (m + (N-1))) = - sw ((N:ℤ)-1) (t - m) := by
    intro t
    have := sw_add (M := (N:ℤ)-1) (by omega) (t - (m + (N-1)))
    rw [show t - (m + ((N:ℤ)-1)) + (N-1) = t - m by ring] at this
    omega
  unfold gU
  rw [h, h]; push_cast; ring

/-- the frieze relations of the profile -/
theorem gU_white {M κ t : ℤ} (m : ℤ) (h : (t + κ) % 2 = 0) :
    gU M κ (m+1) t + gU M κ m t = gU M κ m (t-1) + gU M κ m (t+1) := by
  obtain ⟨a, ha⟩ : ∃ a, t + κ = 2*a := ⟨(t+κ)/2, by omega⟩
  have e1 : ax κ t = -(a+1) := by unfold ax; omega
  have e2 : ax κ (t-1) = -(a+1) := by unfold ax; omega
  have e3 : ax κ (t+1) = -(a+2) := by unfold ax; omega
  unfold gU
  rw [e1, e2, e3, show -(a+1) + t + 1 - (m+1) = -(a+1) + (t-1) + 1 - m by ring, show -(a+1) - (m+1) = -(a+2) - m by ring,
    show -(a+2) + (t+1) + 1 - m = -(a+1) + t + 1 - m by ring]
  push_cast; ring

theorem gU_black {M κ t : ℤ} (m : ℤ) (h : (t + κ) % 2 = 1) :
    gU M κ (m+1) t + gU M κ m t = gU M κ (m+1) (t-1) + gU M κ (m+1) (t+1) := by
  obtain ⟨a, ha⟩ : ∃ a, t + κ = 2*a + 1 := ⟨(t+κ)/2, by omega⟩
  have e1 : ax κ t = -(a+2) := by unfold ax; omega
  have e2 : ax κ (t-1) = -(a+1) := by unfold ax; omega
  have e3 : ax κ (t+1) = -(a+2) := by unfold ax; omega
  unfold gU
  rw [e1, e2, e3, show -(a+1) + (t-1) + 1 - (m+1) = -(a+2) + t + 1 - (m+1) by ring, show -(a+1) - (m+1) = -(a+2) - m by ring,
    show -(a+2) + (t+1) + 1 - (m+1) = -(a+2) + t + 1 - m by ring]
  push_cast; ring

theorem gU_neg_one (M κ m : ℤ) : gU M κ m (-1) = 0 := by
  unfold gU; rw [show ax κ (-1) + -1 + 1 - m = ax κ (-1) - m by ring]; simp

theorem gU_top (hN : 3 ≤ N) (κ m : ℤ) : gU ((N:ℤ)-1) κ m (N-1) = gU ((N:ℤ)-1) κ m (N-3) := by
  have hM : (0:ℤ) < (N:ℤ)-1 := by omega
  have e : ax κ ((N:ℤ)-3) = ax κ ((N:ℤ)-1) + 1 := by unfold ax; omega
  unfold gU
  rw [e]
  have h1 := sw_add hM (ax κ ((N:ℤ)-1) + 1 - m)
  have h2 := sw_add hM (ax κ ((N:ℤ)-1) - m)
  rw [show ax κ ((N:ℤ)-1) + 1 - m + ((N:ℤ)-1) = ax κ ((N:ℤ)-1) + ((N:ℤ)-1) + 1 - m by ring] at h1
  rw [show ax κ ((N:ℤ)-1) - m + ((N:ℤ)-1) = ax κ ((N:ℤ)-1) + 1 + ((N:ℤ)-3) + 1 - m by ring] at h2
  rw [h1, h2]; push_cast; ring

theorem adj_colour (χ : Bicolouring cs) {i j : Fin N} (h : adj N i j) : χ.colour i ≠ χ.colour j := by
  apply F16.Glue.colour_ne_of_adj χ
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨adj_ne h, Or.inl ?_⟩
  rw [coxD_apply, if_neg (adj_ne h), if_pos h]; decide

/-- the shift between the levels and the sums of the arcs: 0 if the first node is white, 1 if it is black -/
def kap (χ : Bicolouring cs) : ℤ := if h : 0 < N then (if χ.colour ⟨0, h⟩ = false then 0 else 1) else 0

theorem kap_01 (χ : Bicolouring cs) : kap χ = 0 ∨ kap χ = 1 := by unfold kap; split_ifs <;> simp

theorem white_iff (hN : 3 ≤ N) (χ : Bicolouring cs) (i : Fin N) : χ.colour i = false ↔ (idx i + kap χ) % 2 = 0 := by
  have key : ∀ (k : ℕ) (hk : k + 1 < N), χ.colour ⟨k, by omega⟩ = false ↔ ((k:ℤ) + kap χ) % 2 = 0 := by
    intro k
    induction k with
    | zero => intro hk; unfold kap; rw [dif_pos (by omega)]; split_ifs with h <;> simp [h]
    | succ k ih =>
      intro hk
      have h := adj_colour χ (i := ⟨k, by omega⟩) (j := ⟨k+1, by omega⟩) (Or.inl ⟨Or.inl rfl, by simp only; omega, by simp only; omega⟩)
      have h1 := ih (by omega)
      have h2 : χ.colour ⟨k+1, by omega⟩ = false ↔ ¬ χ.colour ⟨k, by omega⟩ = false := by
        cases ha : χ.colour ⟨k, by omega⟩ <;> cases hb : χ.colour ⟨k+1, by omega⟩ <;> simp_all
      rw [h2, h1]; push_cast; omega
  by_cases c : i.val + 1 = N
  · have h := adj_colour χ (i := ⟨N-3, by omega⟩) (j := i) (Or.inr (Or.inl ⟨by simp only; omega, c⟩))
    have h1 := key (N-3) (by omega)
    have h2 : χ.colour i = false ↔ ¬ χ.colour ⟨N-3, by omega⟩ = false := by
      cases ha : χ.colour ⟨N-3, by omega⟩ <;> cases hb : χ.colour i <;> simp_all
    rw [h2, h1]; unfold idx; rw [if_pos c]; omega
  · have := key i.val (by have := i.isLt; omega)
    unfold idx; rw [if_neg c]; exact this

theorem black_iff (hN : 3 ≤ N) (χ : Bicolouring cs) (i : Fin N) : χ.colour i = true ↔ (idx i + kap χ) % 2 = 1 := by
  have := white_iff hN χ i
  cases h : χ.colour i <;> simp_all <;> omega

theorem U_low {κ m : ℤ} (k : Fin N) (h : k.val + 3 ≤ N) : U N κ m k = gU ((N:ℤ)-1) κ m k.val := by
  rw [U_apply, if_pos h, one_mul]; unfold idx; rw [if_neg (by omega)]

theorem U_high {κ m : ℤ} (k : Fin N) (h : ¬ k.val + 3 ≤ N) : U N κ m k = 1/2 * gU ((N:ℤ)-1) κ m (N-2) := by
  have := k.isLt
  rw [U_apply, if_neg h]; congr 2; unfold idx; split_ifs <;> omega

theorem cox_U (hN : 3 ≤ N) (χ : Bicolouring cs) (m : ℤ) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (U N (kap χ) m) = U N (kap χ) (m+1) := by
  set κ := kap χ with hκ
  set M : ℤ := (N:ℤ) - 1 with hMd
  rw [F16.Glue.geometricRepresentation_mul_apply]
  set w := F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (U N κ m) with hw
  have nbU := fun j => nb_eval hN (v := U N κ m) (g := gU M κ m) (fun k hk => U_low k hk)
    (by rw [U_high _ (by simp only; omega), U_high _ (by simp only; omega)]; ring) (gU_neg_one _ _ _) j
  have top := gU_top hN κ m
  have top' := gU_top hN κ (m+1)
  have e1 : ((N:ℤ) - 2) - 1 = N - 3 := by ring
  have e2 : ((N:ℤ) - 2) + 1 = N - 1 := by ring
  have w1 : ∀ j, w j = U N κ (if χ.colour j = false then m+1 else m) j := by
    intro j
    rw [hw, prod_coord, nbU]
    have hc := white_iff hN χ j
    by_cases c : χ.colour j = false
    · rw [if_pos c, if_pos c]
      have hp := hc.1 c
      by_cases d : j.val + 3 ≤ N
      · have hi : idx j = j.val := by unfold idx; rw [if_neg (by omega)]
        rw [if_pos d, U_low j d, U_low j d, hi]
        rw [hi] at hp
        have := gU_white (M := M) m hp
        linarith
      · have hi : idx j = N - 2 := by have := j.isLt; unfold idx; split_ifs <;> omega
        rw [if_neg d, U_high j d, U_high j d]
        rw [hi] at hp
        have := gU_white (M := M) m hp
        rw [e1, e2, top] at this
        linarith
    · rw [if_neg c, if_neg c]
  let g : ℤ → ℝ := fun t => if (t + κ) % 2 = 0 then gU M κ (m+1) t else gU M κ m t
  have nbw := fun j => nb_eval hN (v := w) (g := g) (fun k hk => by
      have hc := white_iff hN χ k
      have hi : idx k = k.val := by unfold idx; rw [if_neg (by omega)]
      rw [hi] at hc
      rw [w1, U_low k hk]; simp only [g]
      by_cases c : χ.colour k = false
      · rw [if_pos c, if_pos (hc.1 c)]
      · rw [if_neg c, if_neg (fun h => c (hc.2 h))])
    (by
      have hc1 := white_iff hN χ ⟨N-2, by omega⟩
      have hc2 := white_iff hN χ ⟨N-1, by omega⟩
      have i1 : idx (⟨N-2, by omega⟩ : Fin N) = N-2 := by unfold idx; simp only; split_ifs <;> omega
      have i2 : idx (⟨N-1, by omega⟩ : Fin N) = N-2 := by unfold idx; simp only; split_ifs <;> omega
      rw [i1] at hc1; rw [i2] at hc2
      rw [w1, w1, U_high _ (by simp only; omega), U_high _ (by simp only; omega)]
      simp only [g, hc1, hc2]
      split_ifs <;> ring) (by simp only [g]; split_ifs <;> exact gU_neg_one _ _ _) j
  ext j
  rw [prod_coord, nbw, w1]
  have hc := white_iff hN χ j
  have hb := black_iff hN χ j
  by_cases c : χ.colour j = false
  · have c' : ¬ χ.colour j = true := by rw [c]; decide
    rw [if_neg c', if_pos c]
  · have c' : χ.colour j = true := by simpa using c
    rw [if_pos c', if_neg c]
    have hp := hb.1 c'
    by_cases d : j.val + 3 ≤ N
    · have hi : idx j = j.val := by unfold idx; rw [if_neg (by omega)]
      rw [if_pos d, U_low j d, U_low j d, hi]
      rw [hi] at hp
      have := gU_black (M := M) m hp
      simp only [g]
      rw [if_pos (by omega), if_pos (by omega)]
      linarith
    · have hi : idx j = N - 2 := by have := j.isLt; unfold idx; split_ifs <;> omega
      rw [if_neg d, U_high j d, U_high j d]
      rw [hi] at hp
      have := gU_black (M := M) m hp
      rw [e1, e2, top'] at this
      simp only [g]
      rw [if_pos (by omega)]
      linarith

theorem prod_E (hN : 3 ≤ N) (χ : Bicolouring cs) (b : Bool) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod b) (E N) = if χ.colour ⟨N-1, by omega⟩ = b then - E N else E N := by
  have hnb := fun j => nb_eval hN (v := E N) (g := fun _ => 0) (fun k hk => by
      rw [E_apply, if_neg (by omega), if_neg (by omega)])
    (by rw [E_apply, E_apply, if_pos (by simp only; omega), if_neg (by simp only; omega), if_pos (by simp only; omega)]; norm_num) rfl j
  have hc : χ.colour ⟨N-2, by omega⟩ = χ.colour ⟨N-1, by omega⟩ := by
    have h1 := white_iff hN χ ⟨N-2, by omega⟩
    have h2 := white_iff hN χ ⟨N-1, by omega⟩
    have i1 : idx (⟨N-2, by omega⟩ : Fin N) = N-2 := by unfold idx; simp only; split_ifs <;> omega
    have i2 : idx (⟨N-1, by omega⟩ : Fin N) = N-2 := by unfold idx; simp only; split_ifs <;> omega
    rw [i1] at h1; rw [i2, ← h1] at h2
    cases ha : χ.colour ⟨N-2, by omega⟩ <;> cases hb : χ.colour ⟨N-1, by omega⟩ <;> simp_all
  ext j
  rw [prod_coord, hnb]
  have hz : (if j.val + 3 ≤ N then ((fun _ => 0 : ℤ → ℝ) (idx j - 1) + (fun _ => 0 : ℤ → ℝ) (idx j + 1)) else (fun _ => 0 : ℤ → ℝ) (N-3)) = 0 := by
    split_ifs <;> simp
  rw [hz, add_zero]
  by_cases d : j.val + 3 ≤ N
  · have h0 : E N j = 0 := by rw [E_apply, if_neg (by omega), if_neg (by omega)]
    split_ifs <;> simp [h0]
  · have hj : χ.colour j = χ.colour ⟨N-1, by omega⟩ := by
      have := j.isLt
      by_cases e : j.val = N-1
      · congr 1; exact Fin.ext e
      · rw [← hc]; congr 1; exact Fin.ext (by simp only; omega)
    rw [hj]; split_ifs <;> simp

theorem cox_E (hN : 3 ≤ N) (χ : Bicolouring cs) :
    F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) (E N) = - E N := by
  rw [F16.Glue.geometricRepresentation_mul_apply, prod_E hN]
  cases h : χ.colour ⟨N-1, by omega⟩
  · rw [if_pos rfl, map_neg, prod_E hN, h, if_neg (by decide)]
  · rw [if_neg (by decide), prod_E hN, h, if_pos rfl]

end TYPED

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

set_option linter.unreachableTactic false

set_option linter.unusedTactic false

namespace TYPED

open F16

open scoped BigOperators

variable {N : ℕ}

theorem int_white {M κ s t : ℤ} (hk : κ = 0 ∨ κ = 1) (hs : 0 ≤ s) (hs' : s + 2 ≤ M) (ht : 0 ≤ t) (ht' : t + 1 ≤ M)
    (h : (s + κ) % 2 = 0) :
    (sw M (ax κ t + t + 1 - ax κ s) - sw M (ax κ t - ax κ s)) -
      (sw M (ax κ t + t + 1 - (ax κ s + s + 1)) - sw M (ax κ t - (ax κ s + s + 1))) = if s = t then -2 else 0 := by
  have hM : 0 < M := by omega
  obtain ⟨x, hx⟩ : ∃ x, ax κ t = x ∧ (2*x = -(t+κ+3) ∨ 2*x = -(t+κ+2)) := ⟨_, rfl, by unfold ax; omega⟩
  obtain ⟨z, hz⟩ : ∃ z, ax κ s = z ∧ 2*z = -(s+κ+2) := ⟨_, rfl, by unfold ax; omega⟩
  rw [hx.1, hz.1]
  have h1 := sw_cases (t := x + t + 1 - z) hM (by omega) (by omega)
  have h2 := sw_cases (t := x - z) hM (by omega) (by omega)
  have h3 := sw_cases (t := x + t + 1 - (z + s + 1)) hM (by omega) (by omega)
  have h4 := sw_cases (t := x - (z + s + 1)) hM (by omega) (by omega)
  split_ifs with e <;> rcases h1 with h1 | h1 | h1 | h1 | h1 <;> (try omega) <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    (try omega) <;> rcases h3 with h3 | h3 | h3 | h3 | h3 <;> (try omega) <;> rcases h4 with h4 | h4 | h4 | h4 | h4 <;> omega

theorem int_black {M κ s t : ℤ} (hk : κ = 0 ∨ κ = 1) (hs : 0 ≤ s) (hs' : s + 2 ≤ M) (ht : 0 ≤ t) (ht' : t + 1 ≤ M)
    (h : (s + κ) % 2 = 1) :
    (sw M (ax κ t + t + 1 - (ax κ s + 1)) - sw M (ax κ t - (ax κ s + 1))) -
      (sw M (ax κ t + t + 1 - (ax κ s + s + 2)) - sw M (ax κ t - (ax κ s + s + 2))) = if s = t then 2 else 0 := by
  have hM : 0 < M := by omega
  obtain ⟨x, hx⟩ : ∃ x, ax κ t = x ∧ (2*x = -(t+κ+3) ∨ 2*x = -(t+κ+2)) := ⟨_, rfl, by unfold ax; omega⟩
  obtain ⟨z, hz⟩ : ∃ z, ax κ s = z ∧ 2*z = -(s+κ+3) := ⟨_, rfl, by unfold ax; omega⟩
  rw [hx.1, hz.1]
  have h1 := sw_cases (t := x + t + 1 - (z + 1)) hM (by omega) (by omega)
  have h2 := sw_cases (t := x - (z + 1)) hM (by omega) (by omega)
  have h3 := sw_cases (t := x + t + 1 - (z + s + 2)) hM (by omega) (by omega)
  have h4 := sw_cases (t := x - (z + s + 2)) hM (by omega) (by omega)
  split_ifs with e <;> rcases h1 with h1 | h1 | h1 | h1 | h1 <;> (try omega) <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;>
    (try omega) <;> rcases h3 with h3 | h3 | h3 | h3 | h3 <;> (try omega) <;> rcases h4 with h4 | h4 | h4 | h4 | h4 <;> omega

theorem idx_low {i : Fin N} (h : i.val + 3 ≤ N) : idx i = i.val := by unfold idx; rw [if_neg (by omega)]

theorem idx_high {i : Fin N} (hN : 3 ≤ N) (h : ¬ i.val + 3 ≤ N) : idx i = N - 2 := by
  have := i.isLt; unfold idx; split_ifs <;> omega

theorem idx_bd (hN : 3 ≤ N) (i : Fin N) : 0 ≤ idx i ∧ idx i + 1 ≤ (N:ℤ) - 1 := by
  have := i.isLt; unfold idx; split_ifs <;> omega

theorem simple_apply (i j : Fin N) : (simpleRoot i) j = if i = j then 1 else 0 := by
  rw [simpleRoot, Finsupp.single_apply]

/-- the white chain nodes at the time 0 -/
theorem simple_white (hN : 3 ≤ N) {κ : ℤ} (hk : κ = 0 ∨ κ = 1) (i : Fin N) (hi : i.val + 3 ≤ N) (h : ((i.val:ℤ) + κ) % 2 = 0) :
    -simpleRoot i = U N κ (ax κ i.val) - U N κ (ax κ i.val + i.val + 1) := by
  ext j
  have hj := idx_bd hN j
  have key := int_white (M := (N:ℤ)-1) (s := i.val) (t := idx j) hk (by omega) (by omega) hj.1 hj.2 h
  rw [Finsupp.neg_apply, Finsupp.sub_apply, U_apply, U_apply, simple_apply, ← mul_sub]
  unfold gU
  rw [← sub_div, ← Int.cast_sub, key]
  by_cases e : i = j
  · subst e; rw [if_pos rfl, if_pos hi, idx_low hi, if_pos rfl]; norm_num
  · have : ¬ ((i.val:ℤ) = idx j) := by
      intro h'; unfold idx at h'; split_ifs at h' <;> first | omega | exact e (Fin.ext (by omega))
    rw [if_neg e, if_neg this]; simp

/-- the black chain nodes at the time 1 -/
theorem simple_black (hN : 3 ≤ N) {κ : ℤ} (hk : κ = 0 ∨ κ = 1) (i : Fin N) (hi : i.val + 3 ≤ N) (h : ((i.val:ℤ) + κ) % 2 = 1) :
    simpleRoot i = U N κ (ax κ i.val + 1) - U N κ (ax κ i.val + i.val + 2) := by
  ext j
  have hj := idx_bd hN j
  have key := int_black (M := (N:ℤ)-1) (s := i.val) (t := idx j) hk (by omega) (by omega) hj.1 hj.2 h
  rw [Finsupp.sub_apply, U_apply, U_apply, simple_apply, ← mul_sub]
  unfold gU
  rw [← sub_div, ← Int.cast_sub, key]
  by_cases e : i = j
  · subst e; rw [if_pos rfl, if_pos hi, idx_low hi, if_pos rfl]; norm_num
  · have : ¬ ((i.val:ℤ) = idx j) := by
      intro h'; unfold idx at h'; split_ifs at h' <;> first | omega | exact e (Fin.ext (by omega))
    rw [if_neg e, if_neg this]; simp

theorem int_fork {M κ t : ℤ} (hM : 2 ≤ M) (hk : κ = 0 ∨ κ = 1) (ht : 0 ≤ t) (ht' : t + 1 ≤ M) (δ : ℤ) (hd : δ = 0 ∧ (M - 1 + κ) % 2 = 0 ∨ δ = 1 ∧ (M - 1 + κ) % 2 = 1) :
    sw M (ax κ t + t + 1 - (ax κ (M-1) + δ)) - sw M (ax κ t - (ax κ (M-1) + δ)) = if t = M - 1 then (if δ = 0 then -2 else 2) else 0 := by
  obtain ⟨x, hx⟩ : ∃ x, ax κ t = x ∧ (2*x = -(t+κ+3) ∨ 2*x = -(t+κ+2)) := ⟨_, rfl, by unfold ax; omega⟩
  obtain ⟨z, hz⟩ : ∃ z, ax κ (M-1) = z ∧ 2*z = -(M-1+κ+2+δ) := ⟨_, rfl, by unfold ax; omega⟩
  rw [hx.1, hz.1]
  have h1 := sw_cases (M := M) (t := x + t + 1 - (z + δ)) (by omega) (by omega) (by omega)
  have h2 := sw_cases (M := M) (t := x - (z + δ)) (by omega) (by omega) (by omega)
  split_ifs with e e' <;> rcases h1 with h1 | h1 | h1 | h1 | h1 <;> (try omega) <;> rcases h2 with h2 | h2 | h2 | h2 | h2 <;> omega

theorem simple_fork (hN : 3 ≤ N) {κ : ℤ} (hk : κ = 0 ∨ κ = 1) (i : Fin N) (hi : ¬ i.val + 3 ≤ N) :
    (((N:ℤ) - 2 + κ) % 2 = 0 → -simpleRoot i = U N κ (ax κ (N-2)) + (if i.val + 2 = N then (1:ℝ) else -1) • E N) ∧
    (((N:ℤ) - 2 + κ) % 2 = 1 → simpleRoot i = U N κ (ax κ (N-2) + 1) + (if i.val + 2 = N then (-1:ℝ) else 1) • E N) := by
  have hiN := i.isLt
  have main : ∀ (δ : ℤ), (δ = 0 ∧ ((N:ℤ) - 1 - 1 + κ) % 2 = 0 ∨ δ = 1 ∧ ((N:ℤ) - 1 - 1 + κ) % 2 = 1) → ∀ j : Fin N,
      U N κ (ax κ (N-2) + δ) j = if j.val + 3 ≤ N then 0 else (if δ = 0 then -(1/2) else 1/2) := by
    intro δ hd j
    have hj := idx_bd hN j
    have key := int_fork (M := (N:ℤ)-1) (t := idx j) (by omega) hk hj.1 hj.2 δ hd
    rw [show (N:ℤ) - 1 - 1 = N - 2 by ring] at key
    rw [U_apply]; unfold gU
    rw [key]
    by_cases c : j.val + 3 ≤ N
    · rw [if_pos c, if_pos c, idx_low c, if_neg (by omega)]; simp
    · rw [if_neg c, if_neg c, idx_high hN c, if_pos rfl]; split_ifs <;> norm_num
  constructor
  · intro h
    ext j
    have hjN := j.isLt
    have := main 0 (Or.inl ⟨rfl, by omega⟩) j
    rw [add_zero, if_pos rfl] at this
    rw [Finsupp.neg_apply, Finsupp.add_apply, Finsupp.smul_apply, this, simple_apply, E_apply, smul_eq_mul]
    by_cases c : j.val + 3 ≤ N
    · rw [if_pos c, if_neg (by rintro rfl; exact hi c), if_neg (show ¬ j.val + 2 = N by omega), if_neg (show ¬ j.val + 1 = N by omega)]; simp
    · rw [if_neg c]
      by_cases e : i = j
      · subst e; rw [if_pos rfl]; split_ifs <;> first | omega | norm_num
      · have : i.val ≠ j.val := fun h => e (Fin.ext h)
        rw [if_neg e]; split_ifs <;> first | omega | norm_num
  · intro h
    ext j
    have hjN := j.isLt
    have := main 1 (Or.inr ⟨rfl, by omega⟩) j
    rw [if_neg one_ne_zero] at this
    rw [Finsupp.add_apply, Finsupp.smul_apply, this, simple_apply, E_apply, smul_eq_mul]
    by_cases c : j.val + 3 ≤ N
    · rw [if_pos c, if_neg (by rintro rfl; exact hi c), if_neg (show ¬ j.val + 2 = N by omega), if_neg (show ¬ j.val + 1 = N by omega)]; simp
    · rw [if_neg c]
      by_cases e : i = j
      · subst e; rw [if_pos rfl]; split_ifs <;> first | omega | norm_num
      · have : i.val ≠ j.val := fun h => e (Fin.ext h)
        rw [if_neg e]; split_ifs <;> first | omega | norm_num

section Cox

variable {W : Type} [Group W] {cs : CoxeterSystem (coxD N) W}

theorem pow_U (hN : 3 ≤ N) (χ : Bicolouring cs) (k : ℕ) (m : ℤ) :
    F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)^k) (U N (kap χ) m) = U N (kap χ) (m+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply, ih, cox_U hN]; congr 1; push_cast; ring

theorem pow_E (hN : 3 ≤ N) (χ : Bicolouring cs) (k : ℕ) :
    F16.CoxeterSystem.geometricRepresentation cs ((χ.prod true * χ.prod false)^k) (E N) = ((-1:ℝ)^k) • E N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', F16.Glue.geometricRepresentation_mul_apply, ih, map_smul, cox_E hN, pow_succ, smul_neg, mul_neg_one, neg_smul]

/-- each simple root, up to sign, is a lift -/
theorem simple_form (hN : 3 ≤ N) (χ : Bicolouring cs) (i : Fin N) : ∃ (σ : ℝ) (m m' : ℤ) (e : ℝ), simpleRoot i = σ • (U N (kap χ) m - U N (kap χ) m') ∨
    simpleRoot i = σ • (U N (kap χ) m + e • E N) := by
  by_cases hi : i.val + 3 ≤ N
  · have hc : ((i.val:ℤ) + kap χ) % 2 = 0 ∨ ((i.val:ℤ) + kap χ) % 2 = 1 := by omega
    rcases hc with h | h
    · exact ⟨-1, _, _, 0, Or.inl (by rw [← simple_white hN (kap_01 χ) i hi h]; simp)⟩
    · exact ⟨1, _, _, 0, Or.inl (by rw [← simple_black hN (kap_01 χ) i hi h]; simp)⟩
  · have hc : ((N:ℤ) - 2 + kap χ) % 2 = 0 ∨ ((N:ℤ) - 2 + kap χ) % 2 = 1 := by omega
    rcases hc with h | h
    · exact ⟨-1, _, 0, _, Or.inr (by rw [← (simple_fork hN (kap_01 χ) i hi).1 h]; simp)⟩
    · exact ⟨1, _, 0, _, Or.inr (by rw [← (simple_fork hN (kap_01 χ) i hi).2 h]; simp)⟩

theorem U_two (hN : 3 ≤ N) (κ m : ℤ) : U N κ (m + 2*(N-1)) = U N κ m := by
  rw [show m + 2*((N:ℤ)-1) = m + (N-1) + (N-1) by ring, U_add hN, U_add hN, neg_neg]

/-- the order of the Coxeter element of D_N is 2N - 2 -/
theorem order_D (hN : 3 ≤ N) (χ : Bicolouring cs) : χ.order = 2*N - 2 := by
  have hc : ((2*N-2 : ℕ) : ℤ) = 2*((N:ℤ)-1) := by omega
  apply Nat.dvd_antisymm
  · unfold Bicolouring.order
    apply orderOf_dvd_of_pow_eq_one
    apply F16.Glue.geometricRepresentation_injective cs
    apply LinearMap.ext
    intro v
    rw [map_one, Module.End.one_apply]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, hf, hg]
    | single i a =>
      have e : (Finsupp.single i a : Fin N →₀ ℝ) = a • simpleRoot i := by simp [simpleRoot]
      have hE : ((-1:ℝ)^(2*N-2)) = 1 := by rw [show 2*N-2 = 2*(N-1) by omega, pow_mul]; norm_num
      rw [e, map_smul]
      obtain ⟨σ, m, m', t, h | h⟩ := simple_form hN χ i
      · rw [h, map_smul, map_sub, pow_U hN, pow_U hN, hc, U_two hN, U_two hN]
      · rw [h, map_smul, map_add, map_smul, pow_U hN, pow_E hN, hc, U_two hN, hE, one_smul]
  · set k := χ.order with hk
    have hp : (χ.prod true * χ.prod false)^k = 1 := pow_orderOf_eq_one _
    have h1 : ∀ m, U N (kap χ) (m+k) = U N (kap χ) m := by
      intro m; rw [← pow_U hN χ k m, hp, map_one, Module.End.one_apply]
    have hM : (0:ℤ) < (N:ℤ)-1 := by omega
    have h2 : ∀ t : ℤ, sw ((N:ℤ)-1) (t - k) = sw ((N:ℤ)-1) t := by
      intro t
      set z := ax (kap χ) ((N:ℤ)-2) with hz
      have h3 := DFunLike.congr_fun (h1 (z - t)) (⟨N-1, by omega⟩ : Fin N)
      rw [U_high _ (by simp only; omega), U_high _ (by simp only; omega)] at h3
      unfold gU at h3
      rw [← hz] at h3
      have a1 := sw_add hM (t - k)
      have a2 := sw_add hM t
      rw [show z + ((N:ℤ)-2) + 1 - (z - t + k) = t - k + (N-1) by ring, show z - (z - t + k) = t - k by ring,
        show z + ((N:ℤ)-2) + 1 - (z - t) = t + (N-1) by ring, show z - (z - t) = t by ring, a1, a2] at h3
      push_cast at h3
      have h4 : (sw ((N:ℤ)-1) (t - k) : ℝ) = sw ((N:ℤ)-1) t := by linarith
      exact_mod_cast h4
    have hd : (2*((N:ℤ)-1)) ∣ (k:ℤ) := by
      obtain ⟨r, q, e, r0, r1⟩ := sw_res hM (k:ℤ)
      have b1 := h2 k; have b2 := h2 (k-1)
      rw [show (k:ℤ) - k = 0 by ring, sw_of r q e r0 r1, sw_of 0 0 (by ring) le_rfl (by omega), if_pos (by omega)] at b1
      have hr : r < (N:ℤ)-1 := by by_contra hh; rw [if_neg hh] at b1; norm_num at b1
      by_cases r2 : r = 0
      · exact ⟨q, by rw [e, r2]; ring⟩
      · exfalso
        rw [show (k:ℤ) - 1 - k = -1 by ring, sw_of (t := (k:ℤ) - 1) (r-1) q (by rw [e]; ring) (by omega) (by omega), if_pos (by omega),
          sw_of (t := -1) (2*((N:ℤ)-1)-1) (-1) (by ring) (by omega) (by omega), if_neg (by omega)] at b2
        norm_num at b2
    rw [← hc] at hd
    exact_mod_cast hd

theorem irrD (hN : 3 ≤ N) : F16.IsIrreducible (coxD N) := by
  have adjG : ∀ (i j : Fin N), adj N i j → (F16.coxeterGraph (coxD N)).Adj i j := by
    intro i j h
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨adj_ne h, Or.inl (by rw [coxD_apply, if_neg (adj_ne h), if_pos h]; decide)⟩
  have reach : ∀ (k : ℕ) (hk : k + 1 < N), (F16.coxeterGraph (coxD N)).Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (adjG ⟨k, by omega⟩ ⟨k+1, by omega⟩ (Or.inl ⟨Or.inl rfl, by simp only; omega, by simp only; omega⟩)).reachable
  refine ⟨⟨⟨0, by omega⟩⟩, (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨⟨0, by omega⟩, fun i => ?_⟩⟩
  by_cases h : i.val + 1 < N
  · exact reach i.val h
  · have := i.isLt
    exact (reach (N-3) (by omega)).trans (adjG ⟨N-3, by omega⟩ i (Or.inr (Or.inl ⟨by simp only; omega, by omega⟩))).reachable

end Cox

end TYPED

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

set_option linter.unreachableTactic false

set_option linter.unusedTactic false

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false

set_option linter.unusedSectionVars false

set_option maxHeartbeats 1600000

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

set_option linter.deprecated false
