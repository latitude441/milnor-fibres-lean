/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AuditExtra.Sanity
public import MilnorFibres.ShortProofs.EvenLevelsTheorem

@[expose] public section

/-!
# More boundary examples for the definitions under Theorems 1.1 and 1.2

Written on 29 December 2026 by an AI system, for the definitions of `AuditExtra/Challenge.lean` that
`AuditExtra/Sanity.lean` does not test. The model is the group of order two on a line: `h = 2`, `D = 2m + 2`, the places are the pairs
`(t, ())` with `t` even, two different labels are never compatible, and so an `m`-cluster is one label.
-/


noncomputable section

namespace MilnorFibres.Sanity

open MvPolynomial MilnorFibres.Challenge

section line2

/-- An element of the group acts on the line by `1` or `-1`. -/
theorem rho_line (w : M1.Group) (y : Unit → ℝ) : (S1.ρ w).mulVec y = y ∨ (S1.ρ w).mulVec y = -y := by
  obtain rfl | rfl := mem_two w
  · left; simp
  · right; rw [rho_simple]; simp [Matrix.neg_mulVec]

theorem ip_line (x y : Unit → ℝ) : ip M1 x y = 2 * (x () * y ()) := by
  simp [ip, gram, M1]; ring

theorem weight_line : weight M1 () = fun _ => 1 / 2 := by
  have h : gram M1 = Matrix.diagonal fun _ => (2 : ℝ) := by
    ext i j; simp [gram, M1, Matrix.diagonal_apply]
  have h2 : (gram M1)⁻¹ = Matrix.diagonal fun _ => (1 / 2 : ℝ) := by
    rw [h]; exact Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal]; norm_num)
  funext j
  rw [weight, h2]; simp [Matrix.diagonal_apply]

/-- The places of the line are the even times. -/
theorem place_line (t : ℤ) : S1.IsPlace (t, ()) ↔ Even t := by
  have : S1.IsPlace (t, ()) ↔ (0 : ZMod 2) = (t : ZMod 2) := Iff.rfl
  rw [this, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]; rfl
example : S1.IsPlace (0, ()) ∧ ¬ S1.IsPlace (1, ()) := ⟨(place_line 0).2 (by simp), fun h => absurd ((place_line 1).1 h) (by decide)⟩

/-- `d_x = ±α` and `l_x = ±ω`. -/
theorem d_line (x : ℤ × Unit) : S1.d x () = 1 ∨ S1.d x () = -1 := by
  obtain h | h := rho_line (S1.F x.1) (Challenge.simpleRoot x.2) <;> rw [Setting.d, h] <;> simp [Challenge.simpleRoot]
theorem l_line (x : ℤ × Unit) : S1.l x () = 1 / 2 ∨ S1.l x () = -(1 / 2) := by
  obtain h | h := rho_line (S1.F x.1) (weight M1 x.2) <;> rw [Setting.l, h, weight_line] <;> simp
example : S1.d (0, ()) = Challenge.simpleRoot () := by simp [Setting.d, Setting.F]
example : S1.l (0, ()) = fun _ => 1 / 2 := by simp [Setting.l, Setting.F, weight_line]

theorem pairing_line (x y : ℤ × Unit) : ip M1 (S1.d y) (S1.l x) ≠ 0 := by
  rw [ip_line]
  obtain a | a := d_line y <;> obtain b | b := l_line x <;> rw [a, b] <;> norm_num

theorem shift_line (m : ℕ) (x : ℤ × Unit) : S1.shift m x = (x.1 + (2 * m + 2), ()) := by
  simp only [Setting.shift, Setting.turn, h_line]; ext <;> simp; ring

theorem label_line (m : ℕ) (t k : ℤ) : (t + k * (2 * m + 2), ()) ∈ S1.label m (t, ()) := by
  have step : ∀ k : ℤ, Relation.EqvGen (fun a b => b = S1.shift m a) (t + k * (2 * m + 2), ()) (t + (k + 1) * (2 * m + 2), ()) := fun k =>
    .rel _ _ (by rw [shift_line]; ext <;> simp; ring)
  induction k using Int.induction_on with
  | zero => rw [zero_mul, add_zero]; exact .refl _
  | succ k ih => exact ih.trans _ _ _ (step k)
  | pred k ih =>
    have := step (-(k : ℤ) - 1)
    rw [sub_add_cancel] at this
    exact ih.trans _ _ _ (this.symm _ _)

/-- Two labels with lifts in one window are not compatible on the line. -/
theorem not_compatible (m : ℕ) {a b : Set (ℤ × Unit)} {x y : ℤ × Unit} (hx : x ∈ a) (hy : y ∈ b) (h0 : 0 ≤ x.1 - y.1)
    (h1 : x.1 - y.1 ≤ (S1.D m : ℤ) - 1) : ¬ S1.Compatible m a b := fun h => pairing_line x y (h x hx y hy h0 h1)

/-- The empty set is compatible with all; it is no label. -/
example (m : ℕ) (b) : S1.Compatible m ∅ b := fun _ h => h.elim
example (m : ℕ) : ¬ S1.IsLabel m ∅ := fun ⟨x, _, h⟩ => by
  have : x ∈ S1.label m x := .refl _
  rw [← h] at this; exact this

/-- One label is an `m`-cluster on the line, and the empty set is not one. -/
theorem cluster_line (m : ℕ) : S1.IsCluster m {S1.label m (0, ())} := by
  refine ⟨⟨fun a ha => ⟨(0, ()), (place_line 0).2 (by simp), ha⟩, Set.pairwise_singleton _ _⟩, fun C hC hle b hb => ?_⟩
  by_contra hne
  obtain ⟨⟨t, ⟨⟩⟩, -, rfl⟩ := hC.1 b hb
  have hp : (0 : ℤ) < 2 * m + 2 := by positivity
  have hx : (t % (2 * m + 2), ()) ∈ S1.label m (t, ()) := by
    have := label_line m t (-(t / (2 * m + 2)))
    rwa [show t + -(t / (2 * m + 2)) * (2 * (m : ℤ) + 2) = t % (2 * m + 2) by rw [Int.emod_def]; ring] at this
  refine not_compatible m hx (show ((0 : ℤ), ()) ∈ S1.label m (0, ()) from .refl _) ?_ ?_ (hC.2 hb (hle rfl) hne)
  · simpa using Int.emod_nonneg t hp.ne'
  · have := Int.emod_lt_of_pos t hp
    rw [D_line]; push_cast; omega
example (m : ℕ) : ¬ S1.IsCluster m ∅ := fun h => by
  have := h.2 (cluster_line m).1 (Set.empty_subset _) rfl
  exact this

/-- The facet of this cluster is the vertex `[0; ω]`, and the realization has a point there. -/
theorem facet_line (m : ℕ) : S1.cls m (0, ()) (S1.l (0, ())) ∈ S1.facet m {S1.label m (0, ())} 1 :=
  ⟨_, rfl, (0, ()), .refl _, le_rfl, by rw [D_line]; push_cast; omega, by simp⟩
example (m : ℕ) : S1.IsFacet m (S1.facet m {S1.label m (0, ())} 1) := ⟨_, _, cluster_line m, rfl⟩
example (m : ℕ) : S1.IsVertex m (S1.cls m (0, ()) (S1.l (0, ()))) := ⟨(0, ()), 1, (place_line 0).2 (by simp), by simp⟩
example (m : ℕ) : ¬ S1.IsVertex m ∅ := fun ⟨x, w, _, h⟩ => by
  have : (x, (S1.ρ w).mulVec (S1.l x)) ∈ S1.cls m x ((S1.ρ w).mulVec (S1.l x)) := .refl _
  rw [← h] at this; exact this

/-- The longest element of the group of order two is `s`, and `w_0 α = -α_*`. -/
theorem longest_line : longest cs1 = cs1.simple () := by
  have hs : ∀ u, cs1.length u ≤ cs1.length (cs1.simple ()) := fun u => by
    obtain rfl | rfl := mem_two u <;> simp
  have h : ∀ u, cs1.length u ≤ cs1.length (longest cs1) := Classical.epsilon_spec (p := fun w => ∀ u, cs1.length u ≤ cs1.length w) ⟨_, hs⟩
  obtain e | e := mem_two (longest cs1)
  · have := h (cs1.simple ()); rw [e, cs1.length_simple, cs1.length_one] at this; omega
  · exact e
example : (S1.ρ (longest cs1)).mulVec (Challenge.simpleRoot ()) = -Challenge.simpleRoot (S1.star ()) := by
  rw [longest_line, rho_simple]; simp [Matrix.neg_mulVec]

/-- The iterates of the rotation on the line: `R` lowers the time by `h = 2` and changes the sign. -/
theorem R_line (k : ℕ) (v : Set ((ℤ × Unit) × (Unit → ℝ))) : S1.R^[k] v = (fun p : (ℤ × Unit) × (Unit → ℝ) => ((p.1.1 - 2 * (k : ℤ), ()), (-1 : ℝ) ^ k • p.2)) '' v := by
  induction k with
  | zero => ext p; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Setting.R, Set.image_image]
    refine congrArg (fun f => f '' v) (funext fun p => ?_)
    ext <;> simp [Setting.turn, h_line, pow_succ] <;> ring

theorem actV_actV (S : Setting cs1) (w : M1.Group) (v : Set ((ℤ × Unit) × (Unit → ℝ))) : S.R (S.actV w v) = S.actV w (S.R v) := by
  simp only [Setting.R, Setting.actV, Set.image_image, Matrix.mulVec_neg]

/-- `R^D = 1` on the vertices of the line, and `R` commutes with the group. -/
theorem rotation_line (m : ℕ) : S1.RotationActs m := by
  rintro v ⟨x, w, -, rfl⟩
  refine ⟨?_, fun w => actV_actV S1 w _⟩
  set y := (S1.ρ w).mulVec (S1.l x)
  have two : ∀ p : (ℤ × Unit) × (Unit → ℝ), Relation.EqvGen (fun a b => b = (S1.shift m a.1, (-1 : ℝ) ^ m • a.2)) p
      ((p.1.1 + 2 * (2 * m + 2), ()), p.2) := fun p => by
    refine Relation.EqvGen.trans p (S1.shift m p.1, (-1 : ℝ) ^ m • p.2) _ (.rel _ _ rfl) (.rel _ _ ?_)
    rw [shift_line, shift_line, smul_smul, ← mul_pow]; ext <;> simp; ring
  rw [R_line]
  have e : (fun p : (ℤ × Unit) × (Unit → ℝ) => ((p.1.1 - 2 * ((S1.D m : ℕ) : ℤ), ()), (-1 : ℝ) ^ S1.D m • p.2)) =
      fun p : (ℤ × Unit) × (Unit → ℝ) => ((p.1.1 - 2 * (2 * (m : ℤ) + 2), ()), p.2) := by
    funext p; rw [D_line, Even.neg_one_pow ⟨m + 1, by ring⟩, one_smul]; push_cast; rfl
  rw [e]
  ext p
  constructor
  · rintro ⟨p, hp, rfl⟩
    have := two ((p.1.1 - 2 * (2 * m + 2), ()), p.2)
    simp only [sub_add_cancel] at this
    exact hp.trans _ _ _ (this.symm _ _)
  · intro hp
    exact ⟨_, hp.trans _ _ _ (two p), by ext <;> simp⟩

/-- `S_1² = 1`, `S_1 R S_1 R = 1` on the line. -/
example (m : ℕ) : S1.DihedralActs m := by
  refine ⟨rotation_line m, fun v _ => ⟨?_, ?_, fun w => ?_⟩⟩
  · simp [S₁, Set.image_image]
  · simp only [S₁, Setting.R, Set.image_image]
    convert Set.image_id v using 2
    ext p <;> simp [Setting.turn, h_line]
  · simp only [S₁, Setting.actV, Set.image_image]

/-- `e^(2πi/D)` is `-1` for `D = 2`, and its power `D` is `1`. -/
example : S1.rootD 0 = -1 := by
  rw [Setting.rootD, D_line, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
example (m : ℕ) : S1.rootD m ^ S1.D m = 1 := by
  rw [Setting.rootD, ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by rw [D_line]; omega)), Complex.exp_two_pi_mul_I]

/-- The neutral element acts as the identity on both sides, and complex conjugation takes `i` to `-i`. -/
example (b) : S1.onComplex (1, 0) b = b := by
  have : (fun v => S1.R^[((1, 0) : M1.Group × ℕ).2] (S1.actV ((1, 0) : M1.Group × ℕ).1 v)) = id := by funext v; simp [Setting.actV]
  rw [Setting.onComplex, this]; ext v; simp [push]
example (b) : S1.onComplexDih (1, 0, false) b = b := by
  have : (fun v => if ((1, 0, false) : M1.Group × ℕ × Bool).2.2 then S₁ (S1.R^[0] (S1.actV 1 v)) else S1.R^[0] (S1.actV 1 v)) = id := by
    funext v; simp [Setting.actV]
  rw [Setting.onComplexDih]; exact (congrArg (fun φ => push φ b) this).trans (by ext v; simp [push])
example (z : ℂ) (x) : S1.onSpace z (cs1.simple (), 1) x = -(z • x) := by
  rw [Setting.onSpace, Setting.act, rho_simple]; ext i; simp [Matrix.mulVec, dotProduct]
example (m : ℕ) : S1.onSpaceDih m (1, 0, true) (fun _ => Complex.I) = fun _ => -Complex.I := by
  ext i; simp [Setting.onSpaceDih, Setting.act, Matrix.mulVec, dotProduct]

/-- The value of the identity map, and `⟨q, q⟩ = 2 x²` for it: `⟨α, α⟩ = 2`. -/
example (x : Unit → ℂ) : value (fun i => (X i : MvPolynomial Unit ℂ)) x = x := by ext i; simp [value]
example (x : Unit → ℂ) : eval x (S1.square fun i => X i) = 2 * x () ^ 2 := by
  simp [Setting.square, gram, M1]; ring

/-- Theorem 1.2 has content for the group of order two at the level `2`. -/
example (h : Theorem_1_2) : ∃ q, S1.IsGoodForm 2 (S1.square q) :=
  let ⟨q, _, _, _, _, h5, _⟩ := h Unit M1.Group M1 cs1 S1 2 le_rfl even_two; ⟨q, h5⟩

/-- A triangle has no two-colouring, so the clause in brackets says that no finite group has a triangle as its diagram. -/
example (h : Theorem_1_1_colouring) (W : Type) [Group W] [Finite W] (M : CoxeterMatrix (Fin 3)) (cs : CoxeterSystem M W)
    (a : M 0 1 = 3) (b : M 1 2 = 3) (c : M 0 2 = 3) : False := by
  have ha : (diagram M).Adj 0 1 := by simp [diagram, a]
  have hb : (diagram M).Adj 1 2 := by simp [diagram, b]
  have hc : (diagram M).Adj 0 2 := by simp [diagram, c]
  have conn : (diagram M).Connected := by
    refine { preconnected := fun i j => ?_, nonempty := ⟨0⟩ }
    have r : ∀ i, (diagram M).Reachable 0 i := fun i => by
      fin_cases i
      · exact .rfl
      · exact ha.reachable
      · exact hc.reachable
    exact (r i).symm.trans (r j)
  obtain ⟨f, hf⟩ := h (Fin 3) W M cs conn
  have h1 := hf _ _ ha
  have h2 := hf _ _ hb
  have h3 := hf _ _ hc
  revert h1 h2 h3
  generalize f 0 = x; generalize f 1 = y; generalize f 2 = z
  revert x y z; decide

end line2

end MilnorFibres.Sanity

namespace MilnorFibres.SanityLibrary

open MvPolynomial F16 FUSS

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- A vertex is a triple: a root, a colour and a point. -/
example (a y : B →₀ ℝ) (k : ℕ) : (⟨a, k, y⟩ : FussVtx B).root = a ∧ (⟨a, k, y⟩ : FussVtx B).pt = y := ⟨rfl, rfl⟩

/-- For the identity map the points with a real value are the real points. -/
example : ¬ MilnorFibres.EvenLevels.RealAt (fun i : Unit => (X i : MvPolynomial Unit ℂ)) (fun _ => Complex.I) := fun h => by
  have := h (); simp at this
example (v : B → ℝ) : MilnorFibres.EvenLevels.RealAt (fun i => (X i : MvPolynomial B ℂ)) (fun i => (v i : ℂ)) := fun i => by simp

/-- The map `0` does not have the properties of Theorem 1.2: it is zero at each point. -/
example [Nonempty B] (χ : Bicolouring cs) (m : ℕ) : ¬ MilnorFibres.EvenLevels.Properties cs χ m 0 := fun h => by
  have := (h.2.2.2.1 1).1 (by simp)
  exact one_ne_zero (congrFun this (Classical.arbitrary B))

end MilnorFibres.SanityLibrary
