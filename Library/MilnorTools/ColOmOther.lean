/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.LColFalse

@[expose] public section

/-!
# The complex by places (Section 2.2, for Theorem 2.1)

SOURCE. The paper on parking complexes and Milnor fibres of reflection groups, Section 2.2 and Theorem 2.1. The paper describes the vertices of `Δ` by places: a place `x = (t, i)` has a time `t` and a node `i`, `d_x = F_t α_i`, `l_x = F_t ω_i`, and `[x; y]` is the vertex of the place `x` and the point `y` of the orbit of `l_x`.

HAND PROOF of `unitProof_FUSSPL`. Write `γ = c_K c_J` and `ζ = e^(πi/D)`, `D = mh + 2`.
1. Vectors. `F_(t+2) = γ F_t`, so `l_(t+2,i) = γ l_x`. For a place `(t, i)` the factor `c_t` contains `s_i` and the factor `c_(t+1)` fixes `ω_i`, so `l_x - γ l_x = F_t (ω_i - c_t ω_i) = F_t α_i = d_x`. As `F_h α_i = -α_(i*)`, the shift `x[1] = (t + h, i*)` changes the signs of `d_x` and `l_x`. The shift `sh` by `mh + 2` is `m` steps `[1]` and one factor `γ`, so it multiplies both vectors by `(-1)^m γ`.
2. Pairing. By step 1, `⟨d_y, γ l_x⟩ = ⟨l_y, γ l_x⟩ - ⟨l_y, l_x⟩ = -⟨d_x, l_y⟩`.
3. Vertices. In the complex a vertex is a coloured root with a point. Each coloured root has a position in `[0, mh + 1]`, and this gives a bijection from the coloured roots onto the places with a time in this window. The vector `ρ_1` of the vertex is `ζ^(m t)` times its point. This vector does not change when `x` goes to its shift and `y` to `(-1)^m y`, because `ζ^(mD) = (-1)^m`. Each place has a shift in the window, so `V x y` is the vertex with the vector `ρ_1 = ζ^(m t_x) y`. A vertex is determined by this vector. Two places give the same vertex if and only if one is a shift of the other and the points correspond.
4. Labels and symmetries. The coloured root of a place in the window is read from its position; this is the table for `t = 0`, `(k-1)h < t ≤ kh` and `t = mh + 1`. For the action of `W`, the rotation and the reflection compare the vectors `ρ_1` of the two sides.
5. Faces. For the window that starts at `0` the condition on the places is the definition of the complex, read by the positions. When the window moves by one, the places with the first time go to their shifts. By step 2 the products that must be `0` stay `0`. So the description holds for each start `s`.
6. In a window two places of one compatible set give different vertices, because their times differ by less than `mh + 2`. The points of the vertices of a face are linearly independent, and each `l_x` is one of these points up to the sign.

FIDELITY STATEMENT. `UNIT_FUSSPL` is for each finite irreducible `W`, each two-colouring and each `m ≥ 1`. `st` is `i ↦ i*`, `V x y` is `[x; y]`, `up` is `x[1]`, `shk` the power of the shift, `sgv k` the sign `(-1)^k`, `Cmp χ m s C` a compatible set of places in the window `[s, s + mh + 1]`, `cpfL` the complex `Δ`, `ray χ m false v` and `ray χ m true v` are `ρ_1(v)` and `ρ_2(v)`, `rotL` is the multiplication by `e^(iθ)`. `fuR`, `fuS` are the rotation and the reflection of the complex of coloured roots; `fuR` multiplies the vectors by `ζ^(-2)`, so it is the inverse of the printed `R`.
Differences: the roots have length `1` and not `√2`, which changes the `l_x` by one common positive factor. The theorem does not say that the vectors span a complete fan. That is `MilnorFibres.Fan.fan`, which is the printed Theorem 2.1. Here are the description of `Δ` by places, the vectors `ρ_1`, `ρ_2` and the formula `[(t,i); y] ↦ [(-t,i); y]` for `S_1`.
-/

namespace FUSSPL

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).
In closed form `F_t = γ^⌊t/2⌋` for even `t` and `γ^⌊t/2⌋ c_K` for odd `t`, `γ = c_K c_J`. -/
noncomputable def Fw [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (t : ℤ) : W :=
  (χ.prod false * χ.prod true) ^ (t / 2) * if t % 2 = 0 then 1 else χ.prod false

/-- A PLACE `(t, i)`: a time `t ∈ ℤ` and a node `i`, in `K` for even `t` and in `J` for odd `t`. -/
def IsPl {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : ℤ × B) : Prop := χ.colour x.2 = decide (x.1 % 2 = 1)

/-- `d_x = F_t α_i`. -/
noncomputable def dv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : ℤ × B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (Fw χ x.1) (simpleRoot x.2)

/-- `l_x = F_t ω_i`, `ω_i` the fundamental weight. -/
noncomputable def lv [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : ℤ × B) : B →₀ ℝ :=
  F16.CoxeterSystem.geometricRepresentation cs (Fw χ x.1) (TWM.fundW M x.2)

open Classical in
/-- `(-1)^n y`. -/
noncomputable def sgv (n : ℤ) (y : B →₀ ℝ) : B →₀ ℝ := if Even n then y else -y

/-- `x[1] = (t + h, i*)`; `st` is `i ↦ i*`. -/
noncomputable def up [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (x : ℤ × B) : ℤ × B := (x.1 + χ.order, st x.2)

open Classical in
/-- `sh_m^k (t, i) = (t + k(mh + 2), i with mk stars)`. -/
noncomputable def shk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (k : ℤ) (x : ℤ × B) : ℤ × B :=
  (x.1 + k * ((m : ℤ) * χ.order + 2), if Even ((m : ℤ) * k) then x.2 else st x.2)

/-- An `m`-COMPATIBLE set of places in the window `[s, s + mh + 1]`: for two different places `x`, `y` of the set with `t_x ≤ t_y`, `⟨d_x, l_y⟩ = 0`. -/
def Cmp [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (s : ℤ) (C : Finset (ℤ × B)) : Prop :=
  (∀ x ∈ C, IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + (m : ℤ) * χ.order + 1) ∧
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → F16.CoxeterMatrix.geometricForm M (dv χ x) (lv χ y) = 0

end Defs

open Classical in
def UNIT_FUSSPL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∃ (st : B → B) (V : ℤ × B → (B →₀ ℝ) → FussVtx B),
      (∀ i, st (st i) = i ∧ F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
      (∀ x : ℤ × B, IsPl χ x →
        (IsPl χ (up χ st x) ∧ dv χ (up χ st x) = -dv χ x ∧ lv χ (up χ st x) = -lv χ x) ∧
        (dv χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (dv χ x) ∧
          lv χ (x.1 + 2, x.2) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x) ∧
          dv χ x = lv χ x - F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x)) ∧
        (IsPl χ (shk χ st m 1 x) ∧ dv χ (shk χ st m 1 x) = sgv m (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (dv χ x)) ∧
          lv χ (shk χ st m 1 x) = sgv m (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x)))) ∧
      (∀ x y : ℤ × B, IsPl χ x → IsPl χ y → F16.CoxeterMatrix.geometricForm M (dv χ y)
          (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) (lv χ x)) = -F16.CoxeterMatrix.geometricForm M (dv χ x) (lv χ y)) ∧
      ((∀ x : ℤ × B, IsPl χ x → ∀ g : W, V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) ∈ verts (cpfL cs χ m) ∧
          ∀ b, ray χ m b (V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) =
            rotL B (Real.pi * ((m : ℝ) * (x.1 : ℝ) + if b then 1 else 0) / ((m : ℝ) * (χ.order : ℝ) + 2)) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x), 0)) ∧
        (∀ v ∈ verts (cpfL cs χ m), ∃ (x : ℤ × B) (g : W), IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ (m : ℤ) * χ.order + 1 ∧ v = V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) ∧
        ∀ x x' : ℤ × B, IsPl χ x → IsPl χ x' → ∀ g g' : W,
          (V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) = V x' (F16.CoxeterSystem.geometricRepresentation cs g' (lv χ x')) ↔
            ∃ k : ℤ, x' = shk χ st m k x ∧ F16.CoxeterSystem.geometricRepresentation cs g' (lv χ x') = sgv (m * k) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)))) ∧
      (∀ x : ℤ × B, IsPl χ x → ∀ g : W, ∀ y, y = F16.CoxeterSystem.geometricRepresentation cs g (lv χ x) →
        (x.1 = 0 → V x y = ⟨F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x), 1, y⟩) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ m → ((k : ℤ) - 1) * χ.order < x.1 → x.1 ≤ (k : ℤ) * χ.order →
          V x y = ⟨sgv ((k : ℤ) - 1) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x)), k, sgv ((k : ℤ) - 1) y⟩) ∧
        (x.1 = (m : ℤ) * χ.order + 1 →
          V x y = ⟨sgv ((m : ℤ) - 1) (F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) (dv χ x)), 1, sgv ((m : ℤ) - 1) y⟩)) ∧
      (∀ x : ℤ × B, IsPl χ x → ∀ g : W, ∀ y, y = F16.CoxeterSystem.geometricRepresentation cs g (lv χ x) →
        (∀ w : W, fuAct cs w (V x y) = V x (F16.CoxeterSystem.geometricRepresentation cs w y)) ∧ fuR χ m (V x y) = V (up χ st x) (-y) ∧
        (fuR χ m)^[m * χ.order + 2 - m] (fuS χ m (V x y)) = V (-x.1, x.2) y) ∧
      (∀ (s : ℤ) (f : Finset (FussVtx B)), f ∈ cpfL cs χ m ↔
        ∃ (C : Finset (ℤ × B)) (g : W), Cmp χ m s C ∧ f = C.image fun x => V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) ∧
      ∀ (s : ℤ) (C : Finset (ℤ × B)), Cmp χ m s C →
        (∀ g : W, Set.InjOn (fun x => V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x))) (C : Set (ℤ × B))) ∧ LinearIndependent ℝ (fun x : C => lv χ (x : ℤ × B))

end FUSSPL

namespace FUSSPL

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

section Coded

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- the alternating product of `n` factors that starts with the colour `d` -/
noncomputable def Fn (d : Bool) (n : ℕ) : Q.G := (gw Q (!d) n)⁻¹

theorem Fn_zero (d : Bool) : Fn Q d 0 = 1 := by unfold Fn; change (1 : Q.G)⁻¹ = 1; exact inv_one

theorem Fn_succ (d : Bool) (n : ℕ) : Fn Q d (n + 1) = Q.chi.prod d * Fn Q (!d) n := by
  unfold Fn
  change (gw Q (!(!d)) n * Q.chi.prod (!(!d)))⁻¹ = _
  rw [mul_inv_rev, prod_inv, Bool.not_not]

theorem L_smul (d : Bool) (c : ℝ) (a : Q.B →₀ ℝ) : L Q d (c • a) = c • L Q d a := by
  have key : ∀ i, bf Q (simpleRoot i) (L Q d (c • a)) = bf Q (simpleRoot i) (c • L Q d a) := by
    intro i
    rw [bf_smul, L_pair, L_pair, Finsupp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have h : L Q d (c • a) - c • L Q d a = 0 := by
    by_contra hne
    have h1 := form_pos Q hne
    rw [bf_expand, Finset.sum_eq_zero] at h1
    · exact lt_irrefl _ h1
    · intro i _
      rw [sub_eq_add_neg, bf_add, bf_neg, key]; ring
  exact sub_eq_zero.1 h

/-- the vector of a place, from its root -/
theorem L_place (n : ℕ) : ∀ (d : Bool) (i : Q.B), Q.chi.colour i = fr d n → L Q d (col Q d (grp Q (Fn Q d n) (simpleRoot i))) = grp Q (Fn Q d n) (om Q i) := by
  induction n with
  | zero =>
    intro d i hi
    have hi' : Q.chi.colour i = d := hi
    rw [Fn_zero, U09b3Aux.one_apply, U09b3Aux.one_apply, col_simple Q hi', L_neg]
    unfold om; rw [hi', L_not]
  | succ n ih =>
    intro d i hi
    have h := ih (!d) i hi
    rw [Fn_succ, grp_mul, grp_mul, ← h]
    change L Q d (col Q d (col Q d _)) = col Q d _
    rw [col_col]
    set z := grp Q (Fn Q (!d) n) (simpleRoot i)
    have h1 := L_col Q d (col Q (!d) z)
    rw [col_col, L_not] at h1
    rw [L_not, map_neg, ← h1, neg_neg]

/-- the signed root of a coded label under the half-step -/
theorem sgn_H {d : Bool} {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (h0 : x.2 ≠ 0) :
    (-1 : ℝ) ^ ((H Q m d x).2 + 1) • (H Q m d x).1 = col Q (!d) ((-1 : ℝ) ^ (x.2 + 1) • x.1) := by
  rcases lab_cases Q m hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · exact absurd rfl h0
  · rw [H_fst Q m hj h1]
    dsimp only
    rw [Nat.sub_add_cancel h1, map_smul, col_simple Q (ne_iff.1 hj), pow_succ]; module
  · rw [H_ord Q m hf h1]
    dsimp only
    rw [map_smul]

/-- the label of a place -/
theorem code_ex (n : ℕ) : n ≤ m * hh Q + 1 → ∀ (d : Bool) (i : Q.B), Q.chi.colour i = fr d n →
    ∃ x, Lab Q m d x ∧ P1MK.pos Q d x = n ∧ (-1 : ℝ) ^ (x.2 + 1) • x.1 = col Q d (grp Q (Fn Q d n) (simpleRoot i)) := by
  induction n with
  | zero =>
    intro _ d i hi
    have hi' : Q.chi.colour i = d := hi
    refine ⟨(simpleRoot i, 0), zero_lab Q m hi', (pos_zero Q m (zero_lab Q m hi')).2 rfl, ?_⟩
    rw [Fn_zero, U09b3Aux.one_apply, col_simple Q hi']; simp
  | succ n ih =>
    intro hn d i hi
    obtain ⟨y, hy, hp, he⟩ := ih (by omega) (!d) i hi
    obtain ⟨hx, hH⟩ := Hi_spec Q m hy
    set x := Hi Q m d y
    have h0 : x.2 ≠ 0 := by
      intro h0
      have h1 : H Q m d x = (x.1, m + 1) := by
        rw [← H_zero Q m d x.1]; congr 1; exact Prod.ext rfl h0
      rw [hH] at h1
      have h2 := pos_last Q m hy (by rw [h1])
      omega
    refine ⟨x, hx, ?_, ?_⟩
    · have := pos_H Q m hx h0; rw [hH, hp] at this; exact this.symm
    · have h1 := sgn_H Q m hx h0
      rw [hH, he] at h1
      have h2 := congrArg (col Q (!d)) h1
      rw [col_col, col_col] at h2
      rw [← h2, Fn_succ, grp_mul]
      exact (col_col Q d _).symm

/-- each label comes from a place -/
theorem code_sur (n : ℕ) : ∀ (d : Bool) (x : (Q.B →₀ ℝ) × ℕ), Lab Q m d x → P1MK.pos Q d x = n →
    ∃ i, Q.chi.colour i = fr d n ∧ (-1 : ℝ) ^ (x.2 + 1) • x.1 = col Q d (grp Q (Fn Q d n) (simpleRoot i)) := by
  induction n with
  | zero =>
    intro d x hx hp
    have h0 := (pos_zero Q m hx).1 hp
    rcases lab_cases Q m hx with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
    · refine ⟨i, hi, ?_⟩
      rw [Fn_zero, U09b3Aux.one_apply, col_simple Q hi]; simp
    · dsimp only at h0; omega
    · dsimp only at h0; omega
  | succ n ih =>
    intro d x hx hp
    have h0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m hx).2 h; omega
    have h1 := pos_H Q m hx h0
    obtain ⟨i, hi, he⟩ := ih (!d) _ (H_mem Q m hx) (by omega)
    refine ⟨i, hi, ?_⟩
    rw [sgn_H Q m hx h0] at he
    have h2 := congrArg (col Q (!d)) he
    rw [col_col, col_col] at h2
    rw [h2, Fn_succ, grp_mul]
    exact (col_col Q d _).symm

/-- compatibility read from the positions -/
theorem pos_rel (n : ℕ) : ∀ (d : Bool) (x y : (Q.B →₀ ℝ) × ℕ), Lab Q m d x → Lab Q m d y → x ≠ y → P1MK.pos Q d x = n → n ≤ P1MK.pos Q d y →
    (P1MK.Rel Q d x y ↔ E Q d x.1 y.1 = 0) := by
  induction n with
  | zero =>
    intro d x y hx hy hne hp _
    have h0 := (pos_zero Q m hx).1 hp
    unfold P1MK.Rel
    by_cases h1 : y.2 = 0
    · have hs : ∀ z : (Q.B →₀ ℝ) × ℕ, Lab Q m d z → z.2 = 0 → ∃ i, Q.chi.colour i = d ∧ z = (simpleRoot i, 0) := by
        intro z hz hz0
        rcases hz with ⟨_, h, _⟩ | ⟨h, i, hi, he⟩ | ⟨h, _⟩
        · omega
        · exact ⟨i, hi, Prod.ext he h⟩
        · omega
      obtain ⟨i, hi, rfl⟩ := hs x hx h0
      obtain ⟨j, hj, rfl⟩ := hs y hy h1
      have hij : i ≠ j := fun h => hne (by rw [h])
      dsimp only
      rw [E_second Q hi, E_second Q hj, simple_ne Q hij, simple_ne Q hij.symm]
      simp
    · constructor
      · exact fun h => h.1 (by omega)
      · exact fun h => ⟨fun _ => h, fun h' => by omega, fun h' => by omega⟩
  | succ n ih =>
    intro d x y hx hy hne hp hq
    have hx0 : x.2 ≠ 0 := fun h => by have := (pos_zero Q m hx).2 h; omega
    have hy0 : y.2 ≠ 0 := fun h => by have := (pos_zero Q m hy).2 h; omega
    have h1 := pos_H Q m hx hx0
    have h2 := pos_H Q m hy hy0
    rw [H_rel Q m hx hy hne, ih (!d) _ _ (H_mem Q m hx) (H_mem Q m hy) (H_ne Q m hx hy hne) (by omega) (by omega)]
    have hs : ∀ z : (Q.B →₀ ℝ) × ℕ, Lab Q m d z → z.2 ≠ 0 → (H Q m d z).1 = col Q (!d) z.1 ∨ (H Q m d z).1 = -col Q (!d) z.1 := by
      intro z hz hz0
      have h := sgn_H Q m hz hz0
      rw [map_smul] at h
      rcases neg_one_pow_eq_or ℝ ((H Q m d z).2 + 1) with e | e <;> rcases neg_one_pow_eq_or ℝ (z.2 + 1) with e' | e' <;> rw [e, e'] at h
      · left; simpa using h
      · right; simpa using h
      · right; rw [← neg_neg (H Q m d z).1]; congr 1; simpa using h
      · left; exact neg_injective (by simpa using h)
    have h3 : E Q (!d) (H Q m d x).1 (H Q m d y).1 = E Q d x.1 y.1 ∨ E Q (!d) (H Q m d x).1 (H Q m d y).1 = -E Q d x.1 y.1 := by
      rcases hs x hx hx0 with e | e <;> rcases hs y hy hy0 with e' | e' <;> rw [e, e']
      · left; rw [E_col]
      · right; rw [E_neg, E_col]
      · right; rw [neg_E, E_col]
      · left; rw [neg_E, E_neg, E_col, neg_neg]
    rcases h3 with e | e <;> rw [e]
    exact neg_eq_zero

/-- the form of two labels is the pairing of the two places, up to the sign -/
theorem E_place {d : Bool} {n n' : ℕ} {x y : (Q.B →₀ ℝ) × ℕ} {i i' : Q.B} (hi' : Q.chi.colour i' = fr d n')
    (hx : (-1 : ℝ) ^ (x.2 + 1) • x.1 = col Q d (grp Q (Fn Q d n) (simpleRoot i))) (hy : (-1 : ℝ) ^ (y.2 + 1) • y.1 = col Q d (grp Q (Fn Q d n') (simpleRoot i'))) :
    E Q d x.1 y.1 = 0 ↔ bf Q (grp Q (Fn Q d n) (simpleRoot i)) (grp Q (Fn Q d n') (om Q i')) = 0 := by
  rw [← L_place Q n' d i' hi', ← hy, L_smul, bf_smul]
  have h1 : grp Q (Fn Q d n) (simpleRoot i) = (-1 : ℝ) ^ (x.2 + 1) • col Q d x.1 := by rw [← map_smul, hx]; exact (col_col Q d _).symm
  have h2 : bf Q (col Q d x.1) (L Q d y.1) = E Q d x.1 y.1 := bf_col Q d _ _
  rw [h1, smul_bf, h2]
  have h3 : ∀ k : ℕ, ((-1 : ℝ) ^ k) ≠ 0 := fun k => pow_ne_zero _ (by norm_num)
  simp [h3]

/-- the vector of a label -/
theorem vec_place {d : Bool} {n : ℕ} {x : (Q.B →₀ ℝ) × ℕ} {i : Q.B} (hi : Q.chi.colour i = fr d n)
    (hx : (-1 : ℝ) ^ (x.2 + 1) • x.1 = col Q d (grp Q (Fn Q d n) (simpleRoot i))) :
    vec Q m d x = (if 1 ≤ x.2 ∧ x.2 ≤ m then (-1 : ℝ) ^ (x.2 + 1) else -(-1 : ℝ) ^ (x.2 + 1)) • grp Q (Fn Q d n) (om Q i) := by
  rw [← L_place Q n d i hi, ← hx, L_smul, smul_smul]
  have h3 : ((-1 : ℝ) ^ (x.2 + 1)) * (-1 : ℝ) ^ (x.2 + 1) = 1 := by rw [← mul_pow]; norm_num
  unfold vec
  split_ifs with h
  · rw [h3, one_smul]
  · rw [neg_mul, h3, neg_one_smul]

/-- `F_t` in the coded frame -/
noncomputable def FZ (t : ℤ) : Q.G := (Q.chi.prod true * Q.chi.prod false) ^ (t / 2) * if t % 2 = 0 then 1 else Q.chi.prod true

theorem FZ_even (t j : ℤ) : FZ Q (t + 2 * j) = (Q.chi.prod true * Q.chi.prod false) ^ j * FZ Q t := by
  unfold FZ
  rw [show (t + 2 * j) / 2 = j + t / 2 by omega, show (t + 2 * j) % 2 = t % 2 by omega, zpow_add, mul_assoc]

theorem FZ_succ (t : ℤ) : FZ Q (t + 1) = FZ Q t * Q.chi.prod (decide (t % 2 = 0)) := by
  unfold FZ
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) / 2 = t / 2 by omega, ite_eq_right (by omega), ite_eq_left h, decide_eq_true h, mul_one]
  · rw [show (t + 1) / 2 = t / 2 + 1 by omega, ite_eq_left (by omega), ite_eq_right (by omega), decide_eq_false (by omega), zpow_add_one, mul_one, mul_assoc]

theorem FZ_nat (n : ℕ) : FZ Q n = Fn Q true n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Fn_zero]; unfold FZ; simp
  | one => rw [Fn_succ, Fn_zero]; unfold FZ; simp
  | more n h1 _ =>
    rw [Fn_succ, Fn_succ, Bool.not_true, Bool.not_false, ← h1, show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 * 1 by push_cast; ring, FZ_even, zpow_one, mul_assoc]

theorem FZ_h (t : ℤ) : FZ Q (t + hh Q) = FZ Q t * W0 Q := by
  have hW : (W0 Q)⁻¹ = W0 Q := inv_eq_of_mul_eq_one_left (W0_two Q)
  have h0 : FZ Q (hh Q) = W0 Q := by rw [FZ_nat]; unfold Fn; rw [gw_h]; exact hW
  have h1 : FZ Q (1 + hh Q) = Q.chi.prod true * W0 Q := by
    rw [show (1 : ℤ) + (hh Q : ℤ) = ((hh Q + 1 : ℕ) : ℤ) by push_cast; ring, FZ_nat, Fn_succ]
    unfold Fn; rw [gw_h]; congr 1
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · rw [show t + (hh Q : ℤ) = (hh Q : ℤ) + 2 * (t / 2) by omega, FZ_even, h0]
    unfold FZ; rw [ite_eq_left h, mul_one]
  · rw [show t + (hh Q : ℤ) = (1 + (hh Q : ℤ)) + 2 * (t / 2) by omega, FZ_even, h1]
    unfold FZ; rw [ite_eq_right (by omega), mul_assoc]

/-- the reflections of one colour on the weights -/
theorem col_om_other {d : Bool} {i : Q.B} (hi : Q.chi.colour i ≠ d) : col Q d (om Q i) = om Q i := by
  have h : (!Q.chi.colour i) = d := by revert hi; cases Q.chi.colour i <;> cases d <;> decide
  have h1 := L_col Q d (simpleRoot i)
  have h2 : Q.chi.colour i = !d := by rw [← h, Bool.not_not]
  rw [col_simple Q h2, L_neg, L_not, neg_neg] at h1
  unfold om; rw [h]; exact h1.symm

theorem col_om_same {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : col Q d (om Q i) = om Q i - simpleRoot i := by
  set y := om Q i - col Q d (om Q i) with hy
  have h1 : ∀ k, Q.chi.colour k ≠ d → y k = 0 := fun k hk => by rw [hy, Finsupp.sub_apply, col_other Q hk, sub_self]
  have h2 : ∀ k, Q.chi.colour k = d → bf Q (simpleRoot k) y = if k = i then 1 else 0 := by
    intro k hk
    rw [hy, sub_eq_add_neg, bf_add, bf_neg, ← bf_col, col_simple Q hk, neg_bf, bf_om]
    split_ifs <;> norm_num
  have h3 : ∀ k, Q.chi.colour k = d → y k = if k = i then 1 else 0 := by
    intro k hk
    rw [← h2 k hk, bf_comm, bf_expand, Finset.sum_eq_single k]
    · rw [show bf Q (simpleRoot k) (simpleRoot k) = 1 from F16.Glue.geometricForm_simpleRoot_self k, mul_one]
    · intro j _ hj
      by_cases hjd : Q.chi.colour j = d
      · rw [show bf Q (simpleRoot j) (simpleRoot k) = 0 from geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hj (hjd.trans hk.symm), mul_zero]
      · rw [h1 j hjd, zero_mul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have h4 : y = simpleRoot i := by
    ext k
    by_cases hk : Q.chi.colour k = d
    · rw [h3 k hk]
      by_cases hki : k = i
      · rw [hki, ite_eq_left rfl, simple_self]
      · rw [ite_eq_right hki, simple_ne Q (Ne.symm hki)]
    · rw [h1 k hk, simple_ne Q (fun h => hk (by rw [← h]; exact hi))]
  rw [← h4, hy]; abel

/-- a place in the coded frame -/
def PlQ (x : ℤ × Q.B) : Prop := Q.chi.colour x.2 = decide (x.1 % 2 = 0)

noncomputable def dq (x : ℤ × Q.B) : Q.B →₀ ℝ := grp Q (FZ Q x.1) (simpleRoot x.2)

noncomputable def lq (x : ℤ × Q.B) : Q.B →₀ ℝ := grp Q (FZ Q x.1) (om Q x.2)

theorem d_gam (x : ℤ × Q.B) : dq Q (x.1 + 2, x.2) = grp Q (Q.chi.prod true * Q.chi.prod false) (dq Q x) := by
  unfold dq; rw [show x.1 + 2 = x.1 + 2 * 1 by ring, FZ_even, zpow_one, grp_mul]

theorem l_gam (x : ℤ × Q.B) : lq Q (x.1 + 2, x.2) = grp Q (Q.chi.prod true * Q.chi.prod false) (lq Q x) := by
  unfold lq; rw [show x.1 + 2 = x.1 + 2 * 1 by ring, FZ_even, zpow_one, grp_mul]

theorem d_l {x : ℤ × Q.B} (hx : PlQ Q x) : dq Q x = lq Q x - lq Q (x.1 + 2, x.2) := by
  unfold dq lq
  dsimp only
  have h1 : ∀ e, grp Q (Q.chi.prod e) (om Q x.2) = col Q e (om Q x.2) := fun _ => rfl
  rw [show x.1 + 2 = x.1 + 1 + 1 by ring, FZ_succ, FZ_succ, grp_mul, grp_mul, h1, col_om_other Q, h1, col_om_same Q hx, map_sub]
  · abel
  · rw [hx]
    rcases Int.emod_two_eq_zero_or_one x.1 with h | h
    · rw [decide_eq_true h, decide_eq_false (by omega)]; decide
    · rw [decide_eq_false (by omega), decide_eq_true (by omega)]; decide

theorem pairQ {x y : ℤ × Q.B} (hx : PlQ Q x) (hy : PlQ Q y) : bf Q (dq Q y) (lq Q (x.1 + 2, x.2)) = -bf Q (dq Q x) (lq Q y) := by
  rw [d_l Q hx, d_l Q hy, sub_eq_add_neg, sub_eq_add_neg, bf_comm Q (_ + _) (lq Q (x.1 + 2, x.2)), bf_comm Q (_ + _) (lq Q y), bf_add, bf_add, bf_neg, bf_neg, l_gam Q y, l_gam Q x,
    bf_grp, ← l_gam Q x, bf_comm Q (lq Q (x.1 + 2, x.2)), bf_comm Q (lq Q x)]
  ring

theorem par_h (t : ℤ) : decide ((t + hh Q) % 2 = 0) = fr (decide (t % 2 = 0)) (hh Q) := by
  have h := fr_true (hh Q)
  rcases Int.emod_two_eq_zero_or_one t with h1 | h1
  · rw [decide_eq_true h1, h]
    exact decide_eq_decide.2 (by omega)
  · rw [decide_eq_false (show ¬ t % 2 = 0 by omega), show false = !true from rfl, fr_not, h]
    by_cases h2 : hh Q % 2 = 0
    · rw [decide_eq_true h2, decide_eq_false (show ¬ (t + (hh Q : ℤ)) % 2 = 0 by omega)]; rfl
    · rw [decide_eq_false h2, decide_eq_true (show (t + (hh Q : ℤ)) % 2 = 0 by omega)]; rfl

theorem up_pl {x : ℤ × Q.B} (hx : PlQ Q x) : PlQ Q (x.1 + hh Q, pe Q x.2) := by
  unfold PlQ at hx ⊢; dsimp only; rw [pe_colour, hx, par_h]

theorem up_d (x : ℤ × Q.B) : dq Q (x.1 + hh Q, pe Q x.2) = -dq Q x := by
  unfold dq; dsimp only
  have h := pe_spec Q (pe Q x.2)
  rw [pe_pe, eo_apply] at h
  rw [FZ_h, grp_mul, ← h, map_neg, neg_neg]

theorem up_l (x : ℤ × Q.B) : lq Q (x.1 + hh Q, pe Q x.2) = -lq Q x := by
  unfold lq; dsimp only
  have h := eo_om Q (pe Q x.2)
  rw [pe_pe, eo_apply] at h
  rw [FZ_h, grp_mul, ← h, map_neg, neg_neg]

end Coded

end FUSSPL

namespace FUSSPL

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Sg

variable {B : Type}

theorem sgv_even {n : ℤ} (h : Even n) (y : B →₀ ℝ) : sgv n y = y := by unfold sgv; rw [ite_eq_left h]

theorem sgv_odd {n : ℤ} (h : ¬ Even n) (y : B →₀ ℝ) : sgv n y = -y := by unfold sgv; rw [ite_eq_right h]

theorem sgv_congr {n n' : ℤ} (h : Even n ↔ Even n') (y : B →₀ ℝ) : sgv n y = sgv n' y := by
  by_cases h1 : Even n
  · rw [sgv_even h1, sgv_even (h.1 h1)]
  · rw [sgv_odd h1, sgv_odd (fun h2 => h1 (h.2 h2))]

theorem sgv_add (a b : ℤ) (y : B →₀ ℝ) : sgv a (sgv b y) = sgv (a + b) y := by
  by_cases h1 : Even a <;> by_cases h2 : Even b
  · rw [sgv_even h1, sgv_even h2, sgv_even (h1.add h2)]
  · rw [sgv_even h1, sgv_odd h2, sgv_odd (by rw [Int.even_add]; tauto)]
  · rw [sgv_odd h1, sgv_even h2, sgv_odd (by rw [Int.even_add]; tauto)]
  · rw [sgv_odd h1, sgv_odd h2, sgv_even (by rw [Int.even_add]; tauto), neg_neg]

theorem sgv_sgv (a : ℤ) (y : B →₀ ℝ) : sgv a (sgv a y) = y := by rw [sgv_add]; exact sgv_even ⟨a, rfl⟩ y

theorem sgv_map (n : ℤ) (f : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) (y : B →₀ ℝ) : f (sgv n y) = sgv n (f y) := by
  unfold sgv; split_ifs; exacts [rfl, map_neg f y]

theorem sgv_pow (n : ℕ) (y : B →₀ ℝ) : (-1 : ℝ) ^ n • y = sgv n y := by
  by_cases h : Even n
  · rw [h.neg_one_pow, one_smul, sgv_even (by exact_mod_cast h)]
  · rw [(Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_smul, sgv_odd (by exact_mod_cast h)]

theorem phv_sg (H : ℕ) (n k : ℤ) (y : B →₀ ℝ) : phv H (n + ((H : ℤ) + 2) * k) (sgv k y) = phv H n y := by
  by_cases h : Even k
  · rw [sgv_even h]; obtain ⟨j, hj⟩ := h
    exact phv_mod j (by rw [hj]; ring) y
  · rw [sgv_odd h]; obtain ⟨j, hj⟩ := Int.not_even_iff_odd.1 h
    exact phv_neg j (by rw [hj]) y

end Sg

section Vert

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "Vx" => FUSS.FussVtx Q.B

local notation "NN" => ((m : ℤ) * (hh Q : ℤ) + 2)

/-- a coded label and its place -/
def PC (m : ℕ) (c : (Q.B →₀ ℝ) × ℕ) (x : ℤ × Q.B) : Prop :=
  Lab Q m true c ∧ PlQ Q x ∧ (P1MK.pos Q true c : ℤ) = x.1 ∧ (-1 : ℝ) ^ (c.2 + 1) • c.1 = col Q true (dq Q x)

theorem PC_ex {x : ℤ × Q.B} (hx : PlQ Q x) (h0 : 0 ≤ x.1) (h1 : x.1 ≤ (m : ℤ) * (hh Q : ℤ) + 1) : ∃ c, PC Q m c x := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hc : Q.chi.colour x.2 = fr true n := by rw [hx, fr_true, hn]; exact decide_eq_decide.2 (by omega)
  obtain ⟨c, hc1, hc2, hc3⟩ := code_ex Q m n (by zify; rw [← hn]; exact h1) true x.2 hc
  refine ⟨c, hc1, hx, by rw [hc2, hn], ?_⟩
  rw [hc3]; unfold dq; rw [hn]; congr 2; exact congrArg _ (FZ_nat Q n).symm

theorem PC_sur {c : (Q.B →₀ ℝ) × ℕ} (hc : Lab Q m true c) : ∃ x, PC Q m c x := by
  obtain ⟨i, hi, he⟩ := code_sur Q m _ true c hc rfl
  refine ⟨((P1MK.pos Q true c : ℤ), i), hc, ?_, rfl, ?_⟩
  · unfold PlQ; dsimp only; rw [hi, fr_true]; exact decide_eq_decide.2 (by omega)
  · rw [he]; unfold dq; dsimp only; rw [FZ_nat]

theorem PC_inj {c : (Q.B →₀ ℝ) × ℕ} {x x' : ℤ × Q.B} (h : PC Q m c x) (h' : PC Q m c x') : x = x' := by
  have h1 : x.1 = x'.1 := h.2.2.1.symm.trans h'.2.2.1
  have h2 := congrArg (col Q true) (h.2.2.2.symm.trans h'.2.2.2)
  rw [col_col, col_col] at h2
  unfold dq at h2
  rw [h1] at h2
  exact Prod.ext h1 (simple_inj Q (grp_inj Q _ h2))

/-- the sign, the phase and the position of the label of a place -/
theorem PC_tau (hm : 1 ≤ m) {c : (Q.B →₀ ℝ) × ℕ} {x : ℤ × Q.B} (h : PC Q m c x) :
    ∃ τ : ℤ, vec Q m true c = sgv τ (lq Q x) ∧ ph Q m c = m * x.1 - NN * τ ∧
      ((c.2 = 0 ∧ x.1 = 0 ∧ τ = 0 ∧ -c.1 = col Q true (dq Q x)) ∨
        (1 ≤ c.2 ∧ c.2 ≤ m ∧ τ = (c.2 : ℤ) - 1 ∧ τ * hh Q < x.1 ∧ x.1 ≤ (τ + 1) * hh Q ∧ c.1 = sgv τ (col Q true (dq Q x))) ∨
        (c.2 = m + 1 ∧ x.1 = m * hh Q + 1 ∧ τ = (m : ℤ) - 1 ∧ -c.1 = sgv τ (col Q true (dq Q x)))) := by
  obtain ⟨hc, hx, hp, he⟩ := h
  have hfr : Q.chi.colour x.2 = fr true (P1MK.pos Q true c) := by rw [hx, fr_true, ← hp]; exact decide_eq_decide.2 (by omega)
  have hF : FZ Q x.1 = Fn Q true (P1MK.pos Q true c) := by rw [← hp, FZ_nat]
  have hv := vec_place Q m (d := true) (n := P1MK.pos Q true c) (x := c) (i := x.2) hfr (by rw [he]; unfold dq; rw [hF])
  have hl : grp Q (Fn Q true (P1MK.pos Q true c)) (om Q x.2) = lq Q x := by unfold lq; rw [hF]
  rw [hl] at hv
  have hroot : c.1 = (-1 : ℝ) ^ (c.2 + 1) • col Q true (dq Q x) := by
    rw [← he, smul_smul, ← mul_pow]; norm_num
  rcases lab_cases Q m hc with ⟨i, hi, rfl⟩ | h2
  · have hx0 : x.1 = 0 := by rw [← hp, (pos_zero Q m hc).2 rfl]; rfl
    refine ⟨0, ?_, ?_, Or.inl ⟨rfl, hx0, rfl, by rw [hroot]; simp⟩⟩
    · rw [hv, ite_eq_right (by simp), sgv_even (by simp)]; simp
    · rw [ph_zero Q m ⟨i, hi, rfl⟩, hx0]; ring
  · have h1 : 1 ≤ c.2 := by rcases h2 with ⟨j, c', hj, h1, h2, rfl⟩ | ⟨b, c', hb, hf, h1, h2, rfl⟩ <;> exact h1
    have hle := lab_le Q m hc
    obtain ⟨b, k⟩ := c
    dsimp only at h1 hle hv hroot ⊢
    by_cases h3 : k = m + 1
    · subst h3
      have hx0 : x.1 = m * hh Q + 1 := by rw [← hp, pos_last Q m hc rfl]; push_cast; ring
      have hsg : ∀ y : Q.B →₀ ℝ, (-1 : ℝ) ^ (m + 1 + 1) • y = -sgv ((m : ℤ) - 1) y := by
        intro y
        rw [sgv_pow, ← sgv_odd (n := 1) (by decide) (sgv ((m : ℤ) - 1) y), sgv_add]
        exact sgv_congr (by rw [Int.even_iff, Int.even_iff]; push_cast; omega) y
      refine ⟨(m : ℤ) - 1, ?_, ?_, Or.inr (Or.inr ⟨rfl, hx0, rfl, by rw [hroot, hsg, neg_neg]⟩)⟩
      · rw [hv, ite_eq_right (by omega), neg_smul, hsg, neg_neg]
      · have hf : P1MK.Fst Q true b := by
          rcases hc with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
          · dsimp only at h; omega
          · dsimp only at h; omega
          · exact h
        rw [ph_last Q m hf, hx0]; ring
    · have hkm : k ≤ m := by omega
      have hsg : ∀ y : Q.B →₀ ℝ, (-1 : ℝ) ^ (k + 1) • y = sgv ((k : ℤ) - 1) y := by
        intro y
        rw [sgv_pow]
        exact sgv_congr (by rw [Int.even_iff, Int.even_iff]; push_cast; omega) y
      have hs := slc_spec Q (lab_pos Q m hc) true
      have hx0 : x.1 = (slc Q true b : ℤ) + ((k : ℤ) - 1) * hh Q := by
        rw [← hp]; unfold P1MK.pos; dsimp only; rw [ite_eq_right (by omega)]; push_cast [Nat.cast_sub h1]; ring
      dsimp only at hs
      refine ⟨(k : ℤ) - 1, ?_, ?_, Or.inr (Or.inl ⟨h1, hkm, rfl, by rw [hx0]; have := hs.1; omega, by rw [hx0]; have := hs.2.1; push_cast; linarith [(Int.ofNat_le.2 this)], by rw [hroot, hsg]⟩)⟩
      · rw [hv, ite_eq_left ⟨h1, hkm⟩, hsg]
      · rw [ph_mid Q m h1 hkm, hx0]; ring

/-- the vertex of a place and a point -/
noncomputable def VV (χ : Bicolouring Q.cs) (m : ℕ) (x : ℤ × Q.B) (y : Q.B →₀ ℝ) : Vx :=
  if h : ∃ v ∈ verts (P1OF.cpfL Q.cs χ m), ray χ m false v = phv (m * hh Q) (m * x.1) y then h.choose else ⟨0, 0, 0⟩

include hχ hm in
theorem VV_eq {x : ℤ × Q.B} {y : Q.B →₀ ℝ} {v : Vx} (hv : v ∈ verts XX) (h : ray χ m false v = phv (m * hh Q) (m * x.1) y) : VV Q χ m x y = v := by
  have hex : ∃ v ∈ verts (P1OF.cpfL Q.cs χ m), ray χ m false v = phv (m * hh Q) (m * x.1) y := ⟨v, hv, h⟩
  unfold VV
  rw [dite_eq_left hex]
  exact ray_inj' Q hχ hm hex.choose_spec.1 hv (hex.choose_spec.2.trans h.symm)

include hχ hm in
/-- the vertex of a place in the window -/
theorem PC_vert {c : (Q.B →₀ ℝ) × ℕ} {x : ℤ × Q.B} (h : PC Q m c x) (g : Q.G) :
    cv Q m (c, grp Q g (vec Q m true c)) ∈ verts XX ∧ ray χ m false (cv Q m (c, grp Q g (vec Q m true c))) = phv (m * hh Q) (m * x.1) (grp Q g (lq Q x)) := by
  refine ⟨(mem_verts Q hχ hm _).2 ⟨_, h.1, ⟨g, rfl⟩, rfl⟩, ?_⟩
  obtain ⟨τ, h1, h2, -⟩ := PC_tau Q hm h
  rw [ray_cv Q hχ hm false h.1, h1, h2, sgv_map, ← phv_sg (m * hh Q) (m * x.1) (-τ) (grp Q g (lq Q x))]
  have e : sgv τ (grp Q g (lq Q x)) = sgv (-τ) (grp Q g (lq Q x)) := sgv_congr (by simp) _
  rw [e]
  exact phv_same (by simp only [bt]; push_cast; simp; ring) _

include hχ hm in
theorem PC_VV {c : (Q.B →₀ ℝ) × ℕ} {x : ℤ × Q.B} (h : PC Q m c x) (g : Q.G) : VV Q χ m x (grp Q g (lq Q x)) = cv Q m (c, grp Q g (vec Q m true c)) :=
  VV_eq Q hχ hm (PC_vert Q hχ hm h g).1 (PC_vert Q hχ hm h g).2

/-- `sh_m^k` -/
noncomputable def shQ (m : ℕ) (k : ℤ) (x : ℤ × Q.B) : ℤ × Q.B := (x.1 + k * ((m : ℤ) * (hh Q : ℤ) + 2), if Even ((m : ℤ) * k) then x.2 else pe Q x.2)

theorem gam_h : (Q.chi.prod true * Q.chi.prod false) ^ hh Q = 1 := pow_orderOf_eq_one _

theorem FZ_sh (k t : ℤ) : FZ Q (t + k * NN) = (Q.chi.prod true * Q.chi.prod false) ^ k * (FZ Q t * if Even ((m : ℤ) * k) then 1 else W0 Q) := by
  rw [show t + k * NN = (t + ((m : ℤ) * k) * hh Q) + 2 * k by ring, FZ_even]
  congr 1
  have hz : ∀ (a : ℤ) (t : ℤ), FZ Q (t + 2 * (a * hh Q)) = FZ Q t := by
    intro a t
    rw [FZ_even, mul_comm a, zpow_mul, zpow_natCast, gam_h, one_zpow, one_mul]
  by_cases h : Even ((m : ℤ) * k)
  · rw [ite_eq_left h, mul_one]
    obtain ⟨a, ha⟩ := h
    rw [ha, show t + (a + a) * (hh Q : ℤ) = t + 2 * (a * hh Q) by ring, hz]
  · rw [ite_eq_right h]
    obtain ⟨a, ha⟩ := Int.not_even_iff_odd.1 h
    rw [ha, show t + (2 * a + 1) * (hh Q : ℤ) = (t + hh Q) + 2 * (a * hh Q) by ring, hz, FZ_h]

theorem sh_l (k : ℤ) (x : ℤ × Q.B) : lq Q (shQ Q m k x) = sgv (m * k) (grp Q ((Q.chi.prod true * Q.chi.prod false) ^ k) (lq Q x)) := by
  unfold lq shQ
  dsimp only
  rw [FZ_sh, grp_mul]
  by_cases h : Even ((m : ℤ) * k)
  · rw [ite_eq_left h, ite_eq_left h, sgv_even h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, sgv_odd h, grp_mul (Q := Q) (FZ Q x.1), ← map_neg, ← map_neg]
    have h := eo_om Q (pe Q x.2)
    rw [pe_pe, eo_apply] at h
    rw [← h, neg_neg]

theorem sh_d (k : ℤ) (x : ℤ × Q.B) : dq Q (shQ Q m k x) = sgv (m * k) (grp Q ((Q.chi.prod true * Q.chi.prod false) ^ k) (dq Q x)) := by
  unfold dq shQ
  dsimp only
  rw [FZ_sh, grp_mul]
  by_cases h : Even ((m : ℤ) * k)
  · rw [ite_eq_left h, ite_eq_left h, sgv_even h, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, sgv_odd h, grp_mul (Q := Q) (FZ Q x.1), ← map_neg, ← map_neg]
    have h := pe_spec Q (pe Q x.2)
    rw [pe_pe, eo_apply] at h
    rw [← h, neg_neg]

theorem sh_pl {x : ℤ × Q.B} (hx : PlQ Q x) (k : ℤ) : PlQ Q (shQ Q m k x) := by
  unfold PlQ at hx ⊢
  have key : ∀ t : ℤ, (t % 2 = 0 ↔ Even t) := fun t => Int.even_iff.symm
  by_cases h : Even ((m : ℤ) * k)
  · unfold shQ; dsimp only; rw [ite_eq_left h, hx]
    refine decide_eq_decide.2 ?_
    rw [key, key, show x.1 + k * NN = x.1 + ((m : ℤ) * k * hh Q + 2 * k) by ring, Int.even_add]
    have : Even ((m : ℤ) * k * hh Q + 2 * k) := (h.mul_right _).add (even_two_mul k)
    tauto
  · unfold shQ; dsimp only; rw [ite_eq_right h, pe_colour, hx, ← par_h]
    refine decide_eq_decide.2 ?_
    rw [key, key, show x.1 + k * NN = (x.1 + hh Q) + (((m : ℤ) * k - 1) * hh Q + 2 * k) by ring, Int.even_add (n := ((m : ℤ) * k - 1) * hh Q + 2 * k)]
    have : Even (((m : ℤ) * k - 1) * hh Q + 2 * k) := ((by rw [Int.even_sub]; simp [h] : Even ((m : ℤ) * k - 1)).mul_right _).add (even_two_mul k)
    tauto

theorem sh_sh (a b : ℤ) (x : ℤ × Q.B) : shQ Q m a (shQ Q m b x) = shQ Q m (a + b) x := by
  unfold shQ
  refine Prod.ext (by dsimp only; ring) ?_
  dsimp only
  rw [mul_add]
  by_cases h1 : Even ((m : ℤ) * a) <;> by_cases h2 : Even ((m : ℤ) * b)
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (h1.add h2)]
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (by rw [Int.even_add]; tauto)]
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by rw [Int.even_add]; tauto)]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by rw [Int.even_add]; tauto), pe_pe]

theorem sh_zero (x : ℤ × Q.B) : shQ Q m 0 x = x := by unfold shQ; exact Prod.ext (by simp) (by simp)

/-- the points of a place and of its shifts -/
theorem sh_pt (k : ℤ) (x : ℤ × Q.B) (g : Q.G) : grp Q (g * ((Q.chi.prod true * Q.chi.prod false) ^ k)⁻¹) (lq Q (shQ Q m k x)) = sgv (m * k) (grp Q g (lq Q x)) := by
  rw [sh_l, sgv_map, grp_mul, inv_grp]

/-- the shift to the window -/
theorem sh_win (x : ℤ × Q.B) : ∃ k : ℤ, 0 ≤ (shQ Q m k x).1 ∧ (shQ Q m k x).1 ≤ (m : ℤ) * (hh Q : ℤ) + 1 := by
  have hN : 0 < NN := by positivity
  refine ⟨-(x.1 / NN), ?_⟩
  have h1 := Int.emod_nonneg x.1 hN.ne'
  have h2 := Int.emod_lt_of_pos x.1 hN
  have h3 := Int.emod_add_mul_ediv x.1 NN
  have h4 : (shQ Q m (-(x.1 / NN)) x).1 = x.1 % NN := by unfold shQ; dsimp only; linear_combination -h3
  rw [h4]
  exact ⟨h1, by omega⟩

theorem ph_sh (k : ℤ) (x : ℤ × Q.B) (y : Q.B →₀ ℝ) : phv (m * hh Q) (m * (shQ Q m k x).1) (sgv (m * k) y) = phv (m * hh Q) (m * x.1) y := by
  rw [← phv_sg (m * hh Q) (m * x.1) (m * k) y]
  exact phv_same (by unfold shQ; push_cast; ring) _

include hχ hm in
theorem VV_spec {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) :
    VV Q χ m x (grp Q g (lq Q x)) ∈ verts XX ∧ ray χ m false (VV Q χ m x (grp Q g (lq Q x))) = phv (m * hh Q) (m * x.1) (grp Q g (lq Q x)) := by
  obtain ⟨k, h1, h2⟩ := sh_win Q (m := m) x
  obtain ⟨c, hc⟩ := PC_ex Q (sh_pl Q (m := m) hx k) h1 h2
  obtain ⟨h3, h4⟩ := PC_vert Q hχ hm hc (g * ((Q.chi.prod true * Q.chi.prod false) ^ k)⁻¹)
  rw [sh_pt, ph_sh] at h4
  rw [VV_eq Q hχ hm h3 h4]
  exact ⟨h3, h4⟩

include hχ hm in
theorem VV_sh {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) (k : ℤ) : VV Q χ m (shQ Q m k x) (sgv (m * k) (grp Q g (lq Q x))) = VV Q χ m x (grp Q g (lq Q x)) :=
  VV_eq Q hχ hm (VV_spec Q hχ hm hx g).1 ((VV_spec Q hχ hm hx g).2.trans (ph_sh Q k x _).symm)

include hχ hm in
theorem VV_fib {x x' : ℤ × Q.B} (hx : PlQ Q x) (hx' : PlQ Q x') (g g' : Q.G) :
    VV Q χ m x (grp Q g (lq Q x)) = VV Q χ m x' (grp Q g' (lq Q x')) ↔ ∃ k : ℤ, x' = shQ Q m k x ∧ grp Q g' (lq Q x') = sgv (m * k) (grp Q g (lq Q x)) := by
  constructor
  · intro h
    obtain ⟨k, h1, h2⟩ := sh_win Q (m := m) x
    obtain ⟨k', h1', h2'⟩ := sh_win Q (m := m) x'
    obtain ⟨c, hc⟩ := PC_ex Q (sh_pl Q (m := m) hx k) h1 h2
    obtain ⟨c', hc'⟩ := PC_ex Q (sh_pl Q (m := m) hx' k') h1' h2'
    rw [← VV_sh Q hχ hm hx g k, ← VV_sh Q hχ hm hx' g' k', ← sh_pt, ← sh_pt, PC_VV Q hχ hm hc, PC_VV Q hχ hm hc'] at h
    unfold cv at h
    obtain ⟨e1, e2, e3⟩ := FUSS.FussVtx.mk.inj h
    have e4 : c = c' := icode_inj_d hc.1 hc'.1 (Prod.ext e1 e2)
    subst e4
    have e5 := PC_inj Q hc hc'
    obtain ⟨τ, h3, -⟩ := PC_tau Q hm hc
    dsimp only at e3
    rw [h3, sgv_map, sgv_map, sh_pt] at e3
    have e6 := congrArg (sgv τ) e3
    rw [sgv_sgv, e5, sgv_sgv, sh_pt] at e6
    refine ⟨-k' + k, ?_, ?_⟩
    · rw [← sh_sh, e5, sh_sh, neg_add_cancel, sh_zero]
    · have e7 := congrArg (sgv ((m : ℤ) * k')) e6
      rw [sgv_sgv, sgv_add] at e7
      rw [← e7]
      exact sgv_congr (by rw [show (m : ℤ) * (-k' + k) = -((m : ℤ) * k') + m * k by ring, Int.even_add, Int.even_add, even_neg]) _
  · rintro ⟨k, rfl, h⟩
    rw [h, VV_sh Q hχ hm hx]

/-- the point of the vertex of a place -/
theorem icode_pt (c : (Q.B →₀ ℝ) × ℕ) (p : Q.B →₀ ℝ) : (cv Q m (c, p)).pt = p := rfl

include hχ hm in
theorem VV_pt {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) : ∃ τ : ℤ, (VV Q χ m x (grp Q g (lq Q x))).pt = sgv τ (grp Q g (lq Q x)) := by
  obtain ⟨k, h1, h2⟩ := sh_win Q (m := m) x
  obtain ⟨c, hc⟩ := PC_ex Q (sh_pl Q (m := m) hx k) h1 h2
  obtain ⟨τ, h3, -⟩ := PC_tau Q hm hc
  refine ⟨τ + m * k, ?_⟩
  rw [← VV_sh Q hχ hm hx g k, ← sh_pt, PC_VV Q hχ hm hc, icode_pt, h3, sgv_map, sh_pt, sgv_add]

theorem wL_phv (w : Q.G) (H : ℕ) (n : ℤ) (y : Q.B →₀ ℝ) : wL Q.cs w (phv H n y) = phv H n (grp Q w y) := by
  unfold phv wL
  rw [LinearMap.prodMap_apply]
  dsimp only
  rw [map_smul, map_smul]; rfl

include hχ hm in
theorem VV_grp {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) :
    (∀ w : Q.G, R3EVEN.fuAct Q.cs w (VV Q χ m x (grp Q g (lq Q x))) = VV Q χ m x (grp Q w (grp Q g (lq Q x)))) ∧
    R3EVEN.fuR χ m (VV Q χ m x (grp Q g (lq Q x))) = VV Q χ m (x.1 + hh Q, pe Q x.2) (-grp Q g (lq Q x)) ∧
    (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (VV Q χ m x (grp Q g (lq Q x)))) = VV Q χ m (-x.1, x.2) (grp Q g (lq Q x)) := by
  obtain ⟨h1, h2⟩ := VV_spec Q hχ hm hx g
  obtain ⟨-, -, hS, -, -, h5, -⟩ := equiv_part Q hχ hm h1
  refine ⟨fun w => ?_, ?_, ?_⟩
  · refine (VV_eq Q hχ hm (W_vert Q hχ hm w h1) ?_).symm
    rw [ray_W Q hχ, h2, wL_phv]
  · refine (VV_eq Q hχ hm (R_vert Q hχ hm h1) ?_).symm
    rw [ray_R Q hχ hm false h1, h2]
    dsimp only
    rw [rotL_phv]
    exact (phv_neg 0 (by push_cast; ring) _).symm
  · refine (VV_eq Q hχ hm (Rit Q hχ hm _ hS).1 ?_).symm
    rw [← h5, h2, cj_phv]
    exact phv_same (by dsimp only; ring) _

end Vert

end FUSSPL

namespace FUSSPL

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Faces

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

local notation "XX" => P1OF.cpfL Q.cs χ m

local notation "Vx" => FUSS.FussVtx Q.B

local notation "NN" => ((m : ℤ) * (hh Q : ℤ) + 2)

local notation "gam2" => (Q.chi.prod true * Q.chi.prod false)

/-- compatible places in the window that starts at `s` -/
def CQ (m : ℕ) (s : ℤ) (C : Finset (ℤ × Q.B)) : Prop :=
  (∀ x ∈ C, PlQ Q x ∧ s ≤ x.1 ∧ x.1 ≤ s + (m : ℤ) * hh Q + 1) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → bf Q (dq Q x) (lq Q y) = 0

theorem PC_rel {c c' : (Q.B →₀ ℝ) × ℕ} {x x' : ℤ × Q.B} (h : PC Q m c x) (h' : PC Q m c' x') (hne : c ≠ c') (hle : x.1 ≤ x'.1) :
    P1MK.Rel Q true c c' ↔ bf Q (dq Q x) (lq Q x') = 0 := by
  rw [pos_rel Q m _ true c c' h.1 h'.1 hne rfl (by have := h.2.2.1; have := h'.2.2.1; omega)]
  have hF : ∀ {c : (Q.B →₀ ℝ) × ℕ} {x : ℤ × Q.B}, PC Q m c x → FZ Q x.1 = Fn Q true (P1MK.pos Q true c) := fun h => by rw [← h.2.2.1, FZ_nat]
  have hfr : Q.chi.colour x'.2 = fr true (P1MK.pos Q true c') := by rw [h'.2.1, fr_true, ← h'.2.2.1]; exact decide_eq_decide.2 (by omega)
  rw [E_place Q hfr (n := P1MK.pos Q true c) (i := x.2) (by rw [h.2.2.2]; unfold dq; rw [hF h]) (by rw [h'.2.2.2]; unfold dq; rw [hF h'])]
  unfold dq lq
  rw [hF h, hF h']

include hχ hm in
theorem face_zero (f : Finset Vx) : f ∈ XX ↔ ∃ C g, CQ Q m 0 C ∧ f = C.image fun x => VV Q χ m x (grp Q g (lq Q x)) := by
  rw [mem_cpfL_d Q m (rl Q hχ) hm f]
  constructor
  · rintro ⟨G, z, hG, rfl⟩
    have h1 : ∀ c, ∃ x, Lab Q m true c → PC Q m c x := fun c => by
      by_cases hc : Lab Q m true c
      · obtain ⟨x, hx⟩ := PC_sur Q (m := m) hc; exact ⟨x, fun _ => hx⟩
      · obtain ⟨i⟩ : Nonempty Q.B := Q.irr.1
        exact ⟨(0, i), fun h => absurd h hc⟩
    choose pl hpl using h1
    refine ⟨G.image pl, z, ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      have h2 := hpl c (hG.1 c hc)
      have h3 := pos_le Q m h2.1
      have h4 := h2.2.2.1
      refine ⟨h2.2.1, by omega, by rw [← h4]; zify at h3; linarith⟩
    · intro x hx y hy hne hle
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hy
      have hcc : c ≠ c' := fun h => hne (by rw [h])
      exact (PC_rel Q (hpl c (hG.1 c hc)) (hpl c' (hG.1 c' hc')) hcc hle).1 (hG.2 c hc c' hc' hcc)
    · rw [Finset.image_image]
      exact Finset.image_congr fun c hc => (PC_VV Q hχ hm (hpl c (hG.1 c hc)) z).symm
  · rintro ⟨C, g, hC, rfl⟩
    have h1 : ∀ x, ∃ c, (PlQ Q x ∧ 0 ≤ x.1 ∧ x.1 ≤ 0 + (m : ℤ) * hh Q + 1) → PC Q m c x := fun x => by
      by_cases hx : PlQ Q x ∧ 0 ≤ x.1 ∧ x.1 ≤ 0 + (m : ℤ) * hh Q + 1
      · obtain ⟨c, hc⟩ := PC_ex Q (m := m) hx.1 hx.2.1 (by linarith [hx.2.2]); exact ⟨c, fun _ => hc⟩
      · exact ⟨(0, 0), fun h => absurd h hx⟩
    choose cd hcd using h1
    refine ⟨C.image cd, g, ⟨?_, ?_⟩, ?_⟩
    · intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      exact (hcd x (hC.1 x hx)).1
    · intro c hc c' hc' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc'
      have hxy : x ≠ y := fun h => hne (by rw [h])
      rcases le_total x.1 y.1 with hle | hle
      · exact (PC_rel Q (hcd x (hC.1 x hx)) (hcd y (hC.1 y hy)) hne hle).2 (hC.2 x hx y hy hxy hle)
      · exact rel_symm Q ((PC_rel Q (hcd y (hC.1 y hy)) (hcd x (hC.1 x hx)) hne.symm hle).2 (hC.2 y hy x hx hxy.symm hle))
    · rw [Finset.image_image]
      exact Finset.image_congr fun x hx => PC_VV Q hχ hm (hcd x (hC.1 x hx)) g

theorem simple_grp (j : Q.B) (y : Q.B →₀ ℝ) : grp Q (Q.cs.simple j) y = y - (2 * bf Q (simpleRoot j) y) • simpleRoot j := by
  change F16.CoxeterSystem.geometricRepresentation Q.cs (Q.cs.simple j) y = _
  rw [F16.Glue.geometricRepresentation_simple_apply]
  rfl

/-- a product of commuting reflections -/
theorem u_ex (e : Bool) (A : Finset Q.B) : (∀ i ∈ A, Q.chi.colour i = e) →
    ∃ u : Q.G, (∀ i ∈ A, grp Q u (om Q i - simpleRoot i) = om Q i) ∧ ∀ y, (∀ i ∈ A, bf Q (simpleRoot i) y = 0) → grp Q u y = y := by
  induction A using Finset.induction_on with
  | empty => exact fun _ => ⟨1, by simp, fun y _ => U09b3Aux.one_apply Q y⟩
  | insert j A hj ih =>
    intro hA
    obtain ⟨u, h1, h2⟩ := ih fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hjj : bf Q (simpleRoot j) (simpleRoot j) = 1 := F16.Glue.geometricForm_simpleRoot_self j
    have hfix : ∀ y, bf Q (simpleRoot j) y = 0 → grp Q (Q.cs.simple j) y = y := fun y hy => by rw [simple_grp, hy, mul_zero, zero_smul, sub_zero]
    have hsub : ∀ k i, bf Q (simpleRoot k) (om Q i - simpleRoot i) = (if k = i then 1 / 2 else 0) - bf Q (simpleRoot k) (simpleRoot i) := fun k i => by
      rw [sub_eq_add_neg, bf_add, bf_neg, bf_om]; ring
    refine ⟨u * Q.cs.simple j, ?_, ?_⟩
    · intro i hi
      rw [grp_mul]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [simple_grp, hsub, ite_eq_left rfl, hjj]
        rw [show om Q i - simpleRoot i - (2 * ((1 : ℝ) / 2 - 1)) • simpleRoot i = om Q i by module]
        refine h2 _ fun k hk => ?_
        rw [bf_om, ite_eq_right (fun h => hj (by rw [← h]; exact hk))]
      · have hij : j ≠ i := fun h => hj (h ▸ hi)
        rw [hfix, h1 i hi]
        rw [hsub, ite_eq_right hij, show bf Q (simpleRoot j) (simpleRoot i) = 0 from
          geometricForm_simpleRoot_eq_zero_of_colour_eq Q.chi hij ((hA j (Finset.mem_insert_self _ _)).trans (hA i (Finset.mem_insert_of_mem hi)).symm), sub_zero]
    · intro y hy
      rw [grp_mul, hfix y (hy j (Finset.mem_insert_self _ _)), h2 y fun i hi => hy i (Finset.mem_insert_of_mem hi)]

theorem bf_sgv (n : ℤ) (x y : Q.B →₀ ℝ) : bf Q x (sgv n y) = 0 ↔ bf Q x y = 0 := by
  by_cases h : Even n
  · rw [sgv_even h]
  · rw [sgv_odd h, bf_neg, neg_eq_zero]

theorem sgv_bf (n : ℤ) (x y : Q.B →₀ ℝ) : bf Q (sgv n x) y = 0 ↔ bf Q x y = 0 := by rw [bf_comm, bf_sgv, bf_comm]

/-- the pairing of a place with a shifted place -/
theorem pair_sh {x y : ℤ × Q.B} (hx : PlQ Q x) (hy : PlQ Q y) : bf Q (dq Q y) (lq Q (shQ Q m 1 x)) = 0 ↔ bf Q (dq Q x) (lq Q y) = 0 := by
  rw [sh_l, bf_sgv, zpow_one, ← l_gam, pairQ Q hx hy, neg_eq_zero]

theorem pair_sh_sh (k : ℤ) (x y : ℤ × Q.B) : bf Q (dq Q (shQ Q m k x)) (lq Q (shQ Q m k y)) = 0 ↔ bf Q (dq Q x) (lq Q y) = 0 := by
  rw [sh_l, sh_d, bf_sgv, sgv_bf, bf_grp]

/-- the step on the places -/
noncomputable def TT (m : ℕ) (s : ℤ) (x : ℤ × Q.B) : ℤ × Q.B := if x.1 = s then shQ Q m 1 x else x

/-- the step back -/
noncomputable def TI (m : ℕ) (s : ℤ) (x : ℤ × Q.B) : ℤ × Q.B := if x.1 = s + ((m : ℤ) * (hh Q : ℤ) + 2) then shQ Q m (-1) x else x

theorem sh_fst (k : ℤ) (x : ℤ × Q.B) : (shQ Q m k x).1 = x.1 + k * NN := rfl

theorem TT_CQ {s : ℤ} {C : Finset (ℤ × Q.B)} (hC : CQ Q m s C) : CQ Q m (s + 1) (C.image (TT Q m s)) := by
  have hN : (0 : ℤ) ≤ (m : ℤ) * (hh Q : ℤ) := by positivity
  constructor
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨h1, h2, h3⟩ := hC.1 x hx
    unfold TT
    split_ifs with h
    · refine ⟨sh_pl Q h1 1, ?_, ?_⟩ <;> rw [sh_fst, h] <;> linarith
    · exact ⟨h1, by omega, by linarith⟩
  · intro x' hx' y' hy' hne hle
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hxy : x ≠ y := fun h => hne (by rw [h])
    obtain ⟨h1, h2, h3⟩ := hC.1 x hx
    obtain ⟨h1', h2', h3'⟩ := hC.1 y hy
    unfold TT at hle ⊢
    split_ifs at hle ⊢ with h h' h'
    · exact (pair_sh_sh Q 1 x y).2 (hC.2 x hx y hy hxy (by omega))
    · exfalso; rw [sh_fst, h] at hle; linarith
    · exact (pair_sh Q h1' h1).2 (hC.2 y hy x hx hxy.symm (by omega))
    · exact hC.2 x hx y hy hxy hle

theorem TI_CQ {s : ℤ} {C : Finset (ℤ × Q.B)} (hC : CQ Q m (s + 1) C) : CQ Q m s (C.image (TI Q m s)) ∧ (C.image (TI Q m s)).image (TT Q m s) = C := by
  have hN : (0 : ℤ) ≤ (m : ℤ) * (hh Q : ℤ) := by positivity
  have hsh : ∀ x : ℤ × Q.B, shQ Q m 1 (shQ Q m (-1) x) = x := fun x => by rw [sh_sh, show (1 : ℤ) + -1 = 0 from rfl, sh_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨h1, h2, h3⟩ := hC.1 x hx
    unfold TI
    split_ifs with h
    · refine ⟨sh_pl Q h1 (-1), ?_, ?_⟩ <;> rw [sh_fst, h] <;> linarith
    · refine ⟨h1, by omega, ?_⟩
      have : x.1 ≠ s + (m : ℤ) * hh Q + 2 := fun h' => h (by rw [h']; ring)
      omega
  · intro x' hx' y' hy' hne hle
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
    have hxy : x ≠ y := fun h => hne (by rw [h])
    obtain ⟨h1, h2, h3⟩ := hC.1 x hx
    obtain ⟨h1', h2', h3'⟩ := hC.1 y hy
    unfold TI at hle ⊢
    split_ifs at hle ⊢ with h h' h'
    · exact (pair_sh_sh Q (-1) x y).2 (hC.2 x hx y hy hxy (by omega))
    · have h4 := hC.2 y hy x hx hxy.symm (by rw [h]; linarith)
      have h5 := pair_sh Q (m := m) (sh_pl Q (m := m) h1 (-1)) h1'
      rw [hsh] at h5
      exact h5.1 h4
    · exfalso; rw [sh_fst, h'] at hle; linarith
    · exact hC.2 x hx y hy hxy hle
  · rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := C)]
    refine Finset.image_congr fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hC.1 x (Finset.mem_coe.1 hx)
    simp only [Function.comp, id]
    unfold TI TT
    by_cases h : x.1 = s + NN
    · rw [ite_eq_left h, ite_eq_left (by rw [sh_fst, h]; ring), hsh]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

include hχ hm in
theorem step_u {s : ℤ} {C : Finset (ℤ × Q.B)} (hC : CQ Q m s C) :
    ∃ u : Q.G, ∀ x ∈ C, ∀ g : Q.G, VV Q χ m (TT Q m s x) (grp Q (g * u) (lq Q (TT Q m s x))) = VV Q χ m x (grp Q g (lq Q x)) := by
  obtain ⟨u, h1, h2⟩ := u_ex Q (decide (s % 2 = 0)) ((C.filter fun x => x.1 = s).image Prod.snd) (by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
    simp only [Finset.mem_filter] at hx
    rw [(hC.1 x hx.1).1, hx.2])
  refine ⟨FZ Q s * u * (FZ Q s)⁻¹, fun x hx g => ?_⟩
  have hx1 := (hC.1 x hx).1
  unfold TT
  split_ifs with h
  · have hi : x.2 ∈ (C.filter fun x => x.1 = s).image Prod.snd := Finset.mem_image.2 ⟨x, by simp only [Finset.mem_filter]; exact ⟨hx, h⟩, rfl⟩
    have h3 : grp Q (FZ Q s * u * (FZ Q s)⁻¹) (lq Q (x.1 + 2, x.2)) = lq Q x := by
      have h4 : lq Q (x.1 + 2, x.2) = grp Q (FZ Q s) (om Q x.2 - simpleRoot x.2) := by
        have h5 := d_l Q hx1
        have h6 : lq Q (x.1 + 2, x.2) = lq Q x - dq Q x := by rw [h5]; abel
        rw [h6, map_sub]; unfold lq dq; rw [h]
      rw [h4, grp_mul, grp_mul, inv_grp, h1 _ hi]; unfold lq; rw [h]
    refine (VV_fib Q hχ hm hx1 (sh_pl Q hx1 1) _ _).2 ⟨1, rfl, ?_⟩ |>.symm
    rw [sh_l, zpow_one, ← l_gam, sgv_map, grp_mul, h3]
  · congr 1
    rw [grp_mul]; congr 1
    rw [grp_mul, grp_mul, h2]
    · exact grp_inv _ _
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      simp only [Finset.mem_filter] at ha
      have h3 := hC.2 a ha.1 x hx (fun h' => h (by rw [← h']; exact ha.2)) (by rw [ha.2]; exact (hC.1 x hx).2.1)
      rw [← bf_grp Q (FZ Q s), grp_inv]
      unfold dq at h3; rw [ha.2] at h3; exact h3

include hχ hm in
theorem face_step (s : ℤ) (f : Finset Vx) : (∃ C g, CQ Q m s C ∧ f = C.image fun x => VV Q χ m x (grp Q g (lq Q x))) ↔
    ∃ C g, CQ Q m (s + 1) C ∧ f = C.image fun x => VV Q χ m x (grp Q g (lq Q x)) := by
  constructor
  · rintro ⟨C, g, hC, rfl⟩
    obtain ⟨u, hu⟩ := step_u Q hχ hm hC
    refine ⟨C.image (TT Q m s), g * u, TT_CQ Q hC, ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun x hx => (hu x hx g).symm
  · rintro ⟨C, g, hC, rfl⟩
    obtain ⟨h1, h2⟩ := TI_CQ Q hC
    obtain ⟨u, hu⟩ := step_u Q hχ hm h1
    refine ⟨C.image (TI Q m s), g * u⁻¹, h1, ?_⟩
    conv_lhs => rw [← h2, Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    have h3 := hu x hx (g * u⁻¹)
    rw [inv_mul_cancel_right] at h3
    exact h3

include hχ hm in
theorem face_all (s : ℤ) (f : Finset Vx) : f ∈ XX ↔ ∃ C g, CQ Q m s C ∧ f = C.image fun x => VV Q χ m x (grp Q g (lq Q x)) := by
  induction s using Int.induction_on with
  | zero => exact face_zero Q hχ hm f
  | succ n ih => exact ih.trans (face_step Q hχ hm _ f)
  | pred n ih => refine ih.trans ?_; have h := face_step Q hχ hm (-(n : ℤ) - 1) f; rw [sub_add_cancel] at h; exact h.symm

include hχ hm in
theorem face_inj {s : ℤ} {C : Finset (ℤ × Q.B)} (hC : CQ Q m s C) (g : Q.G) {x x' : ℤ × Q.B} (hx : x ∈ C) (hx' : x' ∈ C)
    (h : VV Q χ m x (grp Q g (lq Q x)) = VV Q χ m x' (grp Q g (lq Q x'))) : x = x' := by
  obtain ⟨k, h1, -⟩ := (VV_fib Q hχ hm (hC.1 x hx).1 (hC.1 x' hx').1 g g).1 h
  have h2 := hC.1 x hx
  have h3 := hC.1 x' hx'
  have hN : (0 : ℤ) ≤ (m : ℤ) * (hh Q : ℤ) := by positivity
  have h4 : x'.1 = x.1 + k * NN := by rw [h1]; rfl
  have h5 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hk | hk
    · nlinarith [h2.2.1, h2.2.2, h3.2.1, h3.2.2]
    · nlinarith [h2.2.1, h2.2.2, h3.2.1, h3.2.2]
  rw [h1, h5, sh_zero]

include hχ hm in
theorem face_li {s : ℤ} {C : Finset (ℤ × Q.B)} (hC : CQ Q m s C) : LinearIndependent ℝ (fun x : C => lq Q (x : ℤ × Q.B)) := by
  have hf := (face_all Q hχ hm s _).2 ⟨C, 1, hC, rfl⟩
  have h1 := pts_ind Q hχ hm hf
  let j : C → (C.image fun x => VV Q χ m x (grp Q 1 (lq Q x)) : Finset Vx) := fun x => ⟨_, Finset.mem_image_of_mem _ x.2⟩
  have hj : Function.Injective j := fun x x' h => Subtype.ext (face_inj Q hχ hm hC 1 x.2 x'.2 (Subtype.ext_iff.1 h))
  have h2 := h1.comp j hj
  have h3 : ∀ x : C, ∃ e : ℝˣ, lq Q (x : ℤ × Q.B) = e • (j x : Vx).pt := by
    intro x
    obtain ⟨τ, hτ⟩ := VV_pt Q hχ hm (hC.1 x x.2).1 1
    have h4 : (j x : Vx).pt = sgv τ (lq Q (x : ℤ × Q.B)) := hτ.trans (by rw [U09b3Aux.one_apply])
    rw [h4]
    by_cases h : Even τ
    · exact ⟨1, by rw [sgv_even h, one_smul]⟩
    · exact ⟨-1, by rw [sgv_odd h, Units.neg_smul, one_smul, neg_neg]⟩
  choose e he using h3
  have h4 := h2.units_smul e
  convert h4 using 1
  ext1 x
  exact he x

end Faces

end FUSSPL

namespace FUSSPL

open F1 F16 F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM FUSSRAY

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Final

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

include hχ in
theorem pr_K : χ.prod false = Q.chi.prod true := by rw [hχ]; exact (P1MKB.swapC_prod χ true).symm

include hχ in
theorem pr_J : χ.prod true = Q.chi.prod false := by rw [hχ]; exact (P1MKB.swapC_prod χ false).symm

include hχ in
theorem Fw_eq (t : ℤ) : Fw χ t = FZ Q t := by unfold Fw FZ; rw [pr_K Q hχ, pr_J Q hχ]

include hχ in
theorem Pl_iff (x : ℤ × Q.B) : IsPl χ x ↔ PlQ Q x := by
  unfold IsPl PlQ
  rw [qf_colour Q hχ]
  rcases Int.emod_two_eq_zero_or_one x.1 with h | h
  · rw [decide_eq_true h, decide_eq_false (by omega)]; cases χ.colour x.2 <;> decide
  · rw [decide_eq_false (show ¬ x.1 % 2 = 0 by omega), decide_eq_true h]; cases χ.colour x.2 <;> decide

include hχ hm in
theorem fund_eq (i : Q.B) : TWM.fundW Q.M i = om Q i := by
  have h1 : TWU.lamV χ (simpleRoot i) = TWU.epsCol χ i • TWM.fundW Q.M i := by
    unfold TWU.lamV simpleRoot
    rw [Finsupp.sum_single_index (by simp), one_mul]
  have h2 := L_lam Q hχ (simpleRoot i) hm
  unfold om
  rw [qf_colour Q hχ, Bool.not_not]
  unfold TWU.epsCol at h1
  cases hc : χ.colour i
  · rw [hc, ite_eq_right (by decide)] at h1
    rw [show false = !true from rfl, L_not, h2, h1]; module
  · rw [hc, ite_eq_left rfl] at h1
    rw [h2, h1, one_smul]

include hχ in
theorem dv_eq (x : ℤ × Q.B) : dv χ x = dq Q x := by unfold dv dq; rw [Fw_eq Q hχ]; rfl

include hχ hm in
theorem lv_eq (x : ℤ × Q.B) : lv χ x = lq Q x := by unfold lv lq; rw [Fw_eq Q hχ, fund_eq Q hχ hm]; rfl

include hχ in
theorem up_eq (x : ℤ × Q.B) : up χ (pe Q) x = (x.1 + hh Q, pe Q x.2) := by unfold up; rw [hh_order Q hχ]

include hχ in
theorem shk_eq (k : ℤ) (x : ℤ × Q.B) : shk χ (pe Q) m k x = shQ Q m k x := by unfold shk shQ; rw [hh_order Q hχ]

include hχ hm in
theorem Cmp_iff (s : ℤ) (C : Finset (ℤ × Q.B)) : Cmp χ m s C ↔ CQ Q m s C := by
  unfold Cmp CQ
  simp only [Pl_iff Q hχ, dv_eq Q hχ, lv_eq Q hχ hm, hh_order Q hχ]
  rfl

include hχ hm in
/-- the labels in the window -/
theorem labels {x : ℤ × Q.B} (hx : PlQ Q x) (g : Q.G) :
    (x.1 = 0 → VV Q χ m x (grp Q g (lq Q x)) = ⟨col Q true (dq Q x), 1, grp Q g (lq Q x)⟩) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ m → ((k : ℤ) - 1) * hh Q < x.1 → x.1 ≤ (k : ℤ) * hh Q →
      VV Q χ m x (grp Q g (lq Q x)) = ⟨sgv ((k : ℤ) - 1) (col Q true (dq Q x)), k, sgv ((k : ℤ) - 1) (grp Q g (lq Q x))⟩) ∧
    (x.1 = (m : ℤ) * hh Q + 1 → VV Q χ m x (grp Q g (lq Q x)) = ⟨sgv ((m : ℤ) - 1) (col Q true (dq Q x)), 1, sgv ((m : ℤ) - 1) (grp Q g (lq Q x))⟩) := by
  have hh1 : (1 : ℤ) ≤ hh Q := by exact_mod_cast hh_pos Q
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hmh : (1 : ℤ) ≤ (m : ℤ) * hh Q := by nlinarith
  have key : 0 ≤ x.1 → x.1 ≤ (m : ℤ) * (hh Q : ℤ) + 1 → ∃ c, PC Q m c x := PC_ex Q hx
  refine ⟨fun h => ?_, fun k hk1 hk2 h1 h2 => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := key (by omega) (by omega)
    obtain ⟨τ, e1, -, e3⟩ := PC_tau Q hm hc
    rw [PC_VV Q hχ hm hc]
    rcases e3 with ⟨a1, -, rfl, a4⟩ | ⟨a1, a2, a3, a4, -, -⟩ | ⟨-, a2, -, -⟩
    · unfold cv
      rw [show c = (c.1, c.2) from rfl, icode_end (by omega)]
      dsimp only
      rw [e1, sgv_even (by simp), a4]
    · exfalso; have : (0 : ℤ) ≤ τ := by omega
      nlinarith
    · exfalso; omega
  · have hk1' : (1 : ℤ) ≤ k := by exact_mod_cast hk1
    have hk2' : (k : ℤ) ≤ m := by exact_mod_cast hk2
    have hub : (k : ℤ) * hh Q ≤ (m : ℤ) * hh Q := mul_le_mul_of_nonneg_right hk2' (by omega)
    have hlb : (0 : ℤ) ≤ ((k : ℤ) - 1) * hh Q := mul_nonneg (by omega) (by omega)
    obtain ⟨c, hc⟩ := key (by omega) (by omega)
    obtain ⟨τ, e1, -, e3⟩ := PC_tau Q hm hc
    rw [PC_VV Q hχ hm hc]
    rcases e3 with ⟨-, a2, -, -⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨-, a2, -, -⟩
    · exfalso; omega
    · have h3 : τ < k := lt_of_mul_lt_mul_right (a4.trans_le h2) (by omega)
      have h4 : (k : ℤ) - 1 < τ + 1 := lt_of_mul_lt_mul_right (h1.trans_le a5) (by omega)
      have h5 : τ = (k : ℤ) - 1 := by omega
      have h6 : c.2 = k := by omega
      unfold cv
      rw [show c = (c.1, c.2) from rfl, icode_pos ⟨a1, a2⟩]
      dsimp only
      rw [e1, sgv_map, a6, h5, h6]
    · exfalso; omega
  · obtain ⟨c, hc⟩ := key (by omega) (by omega)
    obtain ⟨τ, e1, -, e3⟩ := PC_tau Q hm hc
    rw [PC_VV Q hχ hm hc]
    rcases e3 with ⟨-, a2, -, -⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨a1, -, a3, a4⟩
    · exfalso; omega
    · exfalso
      have h3 : (τ + 1) * hh Q ≤ (m : ℤ) * hh Q := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · unfold cv
      rw [show c = (c.1, c.2) from rfl, icode_end (by omega)]
      dsimp only
      rw [e1, sgv_map, a4, a3]

end Final

theorem unitProof_FUSSPL : UNIT_FUSSPL := by
  intro B W _ _ M _ _ cs hirr χ m hm
  let Q : CoxFactor := CoxFactor.mk B M W cs (P1MKB.swapC χ) hirr
  have hχ : Q.chi = P1MKB.swapC χ := rfl
  have hho := hh_order Q (χ := χ) hχ
  have hK : ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) y = col Q true y := fun y => by rw [pr_K Q (χ := χ) hχ]; rfl
  have hG : ∀ y : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) y = grp Q (Q.chi.prod true * Q.chi.prod false) y := fun y => by
    rw [pr_K Q (χ := χ) hχ, pr_J Q (χ := χ) hχ]; rfl
  have hl : ∀ x : ℤ × B, lv χ x = lq Q x := lv_eq Q (χ := χ) hχ hm
  have hd : ∀ x : ℤ × B, dv χ x = dq Q x := dv_eq Q (χ := χ) hχ
  have hP : ∀ x : ℤ × B, IsPl χ x ↔ PlQ Q x := Pl_iff Q (χ := χ) hχ
  have hU : ∀ x : ℤ × B, up χ (pe Q) x = (x.1 + hh Q, pe Q x.2) := up_eq Q (χ := χ) hχ
  have hS : ∀ (k : ℤ) (x : ℤ × B), shk χ (pe Q) m k x = shQ Q m k x := shk_eq Q (χ := χ) hχ
  refine ⟨pe Q, VV Q χ m, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨pe_pe Q i, ?_⟩
    rw [Fw_eq Q (χ := χ) hχ, ← hho]
    have h := FZ_h Q 0
    rw [zero_add, show FZ Q 0 = 1 by unfold FZ; simp, one_mul] at h
    rw [h]
    have h2 := pe_spec Q i
    rw [eo_apply] at h2
    exact neg_eq_iff_eq_neg.1 h2
  · intro x hx
    have hx' := (hP x).1 hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hP, hd, hl, hd, hl, hU]
      exact ⟨up_pl Q hx', up_d Q x, up_l Q x⟩
    · rw [hd, hd, hl, hl, hG, hG]
      exact ⟨d_gam Q x, l_gam Q x, by rw [d_l Q hx', l_gam Q x]⟩
    · rw [hP, hd, hl, hd, hl, hG, hG, hS]
      refine ⟨sh_pl Q hx' 1, ?_, ?_⟩
      · rw [sh_d, zpow_one, mul_one]
      · rw [sh_l, zpow_one, mul_one]
  · intro x y hx hy
    rw [hd, hl, hd, hl, hG, ← l_gam Q x]
    exact pairQ Q ((hP x).1 hx) ((hP y).1 hy)
  · intro x hx g
    have h := VV_spec Q (χ := χ) hχ hm ((hP x).1 hx) g
    rw [hl]
    refine ⟨h.1, fun b => ?_⟩
    have h2 : ray χ m b (VV Q χ m x (grp Q g (lq Q x))) = phv (m * hh Q) (m * x.1 + bt b) (grp Q g (lq Q x)) := by
      cases b
      · rw [h.2]; exact phv_same (by simp [bt]) _
      · rw [ray_tt Q (χ := χ) hχ, h.2, rotL_phv]; exact phv_same (by simp [bt]) _
    refine h2.trans ?_
    rw [rotL_apply]
    unfold phv
    dsimp only
    have e : (((m * x.1 + bt b : ℤ)) : ℝ) = (m : ℝ) * (x.1 : ℝ) + if b = true then 1 else 0 := by unfold bt; cases b <;> simp
    rw [e, smul_zero, smul_zero, sub_zero, _root_.add_zero, hho]
    push_cast
    rfl
  · intro v hv
    obtain ⟨⟨c, p⟩, hc, ⟨g, hg⟩, rfl⟩ := (mem_verts Q (χ := χ) hχ hm v).1 hv
    dsimp only at hc hg
    subst hg
    obtain ⟨x, hx⟩ := PC_sur Q (m := m) hc
    have h3 := pos_le Q m hc
    have h4 := hx.2.2.1
    refine ⟨x, g, (hP x).2 hx.2.1, by omega, by rw [← h4, ← hho]; exact_mod_cast h3, ?_⟩
    rw [hl]
    exact (PC_VV Q (χ := χ) hχ hm hx g).symm
  · intro x x' hx hx' g g'
    rw [hl, hl]
    simp only [hS]
    exact VV_fib Q (χ := χ) hχ hm ((hP x).1 hx) ((hP x').1 hx') g g'
  · intro x hx g y hy
    rw [hl] at hy
    subst hy
    rw [hd, hK, ← hho]
    exact labels Q (χ := χ) hχ hm ((hP x).1 hx) g
  · intro x hx g y hy
    rw [hl] at hy
    subst hy
    rw [hU]
    exact VV_grp Q (χ := χ) hχ hm ((hP x).1 hx) g
  · intro s f
    refine (face_all Q (χ := χ) hχ hm s f).trans ?_
    simp only [hl, Cmp_iff Q (χ := χ) hχ hm]
    rfl
  · intro s C hC
    have hC' := (Cmp_iff Q (χ := χ) hχ hm s C).1 hC
    simp only [hl]
    refine ⟨fun g x hx x' hx' h => face_inj Q (χ := χ) hχ hm hC' g (Finset.mem_coe.1 hx) (Finset.mem_coe.1 hx') h, ?_⟩
    exact face_li Q (χ := χ) hχ hm hC'

end FUSSPL
