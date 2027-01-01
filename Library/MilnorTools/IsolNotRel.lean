/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ProvedCorollaries
public import Library.MilnorBase.RootSystem.FormB
public import Library.ParkingComplex.Step49.Basic
public import Library.MilnorTools.PureMinusOne
public import Library.MilnorTools.FormNonnegOfNonneg

@[expose] public section

/-!
# The reflection and the rotation of the Fuss complex on point vertices, with the exact signs

HAND PROOF. A vertex is a pair (label, point). `fuS`, `fuR`, `fuT = S R` and `fuAct` are the reflection `S`, the rotation `R` and the action of `W` on these pairs, given by cases on the label. A frame is one of the two orders of the two colour classes; labels are coded as pairs (root, number `0..m+1`).
(1) `slc_rev`: the slice numbers of a positive root in the two frames have the sum `h + 1`. `lab3`, `tS_lab`: there are three kinds of labels, and the label part of `S` keeps labels.
(2) `W0`, `eo`, `eo_simple`: the alternating word `w₀` of `h` colour factors is an involution, and `e = -w₀` permutes the simple roots; it keeps the colours for even `h` and exchanges them for odd `h`. So `e` keeps the form, the positive roots and the compatibility degree (`eo_bf`, `eo_pos`, `eo_E`).
(3) `HS`, `SS`, `RR` are the half-step `H`, `S` and `R` on coded pairs in a frame. `RH`: `R H = H R`, by cases on the kind and the number of the label. `HRO`: `e` commutes with `H`.
(4) `RHh`: `R H^h = e` for `m ≥ 2`, where `e` also negates the point. Induction on the number of half-steps from the position `h + 1`: there the label is `(α_j, 2)`; the first half-step gives `(α_j, 1)` with the point negated, and the other `h - 1` half-steps move the root by the alternating word (`hit_walk`), to `e α_j`. A half-step passes the statement on by (3).
(5) `turnS`: on the vectors of a face the half-step is one element of `W` with the exact sign of each label; the element is the product of the simple reflections of the colour of the frame whose negative root is not in the face. `Hl_face`, `Hl_surj`: the same for `n` half-steps, and each face of the last frame is the image of a face of the first.
(6) `mem_cpfL`, `mem_cpfL_d`, `icode_inj_d`, `fuS_cv`, `fuR_cv`: the faces of the complex are the images of the coded faces, the coding is injective, and under the coding `S` and `R` are the maps of (3), by cases on the label. `RR_lab`: `R` keeps labels.

FIDELITY. This is a support file. It states no printed result.
-/

namespace R3EVEN

open F1 F16 FUSS P1OF

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The reflection `S` on the point vertices `(a, p)`. With `α_i^0 = -α_i` for `i ∈ K`: `α_i^k ↦ α_i^{m-k}` for `i ∈ K`, `0 ≤ k ≤ m`, the point kept for `0 < k < m` and
negated for `k = 0, m`; `-α_j` fixed with its point, `j ∈ J`; every other label `b^k ↦ (c_K b)^{m+1-k}` with the point negated. -/
noncomputable def fuS [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B :=
  if ∃ i, χ.colour i = false ∧ v.root = -simpleRoot i then ⟨-v.root, m, -v.pt⟩
  else if ∃ j, χ.colour j = true ∧ v.root = -simpleRoot j then v
  else if ∃ i, χ.colour i = false ∧ v.root = simpleRoot i then
    if v.colour < m then ⟨v.root, m - v.colour, v.pt⟩ else ⟨-v.root, 1, -v.pt⟩
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod false) v.root, m + 1 - v.colour, -v.pt⟩

open Classical in
/-- The rotation `R` on the point vertices: the label goes by `P1OF.rotP`; the point is kept, except that it is negated in the two cases `α_j^m ↦ -α_j`, `j ∈ J`, and
`-α_i ↦ α_i^1`, `i ∈ K`, where the root is negated. -/
noncomputable def fuR [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B :=
  if v.root ∈ positiveRoots cs ∧ v.colour < m then ⟨v.root, v.colour + 1, v.pt⟩
  else if (∃ j, χ.colour j = true ∧ v.root = simpleRoot j) ∨ (∃ i, χ.colour i = false ∧ v.root = -simpleRoot i) then ⟨-v.root, 1, -v.pt⟩
  else ⟨CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) v.root, 1, v.pt⟩

/-- The reflection `T = S R`, `R` first. -/
noncomputable def fuT [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (v : FussVtx B) : FussVtx B := fuS χ m (fuR χ m v)

/-- `w ∈ W` on the point vertices: `(a, p) ↦ (a, w p)`. -/
noncomputable def fuAct (cs : CoxeterSystem M W) (w : W) (v : FussVtx B) : FussVtx B := ⟨v.root, v.colour, CoxeterSystem.geometricRepresentation cs w v.pt⟩

end R3EVEN

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Near

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- Every label of the next frame is a half-step. -/
theorem exists_H {d : Bool} {y : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m (!d) y) : ∃ x, Lab Q m d x ∧ H Q m d x = y :=
  ⟨_, Hi_spec Q m h⟩

variable {Q m}

end Near

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Iso

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem root_norm {r : Q.B →₀ ℝ} (h : r ∈ roots Q.cs) : bf Q r r = 1 := F73.RootApi.form_root_self Q.cs h

end Iso

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section S

open Classical

variable (Q : CoxFactor) (m : ℕ)

theorem slc_one {d : Bool} {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : slc Q d b = 1) : P1MK.Fst Q d b := by
  by_contra hf
  have h1 := slc_ord Q hb hf
  have h2 := (slc_spec Q (ord_pos Q hb hf) (!d)).1
  omega

/-- The slices of a root in the two frames. -/
theorem slc_rev (N : ℕ) : ∀ (d : Bool) (b : Q.B →₀ ℝ), IsPosRoot Q b → slc Q d b = N → slc Q d b + slc Q (!d) b = hh Q + 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro d b hb hN
    by_cases hf : P1MK.Fst Q d b
    · obtain ⟨j, hj, rfl⟩ := hf
      rw [slc_fst Q hj, slc_snd Q (d := !d) (ne_iff.1 hj)]
      omega
    · have h1 := slc_ord Q hb hf
      have hb' := ord_pos Q hb hf
      have h2 := ih _ (by omega) (!d) _ hb' rfl
      rw [Bool.not_not] at h2
      have h3 := slc_ord Q (d := d) hb' (ord_not Q hb)
      rw [col_col] at h3
      omega

/-- `b` is a simple root of the second class of the frame `true`. -/
def Snd (b : Q.B →₀ ℝ) : Prop := ∃ i, Q.chi.colour i = true ∧ b = simpleRoot i

theorem snd_iff {b : Q.B →₀ ℝ} : Snd Q b ↔ P1MK.Fst Q false b := by
  unfold Snd P1MK.Fst
  simp

theorem slc_col {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Snd Q b) : slc Q true (col Q true b) + slc Q true b = hh Q := by
  have h1 := slc_ord Q (d := false) hb (fun h' => h ((snd_iff Q).2 h'))
  have h2 := slc_rev Q _ true b hb rfl
  simp only [Bool.not_false, Bool.not_true] at h1 h2
  omega

/-- The label part of `S` in the frame `true`: `α_i^c ↦ α_i^{m-c}` for `i` of the second class (`α_i^0 = -α_i`), `-α_j` fixed for `j` of the first class, and
`b^c ↦ (c_K b)^{m+1-c}` for the other labels. -/
noncomputable def tS (x : (Q.B →₀ ℝ) × ℕ) : (Q.B →₀ ℝ) × ℕ :=
  if x.2 = m + 1 then x else if Snd Q x.1 then (x.1, m - x.2) else (col Q true x.1, m + 1 - x.2)

/-- The three kinds of labels in the frame `true`. -/
theorem lab3 {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) :
    (∃ i c, Q.chi.colour i = true ∧ c ≤ m ∧ x = (simpleRoot i, c)) ∨ (∃ j, Q.chi.colour j ≠ true ∧ x = (simpleRoot j, m + 1)) ∨
    ∃ b c, IsPosRoot Q b ∧ ¬ Snd Q b ∧ 1 ≤ c ∧ c ≤ m ∧ x = (b, c) := by
  obtain ⟨a, k⟩ := x
  rcases h with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, j, hj, h⟩ <;> dsimp only at *
  · by_cases hf : Snd Q a
    · obtain ⟨i, hi, rfl⟩ := hf
      exact Or.inl ⟨i, k, hi, h2, rfl⟩
    · exact Or.inr (Or.inr ⟨a, k, h, hf, h1, h2, rfl⟩)
  · subst h0 h
    exact Or.inl ⟨i, 0, hi, Nat.zero_le _, rfl⟩
  · subst h0 h
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)

theorem tS_snd {i : Q.B} (hi : Q.chi.colour i = true) {c : ℕ} (hc : c ≤ m) : tS Q m (simpleRoot i, c) = (simpleRoot i, m - c) := by
  unfold tS
  rw [ite_eq_right (by dsimp only; omega), ite_eq_left ⟨i, hi, rfl⟩]

theorem tS_last (b : Q.B →₀ ℝ) : tS Q m (b, m + 1) = (b, m + 1) := by
  unfold tS
  rw [ite_eq_left rfl]

theorem tS_ord {b : Q.B →₀ ℝ} (hb : ¬ Snd Q b) {c : ℕ} (hc : c ≤ m) : tS Q m (b, c) = (col Q true b, m + 1 - c) := by
  unfold tS
  rw [ite_eq_right (by dsimp only; omega), ite_eq_right hb]

theorem col_ord {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (h : ¬ Snd Q b) : IsPosRoot Q (col Q true b) ∧ ¬ Snd Q (col Q true b) := by
  have hf : ¬ P1MK.Fst Q false b := fun h' => h ((snd_iff Q).2 h')
  have h1 := ord_pos Q (d := false) hb hf
  have h2 := ord_not Q (d := false) hb
  rw [Bool.not_false] at h1 h2
  exact ⟨h1, fun h' => h2 ((snd_iff Q).1 h')⟩

theorem snd_lab {i : Q.B} (hi : Q.chi.colour i = true) {c : ℕ} (hc : c ≤ m) : Lab Q m true (simpleRoot i, c) := by
  by_cases h : c = 0
  · subst h
    exact Or.inr (Or.inl ⟨rfl, i, hi, rfl⟩)
  · exact Or.inl ⟨simple_pos Q i, by dsimp only; omega, hc⟩

theorem tS_lab {x : (Q.B →₀ ℝ) × ℕ} (h : Lab Q m true x) : Lab Q m true (tS Q m x) := by
  rcases lab3 Q m h with ⟨i, c, hi, hc, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · rw [tS_snd Q m hi hc]
    exact snd_lab Q m hi (by omega)
  · rw [tS_last]; exact h
  · rw [tS_ord Q m hf h2]
    exact Or.inl ⟨(col_ord Q hb hf).1, by dsimp only; omega, by dsimp only; omega⟩

end S

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Place

open Classical

variable (Q : CoxFactor) (m : ℕ)

variable {Q m}

variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
  {A : Set (Q.B →₀ ℝ)} {w x0 : Q.G} {y1 : Q.B →₀ ℝ}

theorem grp_inv (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z (grp Q z⁻¹ x) = x := by rw [← grp_mul, mul_inv_cancel, U09b3Aux.one_apply]

theorem inv_grp (z : Q.G) (x : Q.B →₀ ℝ) : grp Q z⁻¹ (grp Q z x) = x := by rw [← grp_mul, inv_mul_cancel, U09b3Aux.one_apply]

end Place

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Orbit

open Classical

variable {Q : CoxFactor} {m : ℕ}

/-- The point vertex of the coded label `x` in the sheet `z`. -/
noncomputable def vx (m : ℕ) (z : Q.G) (x : (Q.B →₀ ℝ) × ℕ) : FUSS.FussVtx Q.B := ⟨(icode Q m x).1, (icode Q m x).2, grp Q z (vec Q m true x)⟩

/-- The placed face of coded labels as a set of point vertices. -/
noncomputable def pc (m : ℕ) (h : Finset ((Q.B →₀ ℝ) × ℕ)) (z : Q.G) : Finset (FUSS.FussVtx Q.B) := h.image (vx m z)

variable {τ : (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ} {c : ℕ} {D : Finset ((Q.B →₀ ℝ) × ℕ) → ((Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ))}
  {ord : (Q.B →₀ ℝ) × ℕ → ℕ} {s : ℝ} {ε : (Q.B →₀ ℝ) × ℕ → ℝ} {dg : Finset ((Q.B →₀ ℝ) × ℕ) → Q.G}
  {A : Set (Q.B →₀ ℝ)} {w x0 : Q.G} {y1 : Q.B →₀ ℝ}
  {cf : Finset ((Q.B →₀ ℝ) × ℕ) → Finset ((Q.B →₀ ℝ) × ℕ)} {rk : Finset ((Q.B →₀ ℝ) × ℕ) → ℕ}

end Orbit

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Bridge

open Classical

variable (Q : CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ}

include hχ in
theorem qf_colour (i : Q.B) : Q.chi.colour i = !χ.colour i := by rw [hχ]; rfl

include hχ in
/-- The vector of a label. -/
theorem L_lam (a : Q.B →₀ ℝ) (hm : 1 ≤ m) : L Q true a = TWU.lamV χ a := by
  obtain ⟨C, hC, hc, _⟩ := P1MK.pure Q m hm _ true ∅ ⟨by simp, by simp⟩ rfl
  rw [← sub_eq_zero]
  refine perp_full Q m hC hc fun y _ => ?_
  rw [bf_comm, bf_expand]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : bf Q (simpleRoot i) (L Q true a) = bf Q (simpleRoot i) (TWU.lamV χ a) := by
    have h2 : 2 * bf Q (simpleRoot i) (TWU.lamV χ a) = a i * TWU.epsCol χ i := LD1Aux.lam_pair Q.cs χ a i
    rw [L_pair]
    have hc := qf_colour Q hχ i
    rw [hc]
    unfold TWU.epsCol at h2
    cases h3 : χ.colour i <;> simp [h3] at h2 ⊢ <;> linarith
  rw [sub_eq_add_neg, bf_add, bf_neg, h1, add_neg_cancel, mul_zero]

include hχ in
theorem vec_code (hm : 1 ≤ m) {x : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m true x) : vec Q m true x = P1OF.lamL χ (icode Q m x) := by
  unfold vec P1OF.lamL icode
  split_ifs with h
  · exact L_lam Q hχ x.1 hm
  · rw [← L_neg]
    exact L_lam Q hχ (-x.1) hm

include hχ in
theorem gammaP_eq : P1OF.gammaP χ m = FUSS.gammaM Q.chi m := by rw [hχ]; exact P1MKB.gammaP_eq_gammaM_swap χ m

include hχ in
theorem mem_cpfL (hm : 1 ≤ m) (t : Finset (FUSS.FussVtx Q.B)) :
    t ∈ P1OF.cpfL Q.cs χ m ↔ ∃ h z, Face Q m true h ∧ t = pc m h z := by
  have hic {x} (hx : Lab Q m true x) : icode Q m x ∈ FUSS.labelsM Q.cs m ∧ code Q m (icode Q m x) = x := by
    have h := icode_cod Q m hx
    have h' := cod_code Q m h
    exact ⟨(mem_labels Q m hm).2 (by rw [h']; exact h), h'⟩
  have hpf (h : Finset ((Q.B →₀ ℝ) × ℕ)) (hh : ∀ x ∈ h, Lab Q m true x) (z : Q.G) : P1OF.pf χ (h.image (icode Q m)) z = pc m h z := by
    unfold P1OF.pf pc
    rw [Finset.image_image]
    refine Finset.image_congr fun x hx => ?_
    simp only [Function.comp_apply, vx]
    rw [vec_code Q hχ hm (hh x hx)]
    rfl
  have himg {g : Finset ((Q.B →₀ ℝ) × ℕ)} (hg : ∀ x ∈ g, Lab Q m true x) : (g.image (icode Q m)).image (code Q m) = g := by
    rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := g)]
    exact Finset.image_congr fun z hz => (hic (hg z hz)).2
  letI : Fintype Q.G := Fintype.ofFinite Q.G
  unfold P1OF.cpfL
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨f, z⟩, hp, rfl⟩
    have hf := (Finset.mem_product.1 hp).1
    dsimp only at hf ⊢
    rw [gammaP_eq Q hχ] at hf
    obtain ⟨h1, h2⟩ := (mem_gamma Q m hm).1 hf
    refine ⟨f.image (code Q m), z, h2, ?_⟩
    rw [← hpf _ h2.1, Finset.image_image]
    congr 1
    conv_lhs => rw [← Finset.image_id (s := f)]
    exact Finset.image_congr fun a ha => (cod_icode Q m ((mem_labels Q m hm).1 (h1 a ha))).symm
  · rintro ⟨h, z, hf, rfl⟩
    refine ⟨(h.image (icode Q m), z), Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩, hpf h hf.1 z⟩
    dsimp only
    rw [gammaP_eq Q hχ]
    refine (mem_gamma Q m hm).2 ⟨fun a ha => ?_, by rw [himg hf.1]; exact hf⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
    exact (hic (hf.1 x hx)).1

end Bridge

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Word

open Classical

variable (Q : CoxFactor)

/-- The frame after `n` half-steps. -/
def fr : Bool → ℕ → Bool
  | d, 0 => d
  | d, n + 1 => fr (!d) n

theorem fr_succ (n : ℕ) : ∀ d, fr d (n + 1) = !fr d n := by
  induction n with
  | zero => intro d; rfl
  | succ n ih => intro d; exact ih (!d)

theorem fr_not (n : ℕ) (d : Bool) : fr (!d) n = !fr d n := fr_succ n d

theorem fr_add (a b : ℕ) : ∀ d, fr d (a + b) = fr (fr d a) b := by
  induction a with
  | zero => intro d; rw [Nat.zero_add]; rfl
  | succ a ih => intro d; rw [Nat.succ_add]; exact ih (!d)

theorem fr_fr (n : ℕ) (d : Bool) : fr (fr d n) n = d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fr_succ n d, fr_succ n (!fr d n), fr_not, ih, Bool.not_not]

/-- The alternating word of `n` colour factors that ends with the factor of colour `!d`. -/
noncomputable def gw : Bool → ℕ → Q.G
  | _, 0 => 1
  | d, n + 1 => gw (!d) n * Q.chi.prod (!d)

theorem prod_two (d : Bool) : Q.chi.prod d * Q.chi.prod d = 1 := by
  have h (x : Q.B →₀ ℝ) : grp Q (Q.chi.prod d * Q.chi.prod d) x = grp Q 1 x := by
    rw [grp_mul, U09b3Aux.one_apply]
    exact col_col Q d x
  have : grp Q (Q.chi.prod d * Q.chi.prod d) (v0 Q) = v0 Q := by rw [h, U09b3Aux.one_apply]
  exact fix_v0 Q this

theorem prod_inv (d : Bool) : (Q.chi.prod d)⁻¹ = Q.chi.prod d := inv_eq_of_mul_eq_one_left (prod_two Q d)

theorem gw_left (n : ℕ) : ∀ d, gw Q d (n + 1) = Q.chi.prod (fr d (n + 1)) * gw Q d n := by
  induction n with
  | zero => intro d; simp [gw, fr]
  | succ n ih =>
    intro d
    change gw Q (!d) (n + 1) * Q.chi.prod (!d) = Q.chi.prod (fr (!d) (n + 1)) * (gw Q (!d) n * Q.chi.prod (!d))
    rw [ih (!d), mul_assoc]

theorem gw_inv (n : ℕ) (d : Bool) : (gw Q d n)⁻¹ = gw Q (!fr d n) n := by
  induction n with
  | zero => simp [gw]
  | succ n ih =>
    rw [gw_left, mul_inv_rev, ih, prod_inv, fr_succ, Bool.not_not]
    rfl

theorem gw_pow (n : ℕ) : (gw Q false n)⁻¹ * gw Q true n = (Q.chi.prod true * Q.chi.prod false) ^ n := by
  induction n with
  | zero => simp [gw]
  | succ n ih =>
    have h1 : (gw Q true n)⁻¹ * gw Q false n = ((Q.chi.prod true * Q.chi.prod false) ^ n)⁻¹ := by rw [← ih]; group
    have h2 : Q.chi.prod true * ((Q.chi.prod true * Q.chi.prod false) ^ n)⁻¹ = (Q.chi.prod true * Q.chi.prod false) ^ n * Q.chi.prod true := by
      have h3 : SemiconjBy (Q.chi.prod true) (Q.chi.prod true * Q.chi.prod false)⁻¹ (Q.chi.prod true * Q.chi.prod false) := by
        unfold SemiconjBy
        rw [mul_inv_rev, prod_inv, prod_inv, ← mul_assoc]
      have := h3.pow_right n
      rw [inv_pow] at this
      exact this
    change (gw Q true n * Q.chi.prod true)⁻¹ * (gw Q false n * Q.chi.prod false) = _
    rw [mul_inv_rev, prod_inv, mul_assoc, ← mul_assoc (gw Q true n)⁻¹, h1, ← mul_assoc, h2, pow_succ, mul_assoc]

/-- The alternating words of `h` factors agree. -/
theorem gw_h (d : Bool) : gw Q d (hh Q) = gw Q true (hh Q) := by
  cases d
  · have h := gw_pow Q (hh Q)
    have h1 : (Q.chi.prod true * Q.chi.prod false) ^ hh Q = 1 := pow_orderOf_eq_one _
    rw [h1, inv_mul_eq_one] at h
    exact h
  · rfl

/-- The alternating word `w₀` of `h` factors. -/
noncomputable def W0 : Q.G := gw Q true (hh Q)

theorem W0_two : W0 Q * W0 Q = 1 := by
  have h := gw_inv Q (hh Q) true
  rw [gw_h Q (!fr true (hh Q))] at h
  exact mul_eq_one_iff_eq_inv.2 h.symm

theorem W0_comm (a : Bool) : W0 Q * Q.chi.prod a = Q.chi.prod (fr a (hh Q)) * W0 Q := by
  have h := gw_left Q (hh Q) (!a)
  change gw Q (!(!a)) (hh Q) * Q.chi.prod (!(!a)) = Q.chi.prod (fr (!(!a)) (hh Q)) * gw Q (!a) (hh Q) at h
  rw [Bool.not_not, gw_h, gw_h Q (!a)] at h
  exact h

/-- `e = -w₀`. -/
noncomputable def eo : (Q.B →₀ ℝ) →ₗ[ℝ] (Q.B →₀ ℝ) := -(grp Q (W0 Q))

theorem eo_apply (x : Q.B →₀ ℝ) : eo Q x = -grp Q (W0 Q) x := rfl

theorem eo_inv (x : Q.B →₀ ℝ) : eo Q (eo Q x) = x := by
  rw [eo_apply, eo_apply, map_neg, neg_neg, ← grp_mul, W0_two, U09b3Aux.one_apply]

theorem eo_bf (x y : Q.B →₀ ℝ) : bf Q (eo Q x) (eo Q y) = bf Q x y := by
  rw [eo_apply, eo_apply, neg_bf, bf_neg, neg_neg, bf_grp]

theorem eo_col (a : Bool) (x : Q.B →₀ ℝ) : col Q (fr a (hh Q)) (eo Q x) = eo Q (col Q a x) := by
  rw [eo_apply, eo_apply, map_neg, ← grp_mul, ← grp_mul, W0_comm]

/-- The walk of a root through its slices. -/
theorem walk (n : ℕ) : ∀ (d : Bool) (b : Q.B →₀ ℝ), IsPosRoot Q b → slc Q d b = n + 1 → P1MK.Fst Q (fr d n) (grp Q (gw Q d n) b) := by
  induction n with
  | zero =>
    intro d b hb h
    have h1 := slc_one Q hb h
    change P1MK.Fst Q d (grp Q 1 b)
    rwa [U09b3Aux.one_apply]
  | succ n ih =>
    intro d b hb h
    have hf : ¬ P1MK.Fst Q d b := by
      rintro ⟨j, hj, rfl⟩
      rw [slc_fst Q hj] at h
      omega
    have h1 := slc_ord Q hb hf
    have h2 := ih (!d) _ (ord_pos Q hb hf) (by omega)
    change P1MK.Fst Q (fr (!d) n) (grp Q (gw Q (!d) n * Q.chi.prod (!d)) b)
    rw [grp_mul]
    exact h2

/-- `e` permutes the simple roots; it keeps the colours for even `h` and exchanges them for odd `h`. -/
theorem eo_simple (i : Q.B) : ∃ k, eo Q (simpleRoot i) = simpleRoot k ∧ Q.chi.colour k = fr (Q.chi.colour i) (hh Q) := by
  obtain ⟨n, hn⟩ : ∃ n, hh Q = n + 1 := ⟨hh Q - 1, by have := hh_pos Q; omega⟩
  obtain ⟨k, hk, he⟩ := walk Q n (Q.chi.colour i) (simpleRoot i) (simple_pos Q i) (by rw [slc_snd Q rfl, hn])
  have h1 : grp Q (W0 Q) (simpleRoot i) = -simpleRoot k := by
    have h2 : W0 Q = gw Q (!Q.chi.colour i) (n + 1) := by rw [← hn, gw_h]; rfl
    rw [h2]
    change grp Q (gw Q (!(!Q.chi.colour i)) n * Q.chi.prod (!(!Q.chi.colour i))) (simpleRoot i) = _
    rw [Bool.not_not, grp_mul, ← he, ← map_neg]
    congr 1
    exact col_simple Q rfl
  refine ⟨k, by rw [eo_apply, h1, neg_neg], ?_⟩
  rw [hn, fr_succ]
  exact ne_iff.1 hk

/-- The permutation of the nodes. -/
noncomputable def pe (i : Q.B) : Q.B := (eo_simple Q i).choose

theorem pe_spec (i : Q.B) : eo Q (simpleRoot i) = simpleRoot (pe Q i) := (eo_simple Q i).choose_spec.1

theorem pe_colour (i : Q.B) : Q.chi.colour (pe Q i) = fr (Q.chi.colour i) (hh Q) := (eo_simple Q i).choose_spec.2

theorem pe_pe (i : Q.B) : pe Q (pe Q i) = i := by
  apply simple_inj Q
  rw [← pe_spec, ← pe_spec, eo_inv]

theorem eo_coord (x : Q.B →₀ ℝ) (i : Q.B) : (eo Q x) i = x (pe Q i) := by
  have hx : x = ∑ j, x j • (simpleRoot j : Q.B →₀ ℝ) := by
    ext k
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · rw [Finsupp.smul_apply, simple_self, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [Finsupp.smul_apply, simple_ne Q hj, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  conv_lhs => rw [hx]
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (pe Q i)]
  · rw [map_smul, pe_spec, pe_pe, Finsupp.smul_apply, simple_self, smul_eq_mul, mul_one]
  · intro j _ hj
    rw [map_smul, pe_spec, Finsupp.smul_apply, simple_ne Q (fun h => hj (by rw [← h, pe_pe])), smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem eo_pos {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) : IsPosRoot Q (eo Q b) := by
  have hr : eo Q b ∈ roots Q.cs := by
    have h1 := root_grp Q (W0 Q) hb.1
    rw [eo_apply]
    have h2 := root_grp Q (rootRefl Q.cs (grp Q (W0 Q) b)) h1
    have h3 := F44.Vert.rootRefl_apply Q.cs h1 (grp Q (W0 Q) b)
    change grp Q _ _ = _ - (2 * bf Q _ _) • _ at h3
    rw [h3, root_norm Q h1] at h2
    convert h2 using 1
    module
  exact ⟨hr, fun i => by rw [eo_coord]; exact hb.2 _⟩

theorem bf_ext {u v : Q.B →₀ ℝ} (h : ∀ i, bf Q (simpleRoot i) u = bf Q (simpleRoot i) v) : u = v := by
  obtain ⟨C, hC, hc, _⟩ := P1MK.pure Q 1 le_rfl _ true ∅ ⟨by simp, by simp⟩ rfl
  rw [← sub_eq_zero]
  refine perp_full Q 1 hC hc fun y _ => ?_
  rw [bf_comm, bf_expand]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sub_eq_add_neg, bf_add, bf_neg, h i, add_neg_cancel, mul_zero]

theorem eo_L (d : Bool) (x : Q.B →₀ ℝ) : L Q (fr d (hh Q)) (eo Q x) = eo Q (L Q d x) := by
  refine bf_ext Q fun i => ?_
  have h1 : bf Q (simpleRoot i) (eo Q (L Q d x)) = bf Q (simpleRoot (pe Q i)) (L Q d x) := by
    rw [← eo_bf Q (simpleRoot i), eo_inv, pe_spec]
  rw [h1, L_pair, L_pair, eo_coord, pe_colour]
  have h2 : (fr (Q.chi.colour i) (hh Q) = d) ↔ (Q.chi.colour i = fr d (hh Q)) := by
    constructor
    · rintro rfl; rw [fr_fr]
    · intro h; rw [h, fr_fr]
  simp only [h2]

theorem eo_fst {d : Bool} {b : Q.B →₀ ℝ} : P1MK.Fst Q (fr d (hh Q)) (eo Q b) ↔ P1MK.Fst Q d b := by
  have key {d : Bool} {b : Q.B →₀ ℝ} (h : P1MK.Fst Q d b) : P1MK.Fst Q (fr d (hh Q)) (eo Q b) := by
    obtain ⟨j, hj, rfl⟩ := h
    refine ⟨pe Q j, ?_, pe_spec Q j⟩
    rw [pe_colour]
    intro h
    apply hj
    have := congrArg (fun a => fr a (hh Q)) h
    simpa [fr_fr] using this
  refine ⟨fun h => ?_, key⟩
  have := key h
  rwa [fr_fr, eo_inv] at this

theorem eo_E (d : Bool) (a b : Q.B →₀ ℝ) : E Q (fr d (hh Q)) (eo Q a) (eo Q b) = E Q d a b := by
  unfold E
  rw [eo_L, eo_col, eo_bf]

end Word

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

section Maps

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- `b` is a simple root of the second class of the frame `d`. -/
def Sn (d : Bool) (b : Q.B →₀ ℝ) : Prop := ∃ i, Q.chi.colour i = d ∧ b = simpleRoot i

theorem sn_iff {d : Bool} {b : Q.B →₀ ℝ} : Sn Q d b ↔ P1MK.Fst Q (!d) b := by
  unfold Sn P1MK.Fst
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨i, by rw [hi]; cases d <;> simp, h⟩
  · rintro ⟨i, hi, h⟩; exact ⟨i, by simpa using ne_iff.1 hi, h⟩

/-- The half-step on pairs. -/
noncomputable def HS (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) :=
  (H Q m d v.1, if v.1.2 = 0 ∨ (P1MK.Fst Q d v.1.1 ∧ 2 ≤ v.1.2 ∧ v.1.2 ≤ m) then -v.2 else v.2)

/-- The reflection `S` on pairs, in the frame `d`. -/
noncomputable def SS (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) :=
  if v.1.2 = m + 1 then v
  else if Sn Q d v.1.1 then ((v.1.1, m - v.1.2), if v.1.2 = 0 ∨ v.1.2 = m then -v.2 else v.2)
  else ((col Q d v.1.1, m + 1 - v.1.2), -v.2)

/-- The rotation `R` on pairs, in the frame `d`. -/
noncomputable def RR (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) :=
  if v.1.2 = 0 then ((v.1.1, 1), -v.2)
  else if v.1.2 < m then ((v.1.1, v.1.2 + 1), v.2)
  else if P1MK.Fst Q d v.1.1 then (if v.1.2 = m then ((v.1.1, m + 1), -v.2) else ((col Q d v.1.1, 1), v.2))
  else if Sn Q d (col Q (!d) v.1.1) then ((col Q (!d) v.1.1, 0), v.2) else ((col Q d (col Q (!d) v.1.1), 1), v.2)

/-- `e` on pairs, with the point negated. -/
noncomputable def RO (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) := ((eo Q v.1.1, v.1.2), -v.2)

/-- `n` half-steps from the frame `d`. -/
noncomputable def hit : ℕ → Bool → ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ) → ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)
  | 0, _, v => v
  | n + 1, d, v => hit n (!d) (HS Q m d v)

theorem hit_right (n : ℕ) : ∀ d v, hit Q m (n + 1) d v = HS Q m (fr d n) (hit Q m n d v) := by
  induction n with
  | zero => intro d v; rfl
  | succ n ih => intro d v; exact ih (!d) _

theorem hit_lab (n : ℕ) : ∀ d v, Lab Q m d v.1 → Lab Q m (fr d n) (hit Q m n d v).1 := by
  induction n with
  | zero => intro d v h; exact h
  | succ n ih => intro d v h; exact ih (!d) _ (H_mem Q m h)

variable {Q m}

theorem HS_zero (d : Bool) (b p : Q.B →₀ ℝ) : HS Q m d ((b, 0), p) = ((b, m + 1), -p) := by
  unfold HS; rw [H_zero]; simp

theorem HS_fst {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {c : ℕ} (hc : 1 ≤ c) (p : Q.B →₀ ℝ) :
    HS Q m d ((simpleRoot j, c), p) = ((simpleRoot j, c - 1), if 2 ≤ c ∧ c ≤ m then -p else p) := by
  unfold HS
  rw [H_fst Q m hj hc]
  dsimp only
  have h1 : (c = 0 ∨ P1MK.Fst Q d (simpleRoot j) ∧ 2 ≤ c ∧ c ≤ m) ↔ (2 ≤ c ∧ c ≤ m) := by
    constructor
    · rintro (h | h)
      · omega
      · exact h.2
    · intro h; exact Or.inr ⟨⟨j, hj, rfl⟩, h⟩
  simp only [h1]

theorem HS_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ P1MK.Fst Q d b) {c : ℕ} (hc : 1 ≤ c) (p : Q.B →₀ ℝ) : HS Q m d ((b, c), p) = ((col Q (!d) b, c), p) := by
  unfold HS
  rw [H_ord Q m hb hc]
  dsimp only
  rw [ite_eq_right (by rintro (h | h); · omega
                       · exact hb h.1)]

theorem SS_last (d : Bool) (b p : Q.B →₀ ℝ) : SS Q m d ((b, m + 1), p) = ((b, m + 1), p) := by unfold SS; rw [ite_eq_left rfl]

theorem SS_snd {d : Bool} {b : Q.B →₀ ℝ} (hb : Sn Q d b) {c : ℕ} (hc : c ≤ m) (p : Q.B →₀ ℝ) :
    SS Q m d ((b, c), p) = ((b, m - c), if c = 0 ∨ c = m then -p else p) := by
  unfold SS
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left hb]

theorem SS_ord {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ Sn Q d b) {c : ℕ} (hc : c ≤ m) (p : Q.B →₀ ℝ) : SS Q m d ((b, c), p) = ((col Q d b, m + 1 - c), -p) := by
  unfold SS
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right hb]

theorem RR_zero (d : Bool) (b p : Q.B →₀ ℝ) : RR Q m d ((b, 0), p) = ((b, 1), -p) := by unfold RR; rw [ite_eq_left rfl]

theorem RR_mid (d : Bool) (b p : Q.B →₀ ℝ) {c : ℕ} (h1 : 1 ≤ c) (h2 : c < m) : RR Q m d ((b, c), p) = ((b, c + 1), p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left h2]

theorem RR_fst_m {d : Bool} {b : Q.B →₀ ℝ} (hb : P1MK.Fst Q d b) (hm : 1 ≤ m) (p : Q.B →₀ ℝ) : RR Q m d ((b, m), p) = ((b, m + 1), -p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb, ite_eq_left rfl]

theorem RR_fst_last {d : Bool} {b : Q.B →₀ ℝ} (hb : P1MK.Fst Q d b) (p : Q.B →₀ ℝ) : RR Q m d ((b, m + 1), p) = ((col Q d b, 1), p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb, ite_eq_right (by omega)]

theorem RR_ord_m {d : Bool} {b : Q.B →₀ ℝ} (hb : ¬ P1MK.Fst Q d b) (hm : 1 ≤ m) (p : Q.B →₀ ℝ) :
    RR Q m d ((b, m), p) = if Sn Q d (col Q (!d) b) then ((col Q (!d) b, 0), p) else ((col Q d (col Q (!d) b), 1), p) := by
  unfold RR
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hb]

theorem snd_not_fst {d : Bool} {i : Q.B} (hi : Q.chi.colour i = d) : ¬ P1MK.Fst Q d (simpleRoot i) := by
  rintro ⟨j, hj, he⟩
  exact hj (simple_inj Q he ▸ hi)

theorem fst_bb {d : Bool} {b : Q.B →₀ ℝ} : P1MK.Fst Q (!d) b ↔ Sn Q d b := (sn_iff Q).symm

theorem sn_bb {d : Bool} {b : Q.B →₀ ℝ} : Sn Q (!d) b ↔ P1MK.Fst Q d b := by rw [sn_iff, Bool.not_not]

/-- `R H = H R`. -/
theorem RH (hm : 1 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : RR Q m (!d) (HS Q m d v) = HS Q m d (RR Q m d v) := by
  obtain ⟨x, p⟩ := v
  rcases lab_cases Q m hv with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · have hf : P1MK.Fst Q (!d) (simpleRoot i) := fst_bb.2 ⟨i, hi, rfl⟩
    rw [HS_zero, RR_fst_last hf, RR_zero, HS_ord (snd_not_fst hi) le_rfl]
  · have hf : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    have hnf : ¬ P1MK.Fst Q (!d) (simpleRoot j) := snd_not_fst (ne_iff.1 hj)
    rw [HS_fst hj h1]
    rcases Nat.lt_or_ge c m with hc | hc
    · rw [RR_mid _ _ _ h1 hc, HS_fst hj (by omega), ite_eq_left (show 2 ≤ c + 1 ∧ c + 1 ≤ m by omega), Nat.add_sub_cancel]
      by_cases hc1 : c = 1
      · subst hc1
        rw [Nat.sub_self, RR_zero, ite_eq_right (by omega)]
      · rw [RR_mid _ _ _ (by omega) (by omega), ite_eq_left (by omega), Nat.sub_add_cancel h1]
    · rcases hc.eq_or_lt with hc | hc
      · subst hc
        rw [RR_fst_m hf hm, HS_fst hj (by omega), ite_eq_right (show ¬ (2 ≤ m + 1 ∧ m + 1 ≤ m) by omega), Nat.add_sub_cancel]
        by_cases hm1 : m = 1
        · subst hm1
          rw [Nat.sub_self, RR_zero, ite_eq_right (by omega)]
        · rw [RR_mid _ _ _ (by omega) (by omega), ite_eq_left (by omega), Nat.sub_add_cancel h1]
      · obtain rfl : c = m + 1 := by omega
        rw [RR_fst_last hf, Nat.add_sub_cancel, ite_eq_right (by omega), RR_ord_m hnf hm, Bool.not_not]
        by_cases hs : P1MK.Fst Q d (col Q d (simpleRoot j))
        · rw [ite_eq_left (sn_bb.2 hs)]
          obtain ⟨k, hk, he⟩ := hs
          rw [he, HS_fst hk le_rfl]
          simp
        · rw [ite_eq_right (fun h => hs (sn_bb.1 h)), HS_ord hs le_rfl]
  · have hb' := ord_not Q (d := d) hb
    rw [HS_ord hf h1]
    rcases Nat.lt_or_ge c m with hc | hc
    · rw [RR_mid _ _ _ h1 hc, RR_mid _ _ _ h1 hc, HS_ord hf (by omega)]
    · obtain rfl : c = m := by omega
      rw [RR_ord_m hf hm]
      by_cases hs : Sn Q d (col Q (!d) b)
      · rw [ite_eq_left hs, RR_fst_m (fst_bb.2 hs) hm, HS_zero]
      · rw [ite_eq_right hs, RR_ord_m (fun h => hs (fst_bb.1 h)) hm, Bool.not_not]
        by_cases hy : P1MK.Fst Q d (col Q d (col Q (!d) b))
        · rw [ite_eq_left (sn_bb.2 hy)]
          obtain ⟨k, hk, he⟩ := hy
          rw [he, HS_fst hk le_rfl]
          simp
        · rw [ite_eq_right (fun h => hy (sn_bb.1 h)), HS_ord hy le_rfl]

/-- `e` commutes with the half-step. -/
theorem HRO (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : HS Q m (fr d (hh Q)) (RO Q v) = RO Q (HS Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  unfold HS RO H
  dsimp only
  simp only [eo_fst]
  by_cases h0 : c = 0
  · simp [h0]
  · simp only [h0, if_false, false_or]
    by_cases hf : P1MK.Fst Q d b
    · simp only [hf, if_true, true_and]
      split_ifs <;> simp
    · simp only [hf, if_false, false_and]
      rw [← fr_not, eo_col]

/-- Ordinary half-steps. -/
theorem hit_walk (n : ℕ) : ∀ (d : Bool) (b p : Q.B →₀ ℝ) (c : ℕ), 1 ≤ c → IsPosRoot Q b → slc Q d b = n + 1 → hit Q m n d ((b, c), p) = ((grp Q (gw Q d n) b, c), p) := by
  induction n with
  | zero =>
    intro d b p c _ _ _
    change ((b, c), p) = ((grp Q 1 b, c), p)
    rw [U09b3Aux.one_apply]
  | succ n ih =>
    intro d b p c hc hb h
    have hf : ¬ P1MK.Fst Q d b := by
      rintro ⟨j, hj, rfl⟩
      rw [slc_fst Q hj] at h
      omega
    have h1 := slc_ord Q hb hf
    change hit Q m n (!d) (HS Q m d ((b, c), p)) = ((grp Q (gw Q (!d) n * Q.chi.prod (!d)) b, c), p)
    rw [HS_ord hf hc, ih (!d) _ p c hc (ord_pos Q hb hf) (by omega), grp_mul]

theorem gw_simple {d : Bool} {j : Q.B} (hj : Q.chi.colour j ≠ d) {n : ℕ} (hn : hh Q = n + 1) : grp Q (gw Q (!d) n) (simpleRoot j) = eo Q (simpleRoot j) := by
  rw [eo_apply, show W0 Q = gw Q d (n + 1) by rw [← hn, gw_h]; rfl]
  change _ = -grp Q (gw Q (!d) n * Q.chi.prod (!d)) (simpleRoot j)
  rw [grp_mul, ← map_neg]
  congr 1
  have : col Q (!d) (simpleRoot j) = -simpleRoot j := col_simple Q (ne_iff.1 hj)
  change _ = -(col Q (!d) (simpleRoot j))
  rw [this, neg_neg]

/-- `R H^h = e`. -/
theorem RHh (hm : 2 ≤ m) (N : ℕ) : ∀ (d : Bool) (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)), Lab Q m d v.1 →
    (if P1MK.pos Q d v.1 ≤ hh Q + 1 then hh Q + 1 - P1MK.pos Q d v.1 else m * hh Q + 2 - P1MK.pos Q d v.1 + hh Q + 1) = N →
    RR Q m (fr d (hh Q)) (hit Q m (hh Q) d v) = RO Q v := by
  have hh0 := hh_pos Q
  have hmh : 2 * hh Q ≤ m * hh Q := Nat.mul_le_mul_right _ hm
  induction N with
  | zero =>
    intro d v hv hN
    have hp : P1MK.pos Q d v.1 = hh Q + 1 := by
      split_ifs at hN <;> omega
    obtain ⟨⟨b, c⟩, p⟩ := v
    obtain ⟨j, hj, he⟩ : ∃ j, Q.chi.colour j ≠ d ∧ (b, c) = (simpleRoot j, 2) := by
      have hb := lab_pos Q m hv
      obtain ⟨h1, h2, _⟩ := slc_spec Q hb d
      dsimp only at hp hb h1 h2
      have hc0 : c ≠ 0 := fun h => by have := (pos_zero Q m hv).2 h; dsimp only at this; omega
      unfold P1MK.pos at hp
      dsimp only at hp
      rw [ite_eq_right hc0] at hp
      obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
      rw [Nat.add_sub_cancel] at hp
      have ht : t = 1 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · obtain rfl : t = 0 := by omega
          omega
        · have := Nat.mul_le_mul_right (hh Q) (show 2 ≤ t by omega)
          omega
      subst ht
      obtain ⟨j, hj, he⟩ := slc_one Q hb (show slc Q d b = 1 by omega)
      exact ⟨j, hj, by rw [he]⟩
    rw [he]
    obtain ⟨n, hn⟩ : ∃ n, hh Q = n + 1 := ⟨hh Q - 1, by omega⟩
    have h1 : hit Q m (hh Q) d ((simpleRoot j, 2), p) = ((eo Q (simpleRoot j), 1), -p) := by
      rw [hn]
      change hit Q m n (!d) (HS Q m d ((simpleRoot j, 2), p)) = _
      rw [HS_fst hj (by omega), ite_eq_left (by omega), hit_walk n (!d) _ _ _ le_rfl (simple_pos Q j) (by rw [slc_snd Q (ne_iff.1 hj), hn]), gw_simple hj hn]
    rw [h1, RR_mid _ _ _ le_rfl (by omega)]
    rfl
  | succ N ih =>
    intro d v hv hN
    obtain ⟨e, rfl⟩ : ∃ e, d = !e := ⟨!d, by simp⟩
    obtain ⟨y, p⟩ := v
    obtain ⟨x, hx, rfl⟩ := exists_H Q m hv
    obtain ⟨q, hq⟩ : ∃ q, HS Q m e (x, q) = (H Q m e x, p) := by
      by_cases h : x.2 = 0 ∨ (P1MK.Fst Q e x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m)
      · exact ⟨-p, by unfold HS; rw [ite_eq_left h, neg_neg]⟩
      · exact ⟨p, by unfold HS; rw [ite_eq_right h]⟩
    have hpx := pos_le Q m hx
    have hpos : (x.2 = 0 → P1MK.pos Q e x = 0 ∧ P1MK.pos Q (!e) (H Q m e x) = m * hh Q + 1) ∧ (x.2 ≠ 0 → P1MK.pos Q (!e) (H Q m e x) + 1 = P1MK.pos Q e x) :=
      ⟨fun h => ⟨(pos_zero Q m hx).2 h, pos_last Q m (H_mem Q m hx) (by unfold H; rw [ite_eq_left h])⟩, fun h => pos_H Q m hx h⟩
    have h1 := ih e (x, q) hx (by
      dsimp only at hN ⊢
      by_cases h0 : x.2 = 0
      · obtain ⟨h2, h3⟩ := hpos.1 h0
        rw [h3] at hN
        rw [h2]
        split_ifs at hN ⊢ <;> omega
      · have h2 := hpos.2 h0
        split_ifs at hN ⊢ <;> omega)
    rw [← hq]
    have h2 : hit Q m (hh Q) (!e) (HS Q m e (x, q)) = HS Q m (fr e (hh Q)) (hit Q m (hh Q) e (x, q)) := by
      rw [← hit_right]
      rfl
    rw [h2, fr_not, RH (by omega) (hit_lab Q m _ e _ hx), h1, HRO]

theorem RHh' (hm : 2 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : RR Q m (fr d (hh Q)) (hit Q m (hh Q) d v) = RO Q v :=
  RHh hm _ d v hv rfl

theorem RO_lab {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : Lab Q m (fr d (hh Q)) (RO Q v).1 := by
  rcases hv with ⟨h, h1, h2⟩ | ⟨h0, i, hi, h⟩ | ⟨h0, h⟩
  · exact Or.inl ⟨eo_pos Q h, h1, h2⟩
  · refine Or.inr (Or.inl ⟨h0, pe Q i, by rw [pe_colour, hi], ?_⟩)
    change eo Q v.1.1 = _
    rw [h, pe_spec]
  · exact Or.inr (Or.inr ⟨h0, (eo_fst Q).2 h⟩)

end Maps

end HXR3EVENAux

namespace HXR3EVENAux

open F1 F16 F18 HXRF DIMC F16.Glue P1MK SHL

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section Iter

open Classical

variable (Q : CoxFactor) (m : ℕ)

/-- The label after `n` half-steps. -/
noncomputable def Hl : ℕ → Bool → (Q.B →₀ ℝ) × ℕ → (Q.B →₀ ℝ) × ℕ
  | 0, _, x => x
  | n + 1, d, x => Hl n (!d) (H Q m d x)

/-- The sign of one half-step. -/
noncomputable def ηs (d : Bool) (x : (Q.B →₀ ℝ) × ℕ) : ℝ := if x.2 = 0 ∨ (P1MK.Fst Q d x.1 ∧ 2 ≤ x.2 ∧ x.2 ≤ m) then -1 else 1

/-- The sign after `n` half-steps. -/
noncomputable def sg' : ℕ → Bool → (Q.B →₀ ℝ) × ℕ → ℝ
  | 0, _, _ => 1
  | n + 1, d, x => sg' n (!d) (H Q m d x) * ηs Q m d x

theorem hit_eq (n : ℕ) : ∀ d x p, hit Q m n d (x, p) = (Hl Q m n d x, sg' Q m n d x • p) := by
  induction n with
  | zero => intro d x p; exact Prod.ext rfl (one_smul _ _).symm
  | succ n ih =>
    intro d x p
    change hit Q m n (!d) (HS Q m d (x, p)) = (Hl Q m n (!d) (H Q m d x), (sg' Q m n (!d) (H Q m d x) * ηs Q m d x) • p)
    have h : HS Q m d (x, p) = (H Q m d x, ηs Q m d x • p) := by
      unfold HS ηs
      dsimp only
      split_ifs <;> simp
    rw [h, ih, smul_smul]

/-- The half-step on vectors, with the exact sign. -/
theorem turnS (hm : 1 ≤ m) {d : Bool} {C : Finset ((Q.B →₀ ℝ) × ℕ)} (hC : Face Q m d C) :
    ∃ w : Q.G, ∀ x ∈ C, vec Q m (!d) (H Q m d x) = ηs Q m d x • grp Q w (vec Q m d x) := by
  let I := Finset.univ.filter fun i : Q.B => Q.chi.colour i = d ∧ (simpleRoot i, 0) ∉ C
  have hI (i : Q.B) (hi : i ∈ I) : Q.chi.colour i = d := (Finset.mem_filter.1 hi).2.1
  have comm : (↑I : Set Q.B).Pairwise (Function.onFun Commute Q.cs.simple) :=
    fun i hi j hj _ => Q.chi.comm i j ((hI i hi).trans (hI j hj).symm)
  let w := I.noncommProd Q.cs.simple comm
  have act (x : Q.B →₀ ℝ) : grp Q w x = x - ∑ i ∈ I, (2 * bf Q x (simpleRoot i)) • simpleRoot i :=
    U09b2Aux.colour_sum Q d I hI comm x
  have fixL (y : Q.B →₀ ℝ) (h : ∀ i ∈ I, y i = 0) : grp Q w (L Q d y) = L Q d y := by
    rw [act, Finset.sum_eq_zero, sub_zero]
    intro i hi
    rw [bf_comm, L_pair, ite_eq_left (hI i hi), h i hi]
    simp
  have fixFst {j : Q.B} (hj : Q.chi.colour j ≠ d) : grp Q w (L Q d (simpleRoot j)) = L Q d (simpleRoot j) :=
    fixL _ fun i hi => simple_ne Q fun he => hj (he ▸ hI i hi)
  have full {b : Q.B →₀ ℝ} {c : ℕ} (hb : (b, c) ∈ C) (hc : 1 ≤ c) : col Q d (L Q d b) = grp Q w (L Q d b) := by
    have hp : col Q d (L Q d b) = L Q d b -
        ∑ i ∈ Finset.univ.filter (fun i => Q.chi.colour i = d), (2 * bf Q (L Q d b) (simpleRoot i)) • simpleRoot i :=
      U09b2Aux.colour_sum Q d _ (fun i hi => (Finset.mem_filter.1 hi).2) _ _
    rw [hp, act]
    congr 1
    symm
    apply Finset.sum_subset
    · exact fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, hI i hi⟩
    · intro i hi hiI
      have hid := (Finset.mem_filter.1 hi).2
      have hif : (simpleRoot i, 0) ∈ C := by
        by_contra hn
        exact hiI (Finset.mem_filter.2 ⟨Finset.mem_univ _, hid, hn⟩)
      have h0 := (vec_perp Q m _ _).1 (zero_perp Q m hid hC hif hb (fun he => by have := congrArg Prod.snd he; dsimp only at this; omega))
      rw [bf_comm, h0]
      simp
  have vmid (e : Bool) (b : Q.B →₀ ℝ) {c : ℕ} (h : 1 ≤ c ∧ c ≤ m) : vec Q m e (b, c) = L Q e b := by unfold vec; rw [ite_eq_left h]
  have vend (e : Bool) (b : Q.B →₀ ℝ) {c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ m)) : vec Q m e (b, c) = -L Q e b := by unfold vec; rw [ite_eq_right h]
  refine ⟨w, fun x hx => ?_⟩
  rcases lab_cases Q m (hC.1 x hx) with ⟨i, hi, rfl⟩ | ⟨j, c, hj, h1, h2, rfl⟩ | ⟨b, c, hb, hf, h1, h2, rfl⟩
  · have hfix : grp Q w (L Q d (simpleRoot i)) = L Q d (simpleRoot i) :=
      fixL _ fun l hl => simple_ne Q fun he => (Finset.mem_filter.1 hl).2.2 (he ▸ hx)
    have e1 : ηs Q m d (simpleRoot i, 0) = -1 := by unfold ηs; rw [ite_eq_left (Or.inl rfl)]
    rw [H_zero, vend _ _ (by omega), vend _ _ (by omega), e1, map_neg, hfix, L_not, neg_one_smul]
  · have hfj : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    rw [H_fst Q m hj h1]
    by_cases hc1 : c = 1
    · subst hc1
      have e1 : ηs Q m d (simpleRoot j, 1) = 1 := by unfold ηs; dsimp only; rw [ite_eq_right (by omega)]
      rw [vend _ _ (by omega), vmid _ _ ⟨le_rfl, hm⟩, e1, fixFst hj, L_not, neg_neg, one_smul]
    · by_cases hc2 : c = m + 1
      · subst hc2
        have e1 : ηs Q m d (simpleRoot j, m + 1) = 1 := by unfold ηs; dsimp only; rw [ite_eq_right (by omega)]
        rw [vmid _ _ (by omega), vend _ _ (by omega), e1, map_neg, fixFst hj, L_not, one_smul]
      · have e1 : ηs Q m d (simpleRoot j, c) = -1 := by unfold ηs; dsimp only; rw [ite_eq_left (Or.inr ⟨hfj, by omega, by omega⟩)]
        rw [vmid _ _ (by omega), vmid _ _ (by omega), e1, fixFst hj, L_not, neg_one_smul]
  · have e1 : ηs Q m d (b, c) = 1 := by
      unfold ηs
      dsimp only
      refine ite_eq_right fun h => ?_
      rcases h with h | h
      · omega
      · exact hf h.1
    rw [H_ord Q m hf h1, vmid _ _ ⟨h1, h2⟩, vmid _ _ ⟨h1, h2⟩, e1, one_smul, L_col, full hx h1]

/-- `n` half-steps on a face: labels, vectors, signs. -/
theorem Hl_face (hm : 1 ≤ m) (n : ℕ) : ∀ (d : Bool) (h : Finset ((Q.B →₀ ℝ) × ℕ)), Face Q m d h →
    Face Q m (fr d n) (h.image (Hl Q m n d)) ∧ ∃ Ξ : Q.G, ∀ x ∈ h, vec Q m (fr d n) (Hl Q m n d x) = sg' Q m n d x • grp Q Ξ (vec Q m d x) := by
  induction n with
  | zero =>
    intro d h hf
    have h1 : h.image (Hl Q m 0 d) = h := by
      conv_rhs => rw [← Finset.image_id (s := h)]
      rfl
    refine ⟨by rw [h1]; exact hf, 1, fun x _ => ?_⟩
    rw [U09b3Aux.one_apply]
    exact (one_smul _ _).symm
  | succ n ih =>
    intro d h hf
    obtain ⟨h1, Ξ, h2⟩ := ih (!d) _ ((face_H Q m hf.1).1 hf)
    obtain ⟨w, hw⟩ := turnS Q m hm hf
    refine ⟨?_, Ξ * w, fun x hx => ?_⟩
    · rw [Finset.image_image] at h1
      exact h1
    · have h3 := h2 _ (Finset.mem_image_of_mem (H Q m d) hx)
      change vec Q m (fr (!d) n) (Hl Q m n (!d) (H Q m d x)) = (sg' Q m n (!d) (H Q m d x) * ηs Q m d x) • grp Q (Ξ * w) (vec Q m d x)
      rw [h3, hw x hx, map_smul, smul_smul, grp_mul]

/-- Every face of the last frame comes from a face of the first frame. -/
theorem Hl_surj (n : ℕ) : ∀ (d : Bool) (g : Finset ((Q.B →₀ ℝ) × ℕ)), Face Q m (fr d n) g → ∃ h, Face Q m d h ∧ h.image (Hl Q m n d) = g := by
  induction n with
  | zero =>
    intro d g hg
    refine ⟨g, hg, ?_⟩
    conv_rhs => rw [← Finset.image_id (s := g)]
    rfl
  | succ n ih =>
    intro d g hg
    obtain ⟨g1, h1, h2⟩ := ih (!d) g hg
    refine ⟨g1.image (Hi Q m d), ?_, ?_⟩
    · have hl : ∀ y ∈ g1.image (Hi Q m d), Lab Q m d y := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
        exact (Hi_spec Q m (h1.1 z hz)).1
      rw [face_H Q m hl, Finset.image_image]
      have : g1.image (H Q m d ∘ Hi Q m d) = g1 := by
        conv_rhs => rw [← Finset.image_id (s := g1)]
        exact Finset.image_congr fun z hz => (Hi_spec Q m (h1.1 z hz)).2
      rw [this]
      exact h1
    · rw [Finset.image_image, ← h2]
      refine Finset.image_congr fun z hz => ?_
      change Hl Q m n (!d) (H Q m d (Hi Q m d z)) = _
      rw [(Hi_spec Q m (h1.1 z hz)).2]

end Iter

section Bridge

open Classical

/-- The colouring `χ` seen in the frame `d` of `Q`: the second class of the frame is `K`. -/
structure Rl (Q : CoxFactor) (d : Bool) (χ : Bicolouring Q.cs) : Prop where
  col : ∀ i, Q.chi.colour i = d ↔ χ.colour i = false
  k : Q.chi.prod d = χ.prod false
  j : Q.chi.prod (!d) = χ.prod true

variable (Q : CoxFactor) (m : ℕ) {d : Bool} {χ : Bicolouring Q.cs} (hr : Rl Q d χ)

/-- The factor with the colouring `K`-first in the frame `true`. -/
noncomputable abbrev Qx (Q : CoxFactor) (χ : Bicolouring Q.cs) : CoxFactor := { Q with chi := P1MKB.swapC χ }

include hr in
theorem qx_col (i : Q.B) : (Qx Q χ).chi.colour i = true ↔ Q.chi.colour i = d := by
  rw [hr.col]
  change (!χ.colour i) = true ↔ _
  simp

include hr in
theorem qx_lab (x : (Q.B →₀ ℝ) × ℕ) : Lab (Qx Q χ) m true x ↔ Lab Q m d x := by
  have h1 := qx_col Q hr
  unfold Lab P1MK.Fst
  simp only [Ne, h1]
  rfl

include hr in
theorem qx_L (b : Q.B →₀ ℝ) : L (Qx Q χ) true b = L Q d b := by
  refine bf_ext Q fun i => ?_
  have h1 := L_pair (Qx Q χ) true i b
  have h2 := L_pair Q d i b
  have h3 := qx_col Q hr i
  rw [h2]
  refine h1.trans ?_
  simp only [h3]

include hr in
theorem qx_vec (x : (Q.B →₀ ℝ) × ℕ) : vec (Qx Q χ) m true x = vec Q m d x := by
  unfold vec
  rw [qx_L Q hr]

include hr in
theorem qx_E (a b : Q.B →₀ ℝ) : E (Qx Q χ) true a b = E Q d a b := by
  have h1 : (Qx Q χ).chi.prod true = Q.chi.prod d := (P1MKB.swapC_prod χ true).trans hr.k.symm
  unfold E
  rw [qx_L Q hr]
  have h2 : col (Qx Q χ) true (L Q d b) = col Q d (L Q d b) := by
    change CoxeterSystem.geometricRepresentation Q.cs ((Qx Q χ).chi.prod true) _ = CoxeterSystem.geometricRepresentation Q.cs (Q.chi.prod d) _
    rw [h1]
  rw [h2]
  rfl

include hr in
theorem qx_face (h : Finset ((Q.B →₀ ℝ) × ℕ)) : Face (Qx Q χ) m true h ↔ Face Q m d h := by
  unfold Face P1MK.Rel
  simp only [qx_lab Q m hr, qx_E Q hr]

/-- The point vertex of a pair. -/
noncomputable def cv (v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)) : FUSS.FussVtx Q.B := ⟨(icode Q m v.1).1, (icode Q m v.1).2, v.2⟩

include hr in
theorem mem_cpfL_d (hm : 1 ≤ m) (t : Finset (FUSS.FussVtx Q.B)) :
    t ∈ P1OF.cpfL Q.cs χ m ↔ ∃ g z, Face Q m d g ∧ t = g.image fun y => cv Q m (y, grp Q z (vec Q m d y)) := by
  have h := mem_cpfL (Qx Q χ) (χ := χ) rfl hm t
  refine h.trans ?_
  constructor
  · rintro ⟨g, z, hg, rfl⟩
    refine ⟨g, z, (qx_face Q m hr g).1 hg, Finset.image_congr fun y _ => ?_⟩
    unfold vx cv
    dsimp only
    rw [qx_vec Q m hr]
    rfl
  · rintro ⟨g, z, hg, rfl⟩
    refine ⟨g, z, (qx_face Q m hr g).2 hg, Finset.image_congr fun y _ => ?_⟩
    unfold vx cv
    dsimp only
    rw [qx_vec Q m hr]
    rfl

variable {Q m}

theorem icode_pos {b : Q.B →₀ ℝ} {c : ℕ} (h : 1 ≤ c ∧ c ≤ m) : icode Q m (b, c) = (b, c) := by unfold icode; rw [ite_eq_left h]

theorem icode_end {b : Q.B →₀ ℝ} {c : ℕ} (h : ¬ (1 ≤ c ∧ c ≤ m)) : icode Q m (b, c) = (-b, 1) := by unfold icode; rw [ite_eq_right h]

theorem icode_inj_d {d : Bool} {x y : (Q.B →₀ ℝ) × ℕ} (hx : Lab Q m d x) (hy : Lab Q m d y) (h : icode Q m x = icode Q m y) : x = y := by
  obtain ⟨b, c⟩ := x
  obtain ⟨b', c'⟩ := y
  have p1 := lab_pos Q m hx
  have p2 := lab_pos Q m hy
  have q1 := lab_le Q m hx
  have q2 := lab_le Q m hy
  dsimp only at p1 p2 q1 q2
  by_cases h1 : 1 ≤ c ∧ c ≤ m <;> by_cases h2 : 1 ≤ c' ∧ c' ≤ m
  · rwa [icode_pos h1, icode_pos h2] at h
  · rw [icode_pos h1, icode_end h2] at h
    have h3 : b = -b' := congrArg Prod.fst h
    exact (not_both Q p2 (h3 ▸ p1)).elim
  · rw [icode_end h1, icode_pos h2] at h
    have h3 : -b = b' := congrArg Prod.fst h
    exact (not_both Q p1 (h3 ▸ p2)).elim
  · rw [icode_end h1, icode_end h2] at h
    have h3 : b = b' := neg_injective (congrArg Prod.fst h)
    subst h3
    have key {c c' : ℕ} (hx : Lab Q m d (b, c)) (hy : Lab Q m d (b, c')) (h1 : c = 0) (h2 : c' = m + 1) : False := by
      rcases hx with ⟨_, h, _⟩ | ⟨_, i, hi, he⟩ | ⟨h, _⟩
      · dsimp only at h; omega
      · rcases hy with ⟨_, _, h⟩ | ⟨h, _⟩ | ⟨_, j, hj, he'⟩
        · dsimp only at h; omega
        · dsimp only at h; omega
        · exact hj (simple_inj Q (he'.symm.trans he) ▸ hi)
      · dsimp only at h; omega
    by_cases h3 : c = 0
    · by_cases h4 : c' = 0
      · rw [h3, h4]
      · exact (key hx hy h3 (by omega)).elim
    · by_cases h4 : c' = 0
      · exact (key hy hx h4 (by omega)).elim
      · rw [show c = c' by omega]

theorem npos {b : Q.B →₀ ℝ} (hb : IsPosRoot Q b) (i : Q.B) : b ≠ -simpleRoot i := fun he => neg_not_pos Q i (he ▸ hb)

include hr in
theorem k_iff {i : Q.B} : Q.chi.colour i = d ↔ χ.colour i = false := hr.col i

include hr in
theorem j_iff {i : Q.B} : Q.chi.colour i ≠ d ↔ χ.colour i = true := by rw [Ne, hr.col]; simp

include hr in
theorem sn_ex {b : Q.B →₀ ℝ} : (∃ i, χ.colour i = false ∧ b = simpleRoot i) ↔ Sn Q d b := by
  unfold Sn
  simp only [hr.col]

include hr in
theorem fst_ex {b : Q.B →₀ ℝ} : (∃ i, χ.colour i = true ∧ b = simpleRoot i) ↔ P1MK.Fst Q d b := by
  unfold P1MK.Fst
  simp only [j_iff hr]

include hr in
theorem col_k (b : Q.B →₀ ℝ) : col Q d b = CoxeterSystem.geometricRepresentation Q.cs (χ.prod false) b := by rw [← hr.k]; rfl

include hr in
/-- `S` on the vertices of a frame. -/
theorem fuS_cv (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : R3EVEN.fuS χ m (cv Q m v) = cv Q m (SS Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    have b1 : ¬ ∃ i', χ.colour i' = false ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos hb i' h
    have b2 : ¬ ∃ i', χ.colour i' = true ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos hb i' h
    unfold cv R3EVEN.fuS
    dsimp only
    rw [icode_pos ⟨h1, h2⟩]
    dsimp only
    rw [ite_eq_right b1, ite_eq_right b2]
    by_cases hs : Sn Q d b
    · rw [ite_eq_left ((sn_ex hr).2 hs), SS_snd hs h2]
      dsimp only
      by_cases hc : c < m
      · rw [ite_eq_left hc, icode_pos (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hc, icode_end (by omega), ite_eq_left (by omega)]
    · rw [ite_eq_right (fun h => hs ((sn_ex hr).1 h)), SS_ord hs h2]
      dsimp only
      rw [icode_pos (by omega), col_k hr]
  · dsimp only at h0 he
    subst h0 he
    have hs : Sn Q d (simpleRoot i) := ⟨i, hi, rfl⟩
    unfold cv R3EVEN.fuS
    dsimp only
    rw [icode_end (by omega), SS_snd hs (Nat.zero_le _)]
    dsimp only
    rw [ite_eq_left ⟨i, (k_iff hr).1 hi, rfl⟩, Nat.sub_zero, icode_pos (by omega), ite_eq_left (Or.inl rfl), neg_neg]
  · dsimp only at h0 he
    subst h0 he
    have b1 : ¬ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot i' := fun ⟨i', h', h⟩ => by
      have h3 := simple_inj Q (neg_injective h)
      subst h3
      exact hj ((k_iff hr).2 h')
    unfold cv R3EVEN.fuS
    dsimp only
    rw [icode_end (by omega), SS_last]
    dsimp only
    rw [ite_eq_right b1, ite_eq_left ⟨j, (j_iff hr).1 hj, rfl⟩, icode_end (by omega)]

include hr in
/-- `R` on the vertices of a frame. -/
theorem fuR_cv (hm : 1 ≤ m) {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : R3EVEN.fuR χ m (cv Q m v) = cv Q m (RR Q m d v) := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  have hcc (b : Q.B →₀ ℝ) : CoxeterSystem.geometricRepresentation Q.cs (χ.prod false * χ.prod true) b = col Q d (col Q (!d) b) := by
    rw [← hr.k, ← hr.j]
    exact grp_mul Q _ _ b
  have hneg (i : Q.B) : ¬ (-simpleRoot i : Q.B →₀ ℝ) ∈ positiveRoots Q.cs := neg_not_pos Q i
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    have hb' : b ∈ positiveRoots Q.cs := hb
    unfold cv R3EVEN.fuR
    dsimp only
    rw [icode_pos ⟨h1, h2⟩]
    dsimp only
    by_cases hc : c < m
    · rw [ite_eq_left ⟨hb', hc⟩, RR_mid _ _ _ h1 hc]
      dsimp only
      rw [icode_pos (by omega)]
    · obtain rfl : c = m := by omega
      rw [ite_eq_right (fun h => hc h.2)]
      have b1 : ¬ ∃ i', χ.colour i' = false ∧ b = -simpleRoot i' := fun ⟨i', _, h⟩ => npos hb i' h
      by_cases hf : P1MK.Fst Q d b
      · rw [ite_eq_left (Or.inl ((fst_ex hr).2 hf)), RR_fst_m hf hm]
        dsimp only
        rw [icode_end (by omega)]
      · rw [ite_eq_right (fun h => h.elim (fun h => hf ((fst_ex hr).1 h)) b1), RR_ord_m hf hm, hcc]
        by_cases hs : Sn Q d (col Q (!d) b)
        · rw [ite_eq_left hs]
          dsimp only
          rw [icode_end (by omega)]
          obtain ⟨i, hi, he⟩ := hs
          rw [he, col_simple Q hi]
        · rw [ite_eq_right hs]
          dsimp only
          rw [icode_pos (by omega)]
  · dsimp only at h0 he
    subst h0 he
    unfold cv R3EVEN.fuR
    dsimp only
    rw [icode_end (by omega), RR_zero]
    dsimp only
    rw [ite_eq_right (fun h => hneg i h.1), ite_eq_left (Or.inr ⟨i, (k_iff hr).1 hi, rfl⟩), icode_pos (by omega), neg_neg]
  · dsimp only at h0 he
    subst h0 he
    have hf : P1MK.Fst Q d (simpleRoot j) := ⟨j, hj, rfl⟩
    have b1 : ¬ ((∃ j', χ.colour j' = true ∧ (-simpleRoot j : Q.B →₀ ℝ) = simpleRoot j') ∨ ∃ i', χ.colour i' = false ∧ (-simpleRoot j : Q.B →₀ ℝ) = -simpleRoot i') := by
      rintro (⟨j', _, h⟩ | ⟨i', h', h⟩)
      · exact neg_not_pos Q j (h ▸ simple_pos Q j')
      · have h3 := simple_inj Q (neg_injective h)
        subst h3
        exact hj ((k_iff hr).2 h')
    unfold cv R3EVEN.fuR
    dsimp only
    rw [icode_end (by omega), RR_fst_last hf]
    dsimp only
    rw [ite_eq_right (fun h => hneg j h.1), ite_eq_right b1, icode_pos (by omega), hcc, map_neg, col_simple Q (ne_iff.1 hj), neg_neg]

theorem RR_lab (hm : 1 ≤ m) {d : Bool} {v : ((Q.B →₀ ℝ) × ℕ) × (Q.B →₀ ℝ)} (hv : Lab Q m d v.1) : Lab Q m d (RR Q m d v).1 := by
  obtain ⟨⟨b, c⟩, p⟩ := v
  rcases hv with ⟨hb, h1, h2⟩ | ⟨h0, i, hi, he⟩ | ⟨h0, j, hj, he⟩
  · dsimp only at hb h1 h2
    by_cases hc : c < m
    · rw [RR_mid _ _ _ h1 hc]
      exact Or.inl ⟨hb, by dsimp only; omega, by dsimp only; omega⟩
    · obtain rfl : c = m := by omega
      by_cases hf : P1MK.Fst Q d b
      · rw [RR_fst_m hf hm]
        exact Or.inr (Or.inr ⟨rfl, hf⟩)
      · rw [RR_ord_m hf hm]
        by_cases hs : Sn Q d (col Q (!d) b)
        · rw [ite_eq_left hs]
          exact Or.inr (Or.inl ⟨rfl, hs⟩)
        · rw [ite_eq_right hs]
          refine Or.inl ⟨?_, le_rfl, hm⟩
          exact col_pos Q (ord_pos Q hb hf) fun k hk he => hs ⟨k, hk, he⟩
  · dsimp only at h0 he
    subst h0 he
    rw [RR_zero]
    exact Or.inl ⟨simple_pos Q i, le_rfl, hm⟩
  · dsimp only at h0 he
    subst h0 he
    rw [RR_fst_last ⟨j, hj, rfl⟩]
    exact Or.inl ⟨col_pos Q (simple_pos Q j) fun k hk he => hj (simple_inj Q he ▸ hk), le_rfl, hm⟩

end Bridge

end HXR3EVENAux
