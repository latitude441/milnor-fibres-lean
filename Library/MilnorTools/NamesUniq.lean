/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.TabOfGood
public import Library.MilnorTools.HLeL
public import Library.MilnorTools.ParSucc
public import Library.MilnorTools.ConeClosed
public import Library.MilnorTools.DqShiftLinear
public import Library.MilnorTools.NoCircleDyn
public import Library.MilnorTools.HzOfNe
public import Library.MilnorTools.ScOfSection

@[expose] public section

/-!
# One labelled facet for each reachable collection

HAND PROOF. A reachable collection `Y` is a list of objects of a triangulated category; a labelled facet is a list `A` of the vertices of a facet of the complex `K(W, m)`, with colours. The theorem: for each labelled facet `A` with the colours of the first collection `S` there is exactly one family `Y ↦ a Y` with `a S = A` that takes forward tilts to next flips and is compatible with new names; and the classes of `Z` over `Y` are the matrix of the pair of the facets.
(1) Facets (`Nxt`). For linked facets there are the class matrix and its inverse. `lab_uniq`: the class matrix over a fixed facet determines the labelled facet, because equal matrices give equal rays, and equal cones are equal facets. `fl_row`: at a label with a row `≥ 0` the next flip changes the class matrix by the same rule as the classes under a forward tilt. `fl_inj`: the next flip has an inverse.
(2) Collections (`Tilts`). The members are a basis of the class group; the colours determine the classes after a tilt and the colours after a tilt.
(3) `Rl` is the relation "`D` is a labelled facet with the colours of `Z`, linked with `A`, and with the classes of `Z` over `Y` as its matrix". By (1) `D` is unique (`Rl.uniq`), and a forward tilt inside the interval of `Y` keeps the relation if `D` is replaced by its next flip (`Rl.step`).
(4) So there is a transport from the labelled facets of `Y` to those of `Z` for each `Z` in the interval of `Y` (`Rl.ex`): follow a chain of forward tilts from `Y` to `Z`. It is one to one, as the flips are. It is onto (`tr_bij`): continue from `Z` to the shift of `Y`, which has the same colours as `Y`; the sets are finite, and two injective maps between them give equal numbers of elements.
(5) `Rl.tri`: the transport along two steps is the transport of the composite. So the transports are a system of bijections on the ordered set of the classes of reachable collections, and a general theorem on such systems (`Sys.one_family`) extends them to all pairs, with composition (`sys`).
(6) `family`: apply this to the given labelled facet of `S`. New names are treated with `names_uniq`: the members of a collection are not isomorphic to each other, so a renaming is unique. `fam_uniq`: two families with the same value at `S` agree along each chain of tilts.
(7) `unitProof_CONFN`: the complex `K(W, m)` with its next flips and colours satisfies (1) (`NM`, `rule_nm`), and the category satisfies (2) (`tiltsN`); the first labelled facet exists because the simple objects have the colours of the arrows of the quiver.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace CONFN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD DN

section Stmt

open F1 F16 FUSSPL VIII11M

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

open Classical in
/-- the set of the vertices of a list `A` of vertices of `K(W,m)` -/
noncomputable def vs (A : B → Set ((ℤ × B) × (B →₀ ℝ))) : Finset (Set ((ℤ × B) × (B →₀ ℝ))) := Finset.univ.image A

/-- **the colour** `q(x; a)` of the vertex `x` of the facet `A` to its vertex `a`: the colour `OBCOL.Col` of their places in the `m`-cluster of `A` -/
def Clr (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (x a : Set ((ℤ × B) × (B →₀ ℝ))) (q : ℕ) : Prop :=
  ∃ C y f x0 a0, Fct χ st m C y f (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∧ x0 ∈ C ∧ a0 ∈ C ∧ x = cl χ st m x0 (y x0) ∧ a = cl χ st m a0 (y a0) ∧ OBCOL.Col χ st m C x0 a0 q

/-- **the next flip**: `v` comes in the place of the vertex `a` of the facet `A`: `a = [a0; y_(a0)]`, `b1` is the next complement of `a0` (`FIVEFLIPS.IsNext`), and `v = [b1; ∑ g_e y_e - y_(a0)]` -/
def NxV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (a v : Set ((ℤ × B) × (B →₀ ℝ))) : Prop :=
  ∃ C y f a0 b1 c g, Fct χ st m C y f (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∧ a0 ∈ C ∧ a = cl χ st m a0 (y a0) ∧ FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a0) a0 b1 c g ∧
    v = FLATCHARTS.nwv χ st m y a0 b1 g

/-- `A` is a labelled facet of `K(W,m)` with the colours of the collection `Y` of `D_N`: the colour of `A i` to `A j` is the degree `d`, `1 ≤ d ≤ N - 1`, with `Hom(Y_i, Y_j[d]) ≠ 0`, and 0 if there is none -/
def LFac [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {N : ℤ} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Y : B → DQN B N) (A : B → Set ((ℤ × B) × (B →₀ ℝ))) : Prop :=
  Function.Injective A ∧ (vs A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m ∧ ∀ i j, i ≠ j → ∀ q : ℕ, Clr χ st m (vs A) (A i) (A j) q ↔ (q : ℤ) = COLCAT.colr N Y i j

/-- **The family of the labelled facets** of the reachable collections: `a Y` is the labelled facet of `Y`. -/
structure Family [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] {N : ℤ} (χ : Bicolouring cs) (st : B → B) (m : ℕ) (S : B → DQN B N) (a : (B → DQN B N) → B → Set ((ℤ × B) × (B →₀ ℝ))) : Prop where
  /-- the colours of the facet are the colours of the collection -/
  fac : ∀ Y, Rch S Y → LFac χ st m Y (a Y)
  /-- a forward tilt at `k` is the next flip at the vertex `k` -/
  tilt : ∀ (Y Y' : B → DQN B N) (k : B), Rch S Y → Fwd Y k Y' → NxV χ st m (vs (a Y)) (a Y k) (a Y' k) ∧ ∀ j ≠ k, a Y' j = a Y j
  /-- other names of the members give the same new names of the vertices; isomorphic collections have one facet -/
  names : ∀ (Y Y' : B → DQN B N) (σ : B ≃ B), Rch S Y → Rch S Y' → (∀ i, Nonempty (Y' i ≅ Y (σ i))) → ∀ i, a Y' i = a Y (σ i)
  /-- `Z` in the one-step interval of `Y`: the two facets are linked, and the classes of `Z` over `Y` are the matrix `H` of the pair -/
  itv : ∀ Y Z : B → DQN B N, Rch S Y → Rch S Z → Itv Y Z → FLATCHARTS.LK χ st m (vs (a Y)) (vs (a Z)) ∧
    ∃ n : B → B → ℤ, (∀ b, cls (Z b) = ∑ c, n b c • cls (Y c)) ∧ ∀ b c, (n b c : ℝ) = FLATCHARTS.hV χ st m (vs (a Z) : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a Z b) (a Y c)
  /-- in the one-step interval of `Y` the facet fixes the class of the collection -/
  inj : ∀ Y Z Z' : B → DQN B N, Rch S Y → Rch S Z → Rch S Z' → Itv Y Z → Itv Y Z' → vs (a Z) = vs (a Z') → ∀ E, Up Z 0 E ↔ Up Z' 0 E

end Stmt

def UNIT_CONFN : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ (B W : Type) [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] (M : CoxeterMatrix B) (cs : CoxeterSystem M W), F16.IsIrreducible M →
    (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) → VIII10C.IsOrient M → ∀ (χ : F16.Bicolouring cs) (st : B → B),
    (∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i)) → ∀ S : B → DQN B ((m : ℤ) + 2), HEARTN.Simples ((m : ℤ) + 2) B S →
    (∃ A, LFac χ st m S A) ∧
    (∀ A, LFac χ st m S A → ∃ a, Family χ st m S a ∧ a S = A) ∧
    (∀ a a', Family χ st m S a → Family χ st m S a' → a S = a' S → ∀ Y, Rch S Y → a Y = a' Y) ∧
    ∀ a, Family χ st m S a → ∀ Y Z, Rch S Y → Rch S Z → Itv Y Z → ∀ D, Function.Injective D → FLATCHARTS.LK χ st m (vs (a Y)) (vs D) → ∀ n : B → B → ℤ, (∀ b, cls (Z b) = ∑ c, n b c • cls (Y c)) →
      (∀ b c, (n b c : ℝ) = FLATCHARTS.hV χ st m (vs D : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (D b) (a Y c)) → D = a Z

end CONFN

section

namespace CONFN

open FLATCHARTS

section Fan

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {B : Type} [Fintype B] [DecidableEq B]

/-- the set of the vertices of a labelled facet -/
def im (D : B → X) : Finset X := Finset.univ.image D

/-- a labelled facet: a one-to-one list of the vertices of a facet -/
def LF (P : PM X E) (D : B → X) : Prop := Function.Injective D ∧ im D ∈ P.F

theorem mem_im (D : B → X) (b : B) : D b ∈ im D := Finset.mem_image_of_mem _ (Finset.mem_univ b)

theorem mem_im' {D : B → X} {x : X} : x ∈ im D ↔ ∃ b, D b = x := by simp [im]

theorem sum_im {D : B → X} (h : Function.Injective D) {N : Type} [AddCommMonoid N] (f : X → N) : ∑ x ∈ im D, f x = ∑ b, f (D b) :=
  Finset.sum_image fun _ _ _ _ e => h e

/-- the class matrix `H^(A,D)`: the entry of the label `b` of `D` and the label `a` of `A` -/
def HH (P : PM X E) (A D : B → X) (b a : B) : ℝ := P.h (im D) (D b) (A a)

/-- the inverse matrix `G^(A,D)` -/
def GG (P : PM X E) (A D : B → X) (a b : B) : ℝ := P.g (im A) (A a) (D b)

variable {P : PM X E} {A D D' : B → X}

theorem hg (hA : LF P A) (h : P.lk (im A) (im D)) (hD : Function.Injective D) (b b' : B) : ∑ a, HH P A D b a * GG P A D a b' = if b = b' then 1 else 0 := by
  have := P.HG h (D b) (mem_im D b) (D b') (mem_im D b')
  rw [sum_im hA.1] at this
  rw [show (∑ a, HH P A D b a * GG P A D a b') = _ from this]
  simp [hD.eq_iff]

theorem gh (hA : LF P A) (h : P.lk (im A) (im D)) (hD : Function.Injective D) (a a' : B) : ∑ b, GG P A D a b * HH P A D b a' = if a = a' then 1 else 0 := by
  have := P.GH h (A a) (mem_im A a) (A a') (mem_im A a')
  rw [sum_im hD] at this
  rw [show (∑ b, GG P A D a b * HH P A D b a') = _ from this]
  simp [hA.1.eq_iff]

/-- a left inverse of `GG` is `HH` -/
theorem h_uniq (hA : LF P A) (h : P.lk (im A) (im D)) (hD : Function.Injective D) {K : B → B → ℝ} (hK : ∀ b b', ∑ a, K b a * GG P A D a b' = if b = b' then 1 else 0) : K = HH P A D := by
  let K' : Matrix B B ℝ := Matrix.of K
  let G' : Matrix B B ℝ := Matrix.of (GG P A D)
  let H' : Matrix B B ℝ := Matrix.of (HH P A D)
  have e1 : K' * G' = 1 := by ext b b'; rw [Matrix.mul_apply, Matrix.one_apply]; exact hK b b'
  have e2 : G' * H' = 1 := by ext b b'; rw [Matrix.mul_apply, Matrix.one_apply]; exact gh hA h hD b b'
  have e3 : K' = H' := by rw [← mul_one K', ← e2, ← mul_assoc, e1, one_mul]
  funext b a; exact congrFun (congrFun e3 b) a

/-- a right inverse of `HH` is `GG` -/
theorem g_uniq (hA : LF P A) (h : P.lk (im A) (im D)) (hD : Function.Injective D) {K : B → B → ℝ} (hK : ∀ b b', ∑ a, HH P A D b a * K a b' = if b = b' then 1 else 0) : K = GG P A D := by
  let K' : Matrix B B ℝ := Matrix.of K
  let G' : Matrix B B ℝ := Matrix.of (GG P A D)
  let H' : Matrix B B ℝ := Matrix.of (HH P A D)
  have e1 : H' * K' = 1 := by ext b b'; rw [Matrix.mul_apply, Matrix.one_apply]; exact hK b b'
  have e2 : G' * H' = 1 := by ext b b'; rw [Matrix.mul_apply, Matrix.one_apply]; exact gh hA h hD b b'
  have e3 : K' = G' := by rw [← one_mul K', ← e2, mul_assoc, e1, mul_one]
  funext b a; exact congrFun (congrFun e3 b) a

/-- **equal class matrices, equal labelled facets** (from the last clause of the local fan: equal cones, equal facets) -/
theorem lab_uniq (hA : LF P A) (hD : Function.Injective D) (hD' : Function.Injective D') (h : P.lk (im A) (im D)) (h' : P.lk (im A) (im D')) (e : ∀ b a, HH P A D b a = HH P A D' b a) : D = D' := by
  classical
  have e1 : GG P A D = GG P A D' := g_uniq hA h' hD' fun b b' => by simp only [← e]; exact hg hA h hD b b'
  let _ : LinearOrder B := IsWellOrder.linearOrder WellOrderingRel
  have r : ∀ (D : B → X) (b : B) (a : im A), P.rA (im A) (D b) a = P.g (im A) a (D b) := fun _ _ _ => rfl
  have ray : ∀ b, P.rA (im A) (D b) = P.rA (im A) (D' b) := fun b => by
    funext ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := mem_im'.1 hx
    exact congrFun (congrFun e1 a) b
  have c1 := cone_img (r := P.rA (im A)) (r' := fun b => P.rA (im A) (D b)) (θ := D) (c := Finset.univ) (fun a _ b _ h => hD h) fun _ _ => rfl
  have c2 := cone_img (r := P.rA (im A)) (r' := fun b => P.rA (im A) (D b)) (θ := D') (c := Finset.univ) (fun a _ b _ h => hD' h) fun b _ => ray b
  have hi : im D = im D' := (PM.local_cs P hA.2).2.2.2 _ _ h h' (by
    have c3 := c1.symm.trans c2
    have i1 : ∀ (_ : DecidableEq X) (D : B → X), Finset.univ.image D = im D := fun _ D => by ext x; simp [im]
    rwa [i1, i1] at c3)
  funext b
  have h1 := PM.lh_r h (mem_im D b) (mem_im D b)
  have h2 := PM.lh_r h (mem_im D b) (b' := D' b) (by rw [hi]; exact mem_im D' b)
  rw [← ray b, h1, ite_eq_left rfl] at h2
  by_contra hne
  rw [ite_eq_right hne] at h2
  exact one_ne_zero h2

end Fan

section Flip

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E]

/-- **The next flip and the colours of a fan of linked pairs.** `nx A a` is the next complement of the vertex `a` of the facet `A`; `q A x a` is the colour of `x` to `a`.
(`flip`) if the row of `a` in `H^(A₀,A)` is `≥ 0`, the next flip at `a` stays linked with `A₀`, and the new column is `-(old column) + ` the sum of the columns of the `x` with the colour 1 to `a`. -/
structure Nxt (P : PM X E) where
  nx : Finset X → X → X
  q : Finset X → X → X → ℤ
  flip : ∀ {A}, A ∈ P.F → ∀ a ∈ A, ∀ A₀, P.lk A₀ A → (∀ x ∈ A₀, 0 ≤ P.h A a x) →
    nx A a ∉ A ∧ P.lk A₀ (insert (nx A a) (A.erase a)) ∧ ∀ x ∈ A₀, P.g A₀ x (nx A a) = -P.g A₀ x a + ∑ e ∈ A.erase a, (if q A e a = 1 then 1 else 0) * P.g A₀ x e

variable {P : PM X E} (F : Nxt P) {B : Type} [Fintype B] [DecidableEq B] {A D D' : B → X}

/-- the next flip of a labelled facet at the label `k` -/
def Nxt.fl (D : B → X) (k : B) : B → X := Function.update D k (F.nx (im D) (D k))

/-- the colours of a labelled facet; 0 on the diagonal -/
def Nxt.col (D : B → X) (i j : B) : ℤ := if i = j then 0 else F.q (im D) (D i) (D j)

theorem im_fl (h : LF P D) (k : B) : im (F.fl D k) = insert (F.nx (im D) (D k)) ((im D).erase (D k)) := by
  ext x
  simp only [mem_im', Finset.mem_insert, Finset.mem_erase, Nxt.fl]
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : b = k
    · subst hb; simp
    · rw [Function.update_of_ne hb]; exact .inr ⟨fun e => hb (h.1 e), b, rfl⟩
  · rintro (rfl | ⟨h1, b, rfl⟩)
    · exact ⟨k, by simp⟩
    · exact ⟨b, Function.update_of_ne (fun e => h1 (by rw [e])) _ _⟩

theorem nx_not (h : LF P D) (k : B) : F.nx (im D) (D k) ∉ im D := by
  refine (F.flip h.2 (D k) (mem_im D k) (im D) (P.self h.2) fun x hx => ?_).1
  rw [P.hs h.2 _ (mem_im D k) x hx]; split_ifs <;> norm_num

theorem fl_LF (h : LF P D) (k : B) : LF P (F.fl D k) := by
  refine ⟨fun b b' e => ?_, ?_⟩
  · unfold Nxt.fl at e
    by_cases hb : b = k <;> by_cases hb' : b' = k
    · rw [hb, hb']
    · subst hb; rw [Function.update_self, Function.update_of_ne hb'] at e
      exact absurd (e ▸ mem_im D b') (nx_not F h b)
    · subst hb'; rw [Function.update_self, Function.update_of_ne hb] at e
      exact absurd (e ▸ mem_im D b) (nx_not F h b')
    · rw [Function.update_of_ne hb, Function.update_of_ne hb'] at e; exact h.1 e
  · rw [im_fl F h]
    exact (P.lkF (F.flip h.2 (D k) (mem_im D k) (im D) (P.self h.2) fun x hx => by
      rw [P.hs h.2 _ (mem_im D k) x hx]; split_ifs <;> norm_num).2.1).2

theorem im_perm (D : B → X) (π : B ≃ B) : im (D ∘ π) = im D := by
  ext x; simp only [mem_im', Function.comp]
  exact ⟨fun ⟨b, h⟩ => ⟨π b, h⟩, fun ⟨b, h⟩ => ⟨π.symm b, by simpa using h⟩⟩

theorem LF_perm (h : LF P D) (π : B ≃ B) : LF P (D ∘ π) := ⟨h.1.comp π.injective, by rw [im_perm]; exact h.2⟩

theorem fl_perm (D : B → X) (π : B ≃ B) (k : B) : F.fl (D ∘ π) k = F.fl D (π k) ∘ π := by
  funext b
  unfold Nxt.fl
  rw [im_perm]
  by_cases hb : b = k
  · subst hb; simp
  · simp [Function.update_of_ne hb, Function.update_of_ne (fun e => hb (π.injective e) : π b ≠ π k)]

theorem col_perm (D : B → X) (π : B ≃ B) (i j : B) : F.col (D ∘ π) i j = F.col D (π i) (π j) := by
  unfold Nxt.col; rw [im_perm]; simp [π.injective.eq_iff]

/-- the class matrix after a next flip at a label with a row `≥ 0`: it changes as the classes after a forward tilt -/
theorem fl_row (hA : LF P A) (hD : LF P D) (h : P.lk (im A) (im D)) (k : B) (h0 : ∀ a, 0 ≤ HH P A D k a) :
    P.lk (im A) (im (F.fl D k)) ∧ (∀ a, HH P A (F.fl D k) k a = -HH P A D k a) ∧ ∀ j ≠ k, ∀ a, HH P A (F.fl D k) j a = HH P A D j a + (if F.col D j k = 1 then 1 else 0) * HH P A D k a := by
  obtain ⟨-, h1, h2⟩ := F.flip hD.2 (D k) (mem_im D k) (im A) h fun x hx => by obtain ⟨a, rfl⟩ := mem_im'.1 hx; exact h0 a
  rw [← im_fl F hD] at h1
  let c : B → ℝ := fun j => if F.col D j k = 1 then 1 else 0
  have ck : c k = 0 := by simp [c, Nxt.col]
  have g1 : ∀ a, GG P A (F.fl D k) a k = -GG P A D a k + ∑ j, c j * GG P A D a j := fun a => by
    have := h2 (A a) (mem_im A a)
    unfold GG Nxt.fl
    rw [Function.update_self, this]
    congr 1
    have e : ∑ j, c j * P.g (im A) (A a) (D j) = ∑ j ∈ Finset.univ.erase k, c j * P.g (im A) (A a) (D j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ck, zero_mul, zero_add]
    have e' : (im D).erase (D k) = (Finset.univ.erase k).image D := by
      ext x; simp only [Finset.mem_erase, mem_im', Finset.mem_image, Finset.mem_univ, and_true]
      exact ⟨fun ⟨h1, b, hb⟩ => ⟨b, fun e => h1 (by rw [← hb, e]), hb⟩, fun ⟨b, h1, hb⟩ => ⟨fun e => h1 (hD.1 (hb.trans e)), b, hb⟩⟩
    rw [e, e', Finset.sum_image fun a _ b _ e => hD.1 e]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [c, Nxt.col, (Finset.mem_erase.1 hj).1]
  have g2 : ∀ a, ∀ j ≠ k, GG P A (F.fl D k) a j = GG P A D a j := fun a j hj => by unfold GG Nxt.fl; rw [Function.update_of_ne hj]
  have key := h_uniq hA h1 (fl_LF F hD k).1 (K := fun j a => if j = k then -HH P A D k a else HH P A D j a + c j * HH P A D k a) (fun i j => by
    have o := hg hA h hD.1
    have s : ∀ i, ∑ a, HH P A D i a * GG P A (F.fl D k) a k = -(if i = k then 1 else 0) + c i := fun i => by
      simp only [g1, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, o, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm _ (c _), ← Finset.mul_sum, o]
      simp
    have t : ∀ i, ∀ j ≠ k, ∑ a, HH P A D i a * GG P A (F.fl D k) a j = if i = j then 1 else 0 := fun i j hj => by simp only [g2 _ j hj, o]
    by_cases hi : i = k
    · subst hi
      simp only [ite_true, neg_mul, Finset.sum_neg_distrib]
      by_cases hj : j = i
      · subst hj; rw [s]; simp [ck]
      · rw [t _ _ hj]; simp [Ne.symm hj]
    · simp only [if_neg hi, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      by_cases hj : j = k
      · subst hj; rw [s, s]; simp [hi, ck]
      · rw [t _ _ hj, t _ _ hj]; simp [Ne.symm hj])
  refine ⟨h1, fun a => ?_, fun j hj a => ?_⟩
  · rw [← key]; simp
  · rw [← key]; simp [hj, c]

/-- **the next flip is one-to-one**: the previous flip of the new facet, with the old facet as the first member of the pair, gives the old facet back -/
theorem fl_inj (h : LF P D) (h' : LF P D') {k : B} (e : F.fl D k = F.fl D' k) : D = D' := by
  have e1 : ∀ b ≠ k, D b = D' b := fun b hb => by
    have := congrFun e b
    simpa [Nxt.fl, Function.update_of_ne hb] using this
  obtain ⟨q, c, hq⟩ := P.flB (fl_LF F h k).2 (F.fl D k k) (mem_im _ k) false
  have key : ∀ D : B → X, LF P D → F.fl D k = F.fl D' k → im D = insert q ((im (F.fl D' k)).erase (F.fl D' k k)) := fun D h0 e0 => by
    rw [← e0]
    obtain ⟨g1, g2, -⟩ := fl_row F h0 h0 (P.self h0.2) k fun a => by
      unfold HH; rw [P.hs h0.2 _ (mem_im D k) _ (mem_im D a)]; split_ifs <;> norm_num
    rw [e, ← e0] at hq
    refine (hq (im D) g1 fun a ha => ?_).2.2.2 (im D) (P.self h0.2) ?_ fun x hx => ?_
    · obtain ⟨a, rfl⟩ := mem_im'.1 ha
      have := g2 a
      unfold HH at this
      rw [this, P.hs h0.2 _ (mem_im D k) _ (mem_im D a)]
      by_cases hh : D k = D a <;> simp [bsg, hh]
    · intro hh
      have h1 : F.fl D k k ∈ im D := hh ▸ mem_im _ k
      exact nx_not F h0 k (by simpa [Nxt.fl] using h1)
    · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hx
      rw [im_fl F h0] at h2
      rcases Finset.mem_insert.1 h2 with h2 | h2
      · exact absurd (h2.trans (by simp [Nxt.fl])) h1
      · exact (Finset.mem_erase.1 h2).2
  have e2 : im D = im D' := (key D h e).trans (key D' h' rfl).symm
  funext b
  by_cases hb : b = k
  · subst hb
    obtain ⟨d, hd⟩ := mem_im'.1 (e2 ▸ mem_im D b)
    by_cases hdb : d = b
    · rw [← hd, hdb]
    · exact absurd (h.1 ((e1 d hdb).trans hd)) hdb
  · exact e1 b hb

end Flip

end CONFN

end

section

namespace CONFN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD FLATCHARTS

universe v u

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [Fintype B] [DecidableEq B]

/-- **The category side.** `e Y i j` is the colour of the members `i`, `j` of the collection `Y`; `R k q q'` is the rule of the colours at the label `k`: `q` fixes `q'`. For the reachable collections: they are simple-minded without loops, G5 (a), (c);
the colours do not change under isomorphisms, new names and the shift; the classes after a forward tilt at `k`; the colours after a forward tilt at `k`. -/
structure Tilts (S : B → C) (e : (B → C) → B → B → ℤ) (R : B → (B → B → ℤ) → (B → B → ℤ) → Prop) : Prop where
  rigid : HEARTS.Rigid S
  g5a : HEARTS.G5a S
  g5c : HEARTS.G5c S
  bas : Nonempty (Module.Basis B ℤ (K0 C))
  perm : ∀ (Y Y' : B → C) (π : B ≃ B), Rch S Y → Rch S Y' → (∀ i, Nonempty (Y i ≅ Y' (π i))) → ∀ i j, e Y i j = e Y' (π i) (π j)
  shift : ∀ (Y Y' : B → C) (π : B ≃ B), Rch S Y → Rch S Y' → (∀ i, Nonempty (Y' i ≅ (Y (π i))⟦(1:ℤ)⟧)) → ∀ i j, e Y' i j = e Y (π i) (π j)
  cls : ∀ (Y Y' : B → C) (k : B), Rch S Y → Fwd Y k Y' → cls (Y' k) = -cls (Y k) ∧ ∀ j ≠ k, cls (Y' j) = cls (Y j) + (if e Y j k = 1 then 1 else 0 : ℤ) • cls (Y k)
  rule : ∀ (Y Y' : B → C) (k : B), Rch S Y → Fwd Y k Y' → R k (e Y) (e Y')
  fn : ∀ k q q1 q2, R k q q1 → R k q q2 → q1 = q2

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} (F : Nxt P)

/-- the class matrix of `Z` over `Y` is the matrix `H` of the pair of the labelled facets -/
def CM (P : PM X E) (Y Z : B → C) (A D : B → X) : Prop := ∃ n : B → B → ℤ, (∀ b, SMCD.cls (Z b) = ∑ a, n b a • SMCD.cls (Y a)) ∧ ∀ b a, (n b a : ℝ) = HH P A D b a

/-- the labelled facet `D` follows the labelled facet `A` along a chain of forward tilts from `Y` to `Z` with the property `Q` -/
inductive Fol (Q : (B → C) → Prop) (Y : B → C) (A : B → X) : (B → C) → (B → X) → Prop
  | base : Q Y → Fol Q Y A Y A
  | step {Z Z' : B → C} {D : B → X} (k : B) : Fol Q Y A Z D → Fwd Z k Z' → Q Z' → Fol Q Y A Z' (F.fl D k)

variable {F}

variable {S Y Z V V' : B → C} {A A' D D' : B → X} {Q Q' : (B → C) → Prop}

theorem Fol.fch (h : Fol F Q Y A Z D) : HEARTS.FCh Q Y Z := by
  induction h with
  | base h => exact .base h
  | step k _ h h' ih => exact .step k ih h h'

theorem Fol.ex (h : HEARTS.FCh Q Y Z) (A : B → X) : ∃ D, Fol F Q Y A Z D := by
  induction h with
  | base h => exact ⟨A, .base h⟩
  | step k _ h h' ih => obtain ⟨D, hD⟩ := ih; exact ⟨_, .step k hD h h'⟩

theorem Fol.last (h : Fol F Q Y A Z D) : Q Z := by cases h with | base h => exact h | step _ _ _ h => exact h

theorem Fol.lf (h : Fol F Q Y A Z D) (hA : LF P A) : LF P D := by
  induction h with
  | base _ => exact hA
  | step k _ _ _ ih => exact fl_LF F ih k

/-- along one chain two different labelled facets stay different -/
theorem Fol.inj (h : Fol F Q Y A Z D) (hA : LF P A) (hA' : LF P A') : ∃ D', Fol F Q Y A' Z D' ∧ (D = D' → A = A') := by
  induction h with
  | base h => exact ⟨A', .base h, id⟩
  | step k h1 h2 h3 ih =>
    obtain ⟨D', h4, h5⟩ := ih
    exact ⟨_, .step k h4 h2 h3, fun e => h5 (fl_inj F (h1.lf hA) (h4.lf hA') e)⟩

theorem up_re {Z Z' : B → C} {σ : B ≃ B} (a : ∀ i, Nonempty (Z' i ≅ Z (σ i))) {m : ℤ} {E : C} : Up Z' m E ↔ Up Z m E := by
  constructor
  · refine ExtCl.bind fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base ⟨σ i, n, hn, ⟨e ≪≫ (shiftFunctor C n).mapIso (a i).some⟩⟩
  · refine ExtCl.bind fun _ ⟨i, n, hn, ⟨e⟩⟩ => .base ⟨σ.symm i, n, hn, ⟨e ≪≫ (shiftFunctor C n).mapIso (eqToIso (by simp) ≪≫ (a (σ.symm i)).some.symm)⟩⟩

theorem cls_iso {E E' : C} (h : Nonempty (E ≅ E')) : SMCD.cls E = SMCD.cls E' := by
  obtain ⟨a⟩ := h
  exact SMCD.cls_add.iso a

variable (F) in
/-- `D` is a labelled facet with the colours of `Z`, linked with `A`, and the classes of `Z` over `Y` are the matrix `H` of the pair -/
def Rl (e : (B → C) → B → B → ℤ) (Y Z : B → C) (A D : B → X) : Prop := LF P D ∧ F.col D = e Z ∧ P.lk (im A) (im D) ∧ CM P Y Z A D

variable [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {e : (B → C) → B → B → ℤ} {R : B → (B → B → ℤ) → (B → B → ℤ) → Prop} (T : Tilts S e R)
  (hF : ∀ (D : B → X) (k : B), LF P D → R k (F.col D) (F.col (F.fl D k)))

include T

theorem basY (hY : Rch S Y) : ∃ b : Module.Basis B ℤ (K0 C), ∀ i, b i = SMCD.cls (Y i) := by
  obtain ⟨b⟩ := T.bas
  exact m1d b Y (T.rigid Y hY).1

/-- the coordinates over a reachable collection are unique -/
theorem vec_uniq (hY : Rch S Y) {x y : B → ℤ} (h : ∑ a, x a • SMCD.cls (Y a) = ∑ a, y a • SMCD.cls (Y a)) : x = y := by
  obtain ⟨b, hb⟩ := basY T hY
  simp only [← hb] at h
  exact funext fun i => (Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => x i - y i) (by simp [sub_smul, h]) i |> sub_eq_zero.1)

theorem Rl.uniq (hY : Rch S Y) (hA : LF P A) (h : Rl F e Y Z A D) (h' : Rl F e Y Z A D') : D = D' := by
  obtain ⟨l, -, k, n, n1, n2⟩ := h
  obtain ⟨l', -, k', n', n1', n2'⟩ := h'
  refine lab_uniq hA l.1 l'.1 k k' fun b a => ?_
  rw [← n2, ← n2', vec_uniq T hY ((n1 b).symm.trans (n1' b))]

/-- new names for `Z` -/
theorem Rl.re {Z1 : B → C} {σ : B ≃ B} (hZ : Rch S Z) (hZ1 : Rch S Z1) (a : ∀ i, Nonempty (Z1 i ≅ Z (σ i))) (h : Rl F e Y Z A D) : Rl F e Y Z1 A (D ∘ σ) := by
  obtain ⟨l, c, k, n, n1, n2⟩ := h
  refine ⟨LF_perm l σ, ?_, by rw [im_perm]; exact k, fun b => n (σ b), fun b => by rw [cls_iso (a b), n1], fun b x => by rw [n2]; unfold HH; rw [im_perm]; rfl⟩
  funext i j
  rw [col_perm, c, T.perm Z1 Z σ hZ1 hZ a]

omit T [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
/-- new names for `Y` -/
theorem Rl.reL {Y1 : B → C} {σ : B ≃ B} (a : ∀ i, Nonempty (Y1 i ≅ Y (σ i))) (h : Rl F e Y Z A D) : Rl F e Y1 Z (A ∘ σ) D := by
  obtain ⟨l, c, k, n, n1, n2⟩ := h
  refine ⟨l, c, by rw [im_perm]; exact k, fun b x => n b (σ x), fun b => ?_, fun b x => by rw [n2]; rfl⟩
  rw [n1, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun x _ => by rw [cls_iso (a x)]

omit T [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] in
theorem Rl.base (hA : LF P A) (cA : F.col A = e Y) : Rl F e Y Y A A := by
  refine ⟨hA, cA, P.self hA.2, fun b a => if b = a then 1 else 0, fun b => by simp, fun b a => ?_⟩
  unfold HH
  rw [P.hs hA.2 _ (mem_im A b) _ (mem_im A a)]
  simp [hA.1.eq_iff]

include hF

/-- **the step**: `Z` and `Z' = ` the forward tilt of `Z` at `k` are in the interval of `Y`; then the next flip at `k` follows -/
theorem Rl.step {k : B} (hY : Rch S Y) (hA : LF P A) (hZ : Rch S Z) (i : Itv Y Z) (i' : Itv Y V) (h2 : Fwd Z k V) (h : Rl F e Y Z A D) : Rl F e Y V A (F.fl D k) := by
  obtain ⟨lD, cD, hl, n, n1, n2⟩ := h
  have hH := m5c Y Z V (T.rigid Y hY).1 (T.rigid Z hZ).1 i k h2 i'
  obtain ⟨x, x0, hx, -⟩ := NONCYC.exists_vec hH
  have hx' : n k = x := vec_uniq T hY ((n1 k).symm.trans hx)
  obtain ⟨g1, g2, g3⟩ := fl_row F hA lD hl k fun a => by rw [← n2, hx']; exact_mod_cast x0 a
  obtain ⟨t1, t2⟩ := T.cls Z V k hZ h2
  refine ⟨fl_LF F lD k, T.fn k _ _ _ (cD ▸ hF D k lD) (T.rule Z V k hZ h2), g1, fun b a => if b = k then -n k a else n b a + (if e Z b k = 1 then 1 else 0) * n k a, fun b => ?_, fun b a => ?_⟩
  · by_cases hb : b = k
    · subst hb; simp only [ite_true]; rw [t1, n1]; simp [Finset.sum_neg_distrib]
    · simp only [if_neg hb]; rw [t2 b hb, n1, n1 k]; simp [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum]
  · by_cases hb : b = k
    · subst hb; simp only [ite_true]; rw [g2, ← n2]; push_cast; rfl
    · simp only [if_neg hb]; rw [g3 b hb, ← n2, ← n2, cD]; push_cast; rfl

/-- **the claim of 5.4 (c)**, along a chain in the interval of `Y` -/
theorem Fol.inv (h : Fol F Q Y A Z D) (hQ : ∀ Z, Q Z → Itv Y Z) (hY : Rch S Y) (hA : LF P A) (cA : F.col A = e Y) : Rl F e Y Z A D := by
  induction h with
  | base _ => exact .base hA cA
  | step k h1 h2 h3 ih => exact .step T hF hY hA (h1.fch.rch hY) (hQ _ h1.last) (hQ _ h3) h2 ih

end Cat

end CONFN

end

section

namespace CONFN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD FLATCHARTS SIMPLY

universe v u

/-- the types and the one-to-one correspondences -/
structure Gp where
  /-- the type -/
  t : Type

instance : Groupoid Gp where
  Hom a b := a.t ≃ b.t
  id a := Equiv.refl _
  comp f g := Equiv.trans f g
  inv f := Equiv.symm f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp f := Equiv.symm_trans_self f
  comp_inv f := Equiv.self_trans_symm f

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [Fintype B] [DecidableEq B] {S Y Z V : B → C}

theorem itv_refl (Y : B → C) : Itv Y Y := ⟨fun _ h => Up.mono (by norm_num) h, fun _ h => h⟩

theorem itv_re {Y' Z' : B → C} (h : ∀ E, Up Y 0 E ↔ Up Y' 0 E) (h' : ∀ E, Up Z 0 E ↔ Up Z' 0 E) (i : Itv Y Z) : Itv Y' Z' :=
  ⟨fun E hE => (h' E).1 (i.1 E ((up_shift (-1) (by norm_num)).1 ((h _).2 ((up_shift (-1) (by norm_num)).2 hE)))), fun E hE => (h E).1 (i.2 E ((h' E).2 hE))⟩

theorem up_sh1 (Y : B → C) {E : C} (h : Up Y 0 E) : Up Y 0 (E⟦(1:ℤ)⟧) := Up.mono (by norm_num) ((up_shift 1 (zero_add 1)).2 h)

theorem fch_last {Q : (B → C) → Prop} (h : HEARTS.FCh Q Y Z) : Q Z := by cases h with | base h => exact h | step _ _ _ h => exact h

theorem fch_tlt {Q : (B → C) → Prop} (h : HEARTS.FCh Q Y Z) : Tlt Y Z := by
  induction h with
  | base _ => exact .refl
  | step k _ h _ ih => exact ih.tail ⟨k, h⟩

/-- the members of a simple-minded collection are not isomorphic, so the names are fixed -/
theorem names_uniq (hZ : SMC Z) {σ τ : B ≃ B} (a : ∀ i, Nonempty (Y i ≅ Z (σ i))) (b : ∀ i, Nonempty (Y i ≅ Z (τ i))) : σ = τ := by
  ext i
  by_contra hne
  obtain ⟨f⟩ := a i
  obtain ⟨g⟩ := b i
  have h0 := hZ.orth _ _ hne (f.symm ≪≫ g).hom
  exact hZ.nz _ ((IsZero.iff_id_eq_zero _).2 (by rw [← (f.symm ≪≫ g).hom_inv_id, h0, zero_comp]))

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} {F : Nxt P}

variable {A A' D D' : B → X} [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {e : (B → C) → B → B → ℤ} {R : B → (B → B → ℤ) → (B → B → ℤ) → Prop} (T : Tilts S e R)
  (hF : ∀ (D : B → X) (k : B), LF P D → R k (F.col D) (F.col (F.fl D k)))

variable (P) in
omit [DecidableEq B] in
theorem lf_fin : {A : B → X | Function.Injective A ∧ Finset.univ.image A ∈ P.F}.Finite := by
  refine (Set.Finite.pi' fun _ : B => (P.F.biUnion id).finite_toSet).subset fun A hA b => ?_
  exact Finset.mem_biUnion.2 ⟨_, hA.2, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩

variable (F e) in
/-- the labelled facets with the colours of `Y` -/
def Ob (Y : B → C) : Type := {A : B → X // LF P A ∧ F.col A = e Y}

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] [Linear ℂ C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Preadditive C] [HasShift C ℤ] [HasZeroObject C] in
theorem ob_fin (Y : B → C) : Finite (Ob F e Y) :=
  Set.Finite.to_subtype (s := {A : B → X | LF P A ∧ F.col A = e Y}) ((lf_fin P).subset fun _ h => h.1)

include T

/-- the chain of forward tilts from `Y` to `Z` in the interval of `Y` -/
theorem itv_chain (hY : Rch S Y) (i : Itv Y Z) : ∃ V, HEARTS.FCh (Itv Y) Y V ∧ ∀ E, Up Z 0 E ↔ Up V 0 E := by
  obtain ⟨V, hV, e⟩ := T.g5a Y hY 1 (by norm_num) (Up Z 0) (isExtCl_up _ _) (fun E h => up_sh1 Z h) i.1 i.2
  refine ⟨V, ?_, e⟩
  clear e
  induction hV with
  | base _ => exact .base (itv_refl Y)
  | step k h1 h2 h3 ih => exact .step k ih h2 ⟨fun E hE => h3 E (i.1 E hE), fun E hE => (fch_last ih).2 E (fwd_le (T.rigid _ (h1.rch hY)).1 h2 E hE)⟩

include hF

/-- existence of the transport; it is one to one -/
theorem Rl.ex (hY : Rch S Y) (hZ : Rch S Z) (i : Itv Y Z) (hA : LF P A) (cA : F.col A = e Y) :
    ∃ D, Rl F e Y Z A D ∧ ∀ A', LF P A' → F.col A' = e Y → Rl F e Y Z A' D → A = A' := by
  obtain ⟨V, hV, eV⟩ := itv_chain T hY i
  obtain ⟨D, hD⟩ := Fol.ex (F := F) hV A
  have hVr := hV.rch hY
  obtain ⟨π, hπ⟩ := m1e Z V (T.rigid Z hZ).1 (T.rigid V hVr).1 eV
  refine ⟨D ∘ π, (hD.inv T hF (fun _ h => h) hY hA cA).re T hVr hZ hπ, fun A' hA' cA' h' => ?_⟩
  obtain ⟨D', hD', inj⟩ := hD.inj hA hA'
  have e1 := ((hD'.inv T hF (fun _ h => h) hY hA' cA').re T hVr hZ hπ).uniq T hY hA' h'
  exact inj (funext fun b => by simpa using (congrFun e1 (π.symm b)).symm)

/-- **two transports, one after the other** (a step `Y₁ → Z₁` with the classes of `Z` and `V`, all in the interval of `Y`) -/
theorem Rl.tri {Y1 Z1 : B → C} {k : B} (hY : Rch S Y) (hZ : Rch S Z) (hV : Rch S V) (i : Itv Y Z) (i' : Itv Y V) (h1 : Rch S Y1) (hk : Fwd Y1 k Z1)
    (a : ∀ E, Up Z 0 E ↔ Up Y1 0 E) (b : ∀ E, Up V 0 E ↔ Up Z1 0 E) (hA : LF P A) (h : Rl F e Y Z A D) (h' : Rl F e Z V D D') : Rl F e Y V A D' := by
  have r1 := T.rigid Y1 h1
  have h2 : Rch S Z1 := .fwd h1 hk
  obtain ⟨σ, hσ⟩ := m1e Y1 Z r1.1 (T.rigid Z hZ).1 fun E => (a E).symm
  obtain ⟨τ, hτ⟩ := m1e V Z1 (T.rigid V hV).1 (T.rigid Z1 h2).1 b
  have s0 := h.re T hZ h1 hσ
  have s2 := (s0.step T hF hY hA h1 (itv_re (fun _ => .rfl) a i) (itv_re (fun _ => .rfl) b i') hk).re T h2 hV hτ
  have t2 := ((Rl.base s0.1 s0.2.1).step T hF h1 s0.1 h1 (itv_refl _) (fwd_itv r1.1 hk) hk).re T h2 hV hτ
  have t3 := t2.reL (Y1 := Z) (σ := σ.symm) fun i => by
    obtain ⟨f⟩ := hσ (σ.symm i)
    exact ⟨eqToIso (by simp) ≪≫ f.symm⟩
  have e0 : (D ∘ σ) ∘ σ.symm = D := by funext b; simp
  rw [e0] at t3
  rw [h'.uniq T hZ h.1 t3]
  exact s2

/-- the transport -/
noncomputable def tr (hY : Rch S Y) (hZ : Rch S Z) (i : Itv Y Z) (a : Ob F e Y) : Ob F e Z :=
  ⟨(Rl.ex T hF hY hZ i a.2.1 a.2.2).choose, (Rl.ex T hF hY hZ i a.2.1 a.2.2).choose_spec.1.1, (Rl.ex T hF hY hZ i a.2.1 a.2.2).choose_spec.1.2.1⟩

theorem tr_rl (hY : Rch S Y) (hZ : Rch S Z) (i : Itv Y Z) (a : Ob F e Y) : Rl F e Y Z a.1 (tr T hF hY hZ i a).1 := (Rl.ex T hF hY hZ i a.2.1 a.2.2).choose_spec.1

theorem tr_inj (hY : Rch S Y) (hZ : Rch S Z) (i : Itv Y Z) : Function.Injective (tr T hF hY hZ i) := fun a a' h => by
  refine Subtype.ext ((Rl.ex T hF hY hZ i a.2.1 a.2.2).choose_spec.2 _ a'.2.1 a'.2.2 ?_)
  have := tr_rl T hF hY hZ i a'
  rw [← h] at this
  exact this

theorem tr_eq (hY : Rch S Y) (hZ : Rch S Z) (i : Itv Y Z) (a : Ob F e Y) {D : B → X} (h : Rl F e Y Z a.1 D) : (tr T hF hY hZ i a).1 = D := (tr_rl T hF hY hZ i a).uniq T hY a.2.1 h

/-- **the transport is onto**: go on to the shift of `Y`; the labelled facets for `Y` and for its shift are the same in number -/
theorem tr_bij (hY : Rch S Y) (hZ : Rch S Z) (i : Itv Y Z) : Function.Bijective (tr (F := F) T hF hY hZ i) := by
  have := ob_fin (F := F) (e := e) Y
  have := ob_fin (F := F) (e := e) Z
  have sY := (T.rigid Y hY).1
  obtain ⟨W, hW, eW⟩ := T.g5a Y hY 1 (by norm_num) (Up Y 1) (isExtCl_up _ _) (fun E h => Up.mono (by norm_num) ((up_shift 1 (show (1:ℤ) + 1 = 2 by norm_num)).2 h)) (fun _ h => h) fun _ h => Up.mono (by norm_num) h
  have rW := hW.rch hY
  have := ob_fin (F := F) (e := e) W
  have u1 : ∀ E, Up (fun i => (Y i)⟦(1:ℤ)⟧) 0 E ↔ Up Y 1 E := fun E => by simpa using HEARTS.up_shifted Y (Equiv.refl B) 1 0 E
  obtain ⟨π, hπ⟩ := m1e W (fun i => (Y i)⟦(1:ℤ)⟧) (T.rigid W rW).1 (HEARTS.smc_shift1 sY) fun E => ((eW E).symm.trans (u1 E).symm)
  have c1 := T.shift Y W π hY rW hπ
  have iW : Itv Z W := ⟨fun E hE => (eW E).1 ((up_shift (-1) (by norm_num)).1 (i.2 _ ((up_shift (-1) (by norm_num)).2 hE))), fun E hE => i.1 E ((eW E).2 hE)⟩
  let back : Ob F e W → Ob F e Y := fun a => ⟨a.1 ∘ π.symm, LF_perm a.2.1 _, by
    funext i j; rw [col_perm, a.2.2, c1]; simp⟩
  have hb : Function.Injective back := fun a a' h => Subtype.ext (funext fun b => by simpa [back] using congrFun (congrArg Subtype.val h) (π b))
  exact (tr_inj T hF hY hZ i).bijective_of_nat_card_le ((Nat.card_le_card_of_injective _ (tr_inj T hF hZ rW iW)).trans (Nat.card_le_card_of_injective _ hb))

end Cat

end CONFN

end

section

namespace CONFN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated VIII10C.CatStab SMCD FLATCHARTS SIMPLY

universe v u

/-- the function of a map of `Gp` -/
def app {a b : Gp} (f : a ⟶ b) : a.t → b.t := (show a.t ≃ b.t from f)

section Cat

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [Fintype B] [DecidableEq B] {S Y Z V : B → C}

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] {P : PM X E} (F : Nxt P)

/-- **The family of the labelled facets** (G6 for `N`): one labelled facet `a Y` for each reachable collection `Y`, with the value `As` at `S`.
(`lf`) `a Y` has the colours of `Y`; (`tilt`) a forward tilt at `k` is the next flip at `k`; (`names`) other names of the members give the same new names of the vertices;
(`itv`) for `Z` in the interval of `Y` the two facets are linked and the classes of `Z` over `Y` are the matrix `H` of the pair; (`inj`) in the interval of `Y` the facet fixes the class of the collection. -/
structure Fam (S : B → C) (e : (B → C) → B → B → ℤ) (As : B → X) (a : (B → C) → B → X) : Prop where
  start : a S = As
  lf : ∀ Y, Rch S Y → LF P (a Y) ∧ F.col (a Y) = e Y
  tilt : ∀ (Y Y' : B → C) (k : B), Rch S Y → Fwd Y k Y' → a Y' = F.fl (a Y) k
  names : ∀ (Y Y' : B → C) (σ : B ≃ B), Rch S Y → Rch S Y' → (∀ i, Nonempty (Y' i ≅ Y (σ i))) → a Y' = a Y ∘ σ
  itv : ∀ Y Z : B → C, Rch S Y → Rch S Z → Itv Y Z → P.lk (im (a Y)) (im (a Z)) ∧ CM P Y Z (a Y) (a Z)
  inj : ∀ Y Z Z' : B → C, Rch S Y → Rch S Z → Rch S Z' → Itv Y Z → Itv Y Z' → im (a Z) = im (a Z') → ∀ E, Up Z 0 E ↔ Up Z' 0 E

variable {F} {A As D D' : B → X} [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear ℂ] {e : (B → C) → B → B → ℤ} {R : B → (B → B → ℤ) → (B → B → ℤ) → Prop} (T : Tilts S e R)
  (hF : ∀ (D : B → X) (k : B), LF P D → R k (F.col D) (F.col (F.fl D k)))

include T

/-- the value at `S`, the rule for a forward tilt, and the same value for isomorphic collections fix the family -/
theorem fam_uniq {a a' : (B → C) → B → X} (h : Fam F S e As a) (h' : Fam F S e As a') : ∀ Y, Rch S Y → a Y = a' Y := by
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  intro Y hY
  induction hY with
  | @base Y i =>
    rw [h.names S Y (Equiv.refl B) hS (.base i) i, h'.names S Y (Equiv.refl B) hS (.base i) i, h.start, h'.start]
  | @fwd Y Y' k hY hk ih => rw [h.tilt Y Y' k hY hk, h'.tilt Y Y' k hY hk, ih]
  | @bwd Y Y' k hY hk ih =>
    have r := T.rigid Y hY
    have hk' := ((m2b Y k r.1 (r.2 k)).2 Y' hk).2.2
    have hY' : Rch S Y' := .bwd hY hk
    refine fl_inj F (h.lf Y' hY').1 (h'.lf Y' hY').1 (k := k) ?_
    rw [← h.tilt Y' Y k hY' hk', ← h'.tilt Y' Y k hY' hk', ih]

include hF

/-- the transports of the labelled facets, as a system on the classes of the reachable collections -/
theorem sys : ∃ c : ∀ U V : Cls S, Ob F e (rp U) → Ob F e (rp V), (∀ U a, c U U a = a) ∧ (∀ U V W a, c V W (c U V a) = c U W a) ∧
    ∀ (U V : Cls S) (_ : Itv (rp U) (rp V)) a, Rl F e (rp U) (rp V) a.1 (c U V a).1 := by
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  have g2 : ∀ Y, Rch S Y → SMC Y := fun Y hY => (T.rigid Y hY).1
  have g5a : ∀ Y, Rch S Y → ∀ m : ℤ, 0 ≤ m → ∀ U : C → Prop, IsExtCl U → (∀ E, U E → U (E⟦(1:ℤ)⟧)) → (∀ E, Up Y m E → U E) → (∀ E, U E → Up Y 0 E) → ∃ Z, Tlt Y Z ∧ ∀ E, U E ↔ Up Z 0 E :=
    fun Y hY m hm U h1 h2 h3 h4 => by obtain ⟨Z, hZ, e⟩ := T.g5a Y hY m hm U h1 h2 h3 h4; exact ⟨Z, fch_tlt hZ, e⟩
  have g5c := T.g5c
  have sm : ∀ U : Cls S, SMC (rp U) := fun U => g2 _ (rp_rch U)
  have shc1 : ∀ (Y : B → C) (E : C), Up Y 0 E → Up Y 0 (E⟦(1:ℤ)⟧) := fun Y E h => up_sh1 Y h
  let cov : Cls S → Cls S → Prop := fun U V => ∃ (Y Y' : B → C) (k : B), Rch S Y ∧ Fwd Y k Y' ∧ U.1 = Up Y 0 ∧ V.1 = Up Y' 0
  have chn : ∀ {Y Z : B → C} (h : Tlt Y Z) (U A : Cls S), Rch S Y → U.1 = Up Y 0 → A.1 = Up Z 0 → Relation.ReflTransGen cov U A := by
    intro Y Z h U
    induction h with
    | refl => intro A _ e e'; rw [show U = A from Subtype.ext (e.trans e'.symm)]
    | @tail Z Z' h h' ih =>
      intro A hY e e'
      obtain ⟨k, hk⟩ := h'
      have hZ := tlt_rch h hY
      exact (ih ⟨Up Z 0, Z, hZ, rfl⟩ hY e rfl).tail ⟨Z, Z', k, hZ, hk, rfl, e'⟩
  have glb : ∀ U V : Cls S, ∃ Z : Cls S, ∀ E, Z.1 E ↔ U.1 E ∧ V.1 E := by
    intro U V
    obtain ⟨m, hm, hb⟩ := bound (sm U) (sm V)
    obtain ⟨Z, hZ, e⟩ := g5a _ (rp_rch U) m hm (fun E => Up (rp U) 0 E ∧ Up (rp V) 0 E)
      (IsExtCl.of (fun E h => ⟨.zero h, .zero h⟩) fun A E D t h h' => ⟨.tri t h.1 h'.1, .tri t h.2 h'.2⟩)
      (fun E h => ⟨shc1 _ E h.1, shc1 _ E h.2⟩) (fun E h => ⟨Up.mono hm h, hb E h⟩) (fun E h => h.1)
    exact ⟨⟨Up Z 0, Z, tlt_rch hZ (rp_rch U), rfl⟩, fun E => by rw [rp_iff U, rp_iff V]; exact (e E).symm⟩
  have cl : ∀ {U V : Cls S}, cov U V → V < U := by
    rintro U V ⟨Y, Y', k, hY, hk, e, e'⟩
    refine lt_of_le_not_ge (fun E h => ?_) fun h => fwd_not_le (g2 Y hY) hk ?_
    · rw [e]; rw [e'] at h; exact fwd_le (g2 Y hY) hk E h
    · rw [← e']; exact h _ (by rw [e]; exact up_gen Y k)
  have ci : ∀ {U V : Cls S}, cov U V → Itv (rp U) (rp V) := by
    rintro U V ⟨Y, Y', k, hY, hk, e, e'⟩
    have hi := fwd_itv (g2 Y hY) hk
    refine ⟨fun E h => ?_, fun E h => ?_⟩
    · rw [← rp_iff V, e']
      refine hi.1 E ((up_shift (-1) (by norm_num)).1 (?_ : Up Y 0 (E⟦(-1:ℤ)⟧)))
      rw [← e, rp_iff]; exact (up_shift (-1) (by norm_num)).2 h
    · rw [← rp_iff U, e]; rw [← rp_iff V, e'] at h; exact hi.2 E h
  let Sy : Sys (Cls S) Gp :=
    { ob := fun U => ⟨Ob F e (rp U)⟩
      cov := cov
      itv := fun U A => Itv (rp U) (rp A)
      T := fun U A h => Equiv.ofBijective _ (tr_bij T hF (rp_rch U) (rp_rch A) h)
      T_refl := fun U => Equiv.ext fun a => Subtype.ext (tr_eq T hF (rp_rch U) (rp_rch U) (itv_refl _) a (.base a.2.1 a.2.2))
      T_step := fun {U A A'} h h' c => by
        obtain ⟨Y, Y', k, hY, hk, e1, e2⟩ := id c
        refine Equiv.ext fun a => Subtype.ext ?_
        exact tr_eq T hF (rp_rch U) (rp_rch A') h' a (.tri T hF (rp_rch U) (rp_rch A) (rp_rch A') h h' hY hk (fun E => by rw [← rp_iff, e1]) (fun E => by rw [← rp_iff, e2]) a.2.1
          (tr_rl T hF (rp_rch U) (rp_rch A) h a) (tr_rl T hF (rp_rch A) (rp_rch A') (ci c) _))
      cov_lt := cl
      cov_itv := ci
      itv_le := fun {U A} h E hE => (rp_iff U E).2 (h.2 E ((rp_iff A E).1 hE))
      itv_refl := fun U => ⟨fun E h => Up.mono (by norm_num) h, fun E h => h⟩
      itv_mid := fun {U V A} h hA hV => ⟨fun E hE => (rp_iff V E).1 (hA E ((rp_iff A E).2 (h.1 E hE))), fun E hE => (rp_iff U E).1 (hV E ((rp_iff V E).2 hE))⟩
      chain := fun {U A} h => by
        obtain ⟨m, hm, hb⟩ := bound (sm U) (sm A)
        obtain ⟨Z, hZ, e⟩ := g5a _ (rp_rch U) m hm (Up (rp A) 0) (isExtCl_up _ _) (shc1 _) hb fun E hE => (rp_iff U E).1 (h E ((rp_iff A E).2 hE))
        exact chn hZ U A (rp_rch U) (rp_up U) ((rp_up A).trans (funext fun E => propext (e E)))
      meet := fun {U V W} hV hW => by
        obtain ⟨Z, hZ⟩ := glb V W
        refine ⟨Z, ⟨fun E hE => ?_, fun E hE => ?_⟩, fun E hE => ((hZ E).1 hE).1, fun E hE => ((hZ E).1 hE).2, fun m h h' E hE => (hZ E).2 ⟨h E hE, h' E hE⟩⟩
        · exact (rp_iff Z E).1 ((hZ E).2 ⟨(rp_iff V E).2 ((ci hV).1 E hE), (rp_iff W E).2 ((ci hW).1 E hE)⟩)
        · exact (rp_iff U E).1 ((cl hV).le E ((hZ E).1 ((rp_iff Z E).2 hE)).1)
      dir := fun U V => by
        obtain ⟨Z, hZ⟩ := glb U V
        exact ⟨Z, fun E hE => ((hZ E).1 hE).1, fun E hE => ((hZ E).1 hE).2⟩
      fin := fun m U => by
        obtain ⟨p, hp, hb⟩ := bound (g2 S hS) (sm m)
        obtain ⟨q, hq, hb'⟩ := bound (sm U) (g2 S hS)
        refine Set.Finite.of_finite_image (f := Subtype.val) ((g5c (max p q)).subset ?_) Subtype.val_injective.injOn
        rintro _ ⟨V, ⟨h, h'⟩, rfl⟩
        refine ⟨rp V, rp_rch V, rp_up V, fun E hE => (rp_iff V E).1 (h E ((rp_iff m E).2 (hb E (Up.mono (le_max_left _ _) hE)))), fun E hE => ?_⟩
        have h2 : Up (rp U) q (E⟦q⟧) := (up_shift q (zero_add q)).2 ((rp_iff U E).1 (h' E ((rp_iff V E).2 hE)))
        exact Up.mono (neg_le_neg (le_max_right p q)) ((up_shift q (by ring)).1 (hb' _ h2)) }
  obtain ⟨c, c1, c2⟩ := Sy.one_family
  refine ⟨fun U V => app (c U V), fun U a => ?_, fun U V W a => ?_, fun U V h a => ?_⟩
  · exact congrArg (fun f => app f a) ((c2 U U (itv_refl _)).trans (Sy.T_refl U))
  · exact congrArg (fun f => app f a) (c1 U V W)
  · have h1 : (app (c U V) a : Ob F e (rp V)) = tr T hF (rp_rch U) (rp_rch V) h a := congrArg (fun f => app f a) (c2 U V h)
    change Rl F e _ _ a.1 (app (c U V) a : Ob F e (rp V)).1
    rw [h1]
    exact tr_rl T hF (rp_rch U) (rp_rch V) h a

/-- **G6 for `N`**: for each labelled facet `As` with the colours of `S` there is a family, and only one -/
theorem family (hA : LF P As) (cA : F.col As = e S) : ∃ a, Fam F S e As a := by
  classical
  obtain ⟨c, c0, c1, c2⟩ := sys (F := F) T hF
  have hS : Rch S S := .base fun i => ⟨Iso.refl _⟩
  let cl : ∀ Y, Rch S Y → Cls S := fun Y hY => ⟨Up Y 0, Y, hY, rfl⟩
  have nm : ∀ Y (hY : Rch S Y), ∃ σ : B ≃ B, ∀ i, Nonempty (Y i ≅ rp (cl Y hY) (σ i)) := fun Y hY =>
    m1e Y _ (T.rigid Y hY).1 (T.rigid _ (rp_rch _)).1 fun E => rp_iff (cl Y hY) E
  choose s hs using nm
  let A0 : Ob F e (rp (cl S hS)) := ⟨As ∘ (s S hS).symm, LF_perm hA _, by
    funext i j
    rw [col_perm, cA, T.perm S _ _ hS (rp_rch (cl S hS)) (hs S hS)]; simp⟩
  let a : (B → C) → B → X := fun Y => if h : Rch S Y then (c (cl S hS) (cl Y h) A0).1 ∘ s Y h else As
  have ha : ∀ Y (h : Rch S Y), a Y = (c (cl S hS) (cl Y h) A0).1 ∘ s Y h := fun Y h => dif_pos h
  have lf : ∀ Y, Rch S Y → LF P (a Y) ∧ F.col (a Y) = e Y := fun Y hY => by
    rw [ha Y hY]
    refine ⟨LF_perm (c _ _ A0).2.1 _, ?_⟩
    funext i j
    rw [col_perm, (c _ _ A0).2.2, T.perm Y _ _ hY (rp_rch (cl Y hY)) (hs Y hY)]
  have key : ∀ Y Z : B → C, Rch S Y → Rch S Z → Itv Y Z → Rl F e Y Z (a Y) (a Z) := fun Y Z hY hZ i => by
    have i1 : Itv (rp (cl Y hY)) (rp (cl Z hZ)) := itv_re (fun E => rp_iff (cl Y hY) E) (fun E => rp_iff (cl Z hZ) E) i
    have := c2 _ _ i1 (c (cl S hS) (cl Y hY) A0)
    rw [c1] at this
    rw [ha Y hY, ha Z hZ]
    exact (this.re T (rp_rch _) hZ (hs Z hZ)).reL (hs Y hY)
  refine ⟨a, ?_, lf, fun Y Y' k hY hk => ?_, fun Y Y' σ hY hY' i => ?_, fun Y Z hY hZ i => (key Y Z hY hZ i).2.2, fun Y Z Z' hY hZ hZ' i i' hi => ?_⟩
  · rw [ha S hS, c0]; funext b; simp [A0]
  · have hY' : Rch S Y' := .fwd hY hk
    have i := fwd_itv (T.rigid Y hY).1 hk
    exact (key Y Y' hY hY' i).uniq T hY (lf Y hY).1 ((Rl.base (lf Y hY).1 (lf Y hY).2).step T hF hY (lf Y hY).1 hY (itv_refl Y) i hk)
  · have e1 : cl Y' hY' = cl Y hY := Subtype.ext (funext fun E => propext (up_re i))
    have e2 : s Y' hY' = σ.trans (s Y hY) := by
      refine names_uniq (Y := Y') (T.rigid _ (rp_rch (cl Y hY))).1 (fun j => by have := hs Y' hY' j; rwa [e1] at this) fun j => ?_
      obtain ⟨f⟩ := i j
      obtain ⟨g⟩ := hs Y hY (σ j)
      exact ⟨f ≪≫ g⟩
    rw [ha Y hY, ha Y' hY', e2, e1]; rfl
  · obtain ⟨l1, -, -, n, n1, n2⟩ := key Y Z hY hZ i
    obtain ⟨l2, -, -, n', n1', n2'⟩ := key Y Z' hY hZ' i'
    have hx : ∀ b, ∃ d, a Z d = a Z' b := fun b => mem_im'.1 (hi ▸ mem_im (a Z') b)
    choose p hp using hx
    have pi : Function.Injective p := fun b b' h => l2.1 (by rw [← hp b, ← hp b', h])
    refine m6cls Y Z Z' (T.rigid Y hY).1 (T.rigid Z hZ).1 (T.rigid Z' hZ').1 i i' (basY T hZ) ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.1 pi), fun b => ?_⟩
    rw [n1', Equiv.ofBijective_apply, n1]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (n' b x : ℝ) = n (p b) x := by rw [n2, n2']; unfold HH; rw [hp, hi]
    rw [show n' b x = n (p b) x by exact_mod_cast this]

end Cat

end CONFN

end

section

namespace CONFN

/-- the rule of the colours at the label `k`, for tables with the diagonal 0 -/
def RU {B : Type} (N : ℤ) (k : B) (q q' : B → B → ℤ) : Prop := (∀ i, q' i i = 0) ∧ COLRULE.Tab N q' ∧ COLRULE.Flip N q q' k

theorem ru_fn {B : Type} {N : ℤ} {k : B} {q q1 q2 : B → B → ℤ} (h1 : RU N k q q1) (h2 : RU N k q q2) : q1 = q2 := by
  obtain ⟨d1, t1, f1⟩ := h1
  obtain ⟨d2, t2, f2⟩ := h2
  have a1 : ∀ i, i ≠ k → q1 i k = q2 i k := fun i hi => by rw [f1.one i hi, f2.one i hi]
  have a2 : ∀ i l, i ≠ k → l ≠ k → i ≠ l → q i k = 1 → q l k ≠ 1 → q1 i l = q2 i l := fun i l hi hl h c c' => by rw [f1.thr i l hi hl h c c', f2.thr i l hi hl h c c']
  funext i j
  by_cases hij : i = j
  · subst hij; rw [d1, d2]
  by_cases hj : j = k
  · subst hj; exact a1 i hij
  by_cases hi : i = k
  · subst hi
    have := a1 j hj
    have := t1 i j hij
    have := t2 i j hij
    omega
  by_cases ci : q i k = 1 <;> by_cases cj : q j k = 1
  · rw [f1.two i j hi hj hij (by simp [ci, cj]), f2.two i j hi hj hij (by simp [ci, cj])]
  · exact a2 i j hi hj hij ci cj
  · rw [f1.fou i j hi hj hij ci cj, f2.fou i j hi hj hij ci cj, a2 j i hj hi (Ne.symm hij) cj ci]
  · rw [f1.two i j hi hj hij (by simp [ci, cj]), f2.two i j hi hj hij (by simp [ci, cj])]

/-- the rule uses only the entries off the diagonal -/
theorem flip_congr {B : Type} {N : ℤ} {q q' p p' : B → B → ℤ} {k : B} (h : ∀ i j, i ≠ j → q i j = p i j) (h' : ∀ i j, i ≠ j → q' i j = p' i j) (f : COLRULE.Flip N q q' k) : COLRULE.Flip N p p' k where
  one i hi := by rw [← h i k hi, ← h' i k hi, f.one i hi]
  two i l hi hl hil := by rw [← h i k hi, ← h l k hl, ← h' i l hil, ← h i l hil]; exact f.two i l hi hl hil
  thr i l hi hl hil := by rw [← h i k hi, ← h l k hl, ← h' i l hil, ← h i l hil, ← h k l hl.symm]; exact f.thr i l hi hl hil
  fou i l hi hl hil := by rw [← h i k hi, ← h l k hl, ← h' i l hil, ← h' l i hil.symm]; exact f.fou i l hi hl hil

end CONFN

end

section

namespace CONFN

open F1 F16 FUSSPL VIII11M FMSH FLATCHARTS COLFAN

open OBCOL (Col COEF SUMN TIMES)

open FIVEFLIPS (Rem)

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

def FLIPF (χ : Bicolouring cs) (st : B → B) (m : ℕ) [DecidableEq B] : Prop :=
  ∀ C, IsCl χ st m C → ∀ (b : B → ℤ × B), Enu χ st m C b → ∀ (k : B) (e : ℤ → ℤ × B), Lst χ st m (Rem χ st m C (b k)) e → e 0 = b k →
    ∀ q q' : B → B → ℕ, (∀ i j, i ≠ j → Col χ st m C (b i) (b j) (q i j)) →
      (∀ i j, i ≠ j → Col χ st m (ad χ st m (Rem χ st m C (b k)) (e 1)) (Function.update b k (e 1) i) (Function.update b k (e 1) j) (q' i j)) →
      COLRULE.Flip ((m : ℤ) + 2) (fun i j => (q i j : ℤ)) (fun i j => (q' i j : ℤ)) k

/-- the colour of the vertex `x` of the facet `A` to its vertex `a` -/
def IsQ (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (x a : Set ((ℤ × B) × (B →₀ ℝ))) (q : ℕ) : Prop :=
  ∃ C y f x0 a0, Fct χ st m C y f (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∧ x0 ∈ C ∧ a0 ∈ C ∧ x = cl χ st m x0 (y x0) ∧ a = cl χ st m a0 (y a0) ∧ Col χ st m C x0 a0 q

open Classical in
noncomputable def qF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (x a : Set ((ℤ × B) × (B →₀ ℝ))) : ℤ :=
  if h : ∃ q, IsQ χ st m A x a q then h.choose else 0

/-- `v` is the vertex that comes at the next flip in the place of the vertex `a` of the facet `A` -/
def IsN (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (a v : Set ((ℤ × B) × (B →₀ ℝ))) : Prop :=
  ∃ C y f a0 e K, Fct χ st m C y f (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∧ a0 ∈ C ∧ a = cl χ st m a0 (y a0) ∧ Chn χ st m C a0 e K ∧ v = nwv χ st m y a0 (e 1) (K 0)

open Classical in
noncomputable def nF (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (a : Set ((ℤ × B) × (B →₀ ℝ))) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  if h : ∃ v, IsN χ st m A a v then h.choose else a

end Defs

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C C' : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hst

/-- a vertex over the place `b` -/
theorem vtx_at {A : Set Cl} (hA : Fct χ st m C y f A) {b : ℤ × B} {u : V} (h : cl χ st m b u ∈ A) : b ∈ C ∧ cl χ st m b u = cl χ st m b (y b) := by
  obtain ⟨a, ha, e⟩ := (hA.vec _).1 h
  obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 e.symm
  subst h1
  exact ⟨hA.clu.1.sh a ha k, by rw [e, FIVEFLIPS.vtx_lift hM χ hst hA ha k]⟩

theorem clu_un {A : Set Cl} (hA : Fct χ st m C y f A) (hA' : Fct χ st m C' y' f' A) : C = C' :=
  Set.Subset.antisymm (fun b hb => (vtx_at hM χ hst hA' ((hA.vec _).2 ⟨b, hb, rfl⟩)).1) fun b hb => (vtx_at hM χ hst hA ((hA'.vec _).2 ⟨b, hb, rfl⟩)).1

theorem cl_sl {b b' : ℤ × B} {u u' : V} (h : cl χ st m b u = cl χ st m b' u') : SL χ st m b b' := by
  obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h
  exact ⟨k, h1⟩

include hm2

theorem isq_un (hS : SUMN χ st m) (hA : Fct χ st m C y f (A : Set Cl)) {x0 a0 : ℤ × B} (hx : x0 ∈ C) (ha : a0 ∈ C) (hne : ¬ SL χ st m a0 x0) {q q' : ℕ} (hq : Col χ st m C x0 a0 q)
    (h : IsQ χ st m A (cl χ st m x0 (y x0)) (cl χ st m a0 (y a0)) q') : q' = q := by
  obtain ⟨C', y', f', x', a', hA', hx', ha', ex, ea, hq'⟩ := h
  obtain rfl := clu_un hM χ hst hA hA'
  have sx := cl_sl hM χ hst ex
  obtain ⟨p, rfl⟩ := cl_sl hM χ hst ea
  have h1 := col_sh hM χ hst hS hm2 hA.clu ha hx hne p hq
  have h2 := col_sh1 hM χ hst (SL_symm hM χ hst sx) hq'
  exact col_un χ hS hA.clu ha' hx (fun h => hne (SL_trans hM χ hst ⟨p, rfl⟩ h)) h2 h1

theorem qF_eq (hS : SUMN χ st m) (hA : Fct χ st m C y f (A : Set Cl)) {x0 a0 : ℤ × B} (hx : x0 ∈ C) (ha : a0 ∈ C) (hne : ¬ SL χ st m a0 x0) {q : ℕ} (hq : Col χ st m C x0 a0 q) :
    qF χ st m A (cl χ st m x0 (y x0)) (cl χ st m a0 (y a0)) = q := by
  have h : ∃ q, IsQ χ st m A (cl χ st m x0 (y x0)) (cl χ st m a0 (y a0)) q := ⟨q, C, y, f, x0, a0, hA, hx, ha, rfl, rfl, hq⟩
  unfold qF
  rw [dif_pos h, isq_un hM χ hm2 hst hS hA hx ha hne hq h.choose_spec]

theorem nF_is (hA : A ∈ Fs χ st m) {a : Cl} (ha : a ∈ A) : IsN χ st m A a (nF χ st m A a) := by
  obtain ⟨C, y, f, h⟩ := fct_of hM χ (by omega) hst hA
  obtain ⟨a0, h0, e0⟩ := (h.vec a).1 ha
  obtain ⟨e, K, hc⟩ := chn_ex hM χ hst hm2 h.clu h0
  have hx : ∃ v, IsN χ st m A a v := ⟨_, C, y, f, a0, e, K, h, h0, e0, hc, rfl⟩
  unfold nF
  rw [dif_pos hx]
  exact hx.choose_spec

theorem isNext (hC : IsCl χ st m C) {a : ℤ × B} (ha : a ∈ C) {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ} (h : Chn χ st m C a e K) :
    FIVEFLIPS.IsNext χ st m (Rem χ st m C a) a (e 1) 1 (K 0) := by
  have hm : 1 ≤ m := by omega
  have eC : ∀ {b}, Cpn χ st m (Rem χ st m C a) b → VIII11C.Cpl χ (VIII11J.om M) st m (Rem χ st m C a) b := by
    intro b
    have e : (Rem χ st m C a ∪ Set.range fun k : ℤ => FUSSPL.shk χ st m k b) = ad χ st m (Rem χ st m C a) b := by
      ext x; unfold ad SL; simp only [Set.mem_union, Set.mem_range, Set.mem_setOf_eq, eq_comm]
    unfold VIII11C.Cpl Cpn
    rw [VIII11J.mcl_cl hM χ hst hm, e]; exact id
  have c0 := h.lst.cp 0
  have c1 := h.lst.cp 1
  have l0 := h.lst.lo 0
  have h0 := h.lst.hi 0
  have r0 := h.rel 0
  have v0 := h.lst.val 0 1 hm
  simp only [zero_add, h.zero, Nat.cast_one, pow_one] at c0 c1 l0 h0 r0 v0
  have hpl : ∀ e ∈ (K 0).support, IsPl χ e := fun e he => hC.1.pl e (r0.1 e he).1.1
  refine ⟨eC c0, eC c1, l0, h0, one_pos, r0.1, ?_, by rw [v0]; norm_num⟩
  have e1 : (K 0).sum (fun e r => r • dv χ e) = (K 0).sum (fun e r => r • lv χ e) - ρ cs (Bicolouring.prod χ false * Bicolouring.prod χ true) ((K 0).sum fun e r => r • lv χ e) := by
    unfold Finsupp.sum
    rw [map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e he => by rw [map_smul, ← smul_sub, ← dl hM χ (hpl e he)]
  rw [one_smul, e1, ← r0.2, map_add, dl hM χ c0.1, dl hM χ c1.1]; abel

/-- the coefficient of the next flip is 1 for the colour 1, and 0 else -/
theorem cfe_eq (hK : COEF χ st m) (hS : SUMN χ st m) (hA : Fct χ st m C y f (A : Set Cl)) {a0 x0 : ℤ × B} (ha : a0 ∈ C) (hx : x0 ∈ C) (hne : ¬ SL χ st m a0 x0)
    {e : ℤ → ℤ × B} {K : ℤ → (ℤ × B) →₀ ℝ} (h : Chn χ st m C a0 e K) :
    cfe χ st m y (K 0) (cl χ st m x0 (y x0)) = if qF χ st m A (cl χ st m x0 (y x0)) (cl χ st m a0 (y a0)) = 1 then 1 else 0 := by
  classical
  obtain ⟨q, hq⟩ := col_ex χ hS hA.clu ha hx hne
  rw [qF_eq hM χ hm2 hst hS hA hx ha hne hq]
  have r0 := h.rel 0
  have hi := h.lst.hi 0
  simp only [zero_add] at r0 hi
  have hL := h_le_L χ hm2
  unfold cfe
  by_cases h1 : ∃ x', SL χ st m x0 x' ∧ K 0 x' ≠ 0
  · obtain ⟨x', s1, k1⟩ := h1
    have q1 : q = 0 + 1 := col_un χ hS hA.clu ha hx hne hq (col_of χ h (j := 0) (by omega) s1 (by exact_mod_cast k1))
    have k2 : K 0 x' = 1 := (hK _ e (rem_pc hM χ hst hm2 hA.clu ha) h.lst 0 (K 0) (by simpa using r0) x').resolve_left k1
    obtain ⟨p, rfl⟩ := s1
    rw [Finset.sum_eq_single_of_mem _ (Finsupp.mem_support_iff.2 k1) fun z hz hzx => ?_]
    · rw [if_pos (FIVEFLIPS.vtx_lift hM χ hst hA hx p), k2, q1]; simp
    · refine if_neg fun e0 => hzx ?_
      have s2 : SL χ st m (shk χ st m p x0) z := SL_trans hM χ hst (SL_symm hM χ hst ⟨p, rfl⟩) (SL_symm hM χ hst (cl_sl hM χ hst e0))
      have b1 := r0.1 z hz
      have b2 := r0.1 _ (Finsupp.mem_support_iff.2 k1)
      exact (win_ne hM χ (s := (e 0).1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ s2).symm
  · push_neg at h1
    refine (Finset.sum_eq_zero fun z hz => if_neg fun e0 => Finsupp.mem_support_iff.1 hz (h1 z (SL_symm hM χ hst (cl_sl hM χ hst e0)))).trans ?_
    rw [if_neg]
    intro q1
    have q1 : q = 1 := by exact_mod_cast q1
    obtain ⟨j, x', hj, h2, h3, h4⟩ := col_pos hM χ hst hS hm2 hA.clu h ha hx hne hq (by omega)
    have : j = 0 := by omega
    subst this
    exact h4 (h1 x' h3)

/-- **the fan with the next flip and the colours** -/
noncomputable def NM (hK : COEF χ st m) (hS : SUMN χ st m) : Nxt (MP hM χ hm2 hst) where
  nx := nF χ st m
  q := qF χ st m
  flip := by
    intro A hA a ha A₀ hl h0
    obtain ⟨C, y, f, a0, e, K, hF, h1, e1, hc, e2⟩ := nF_is hM χ hm2 hst hA ha
    subst e1
    obtain ⟨g1, g2, g3, -⟩ := flipB_ex hM χ hm2 hst hF h1 true (q0 := e 1) (c0 := 1) (g := K 0) (by rw [if_pos rfl]; exact isNext hM χ hm2 hst hF.clu h1 hc) A₀ hl fun x hx => by
      have h := h0 x hx; change 0 ≤ hV χ st m (A : Set Cl) _ x at h; simpa [bsg] using h
    rw [← e2] at g1 g2 g3
    refine ⟨g1, g2, fun x hx => (g3 x hx).trans ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun v hv => ?_
    obtain ⟨hv1, hv2⟩ := Finset.mem_erase.1 hv
    obtain ⟨x0, hx0, rfl⟩ := (hF.vec v).1 hv2
    rw [cfe_eq hM χ hm2 hst hK hS hF h1 hx0 (fun ⟨p, hp⟩ => hv1 (by rw [hp, FIVEFLIPS.vtx_lift hM χ hst hF h1 p])) hc]
    rfl

end Fan

end CONFN

end

section

namespace CONFN

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SMCD TOPN

section Cat

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]

variable {B : Type} [DecidableEq B] {Y Y' : B → C}

/-- the colours of the members of a collection, with the diagonal 0: `e_Y(i,j)` is the degree `d` with `1 ≤ d ≤ N-1` and `Hom(Y_i, Y_j[d]) ≠ 0`, and 0 if there is none -/
noncomputable def eY (N : ℤ) (Y : B → C) (i j : B) : ℤ := if i = j then 0 else COLCAT.colr N Y i j

open Classical in
/-- the choice in the definition of the colour -/
noncomputable def pick (p : ℤ → Prop) : ℤ := if h : ∃ d, p d then h.choose else 0

theorem colr_pick (N : ℤ) (Y : B → C) (i j : B) : COLCAT.colr N Y i j = pick fun d => 1 ≤ d ∧ d ≤ N - 1 ∧ ¬ HZ (Y i) ((Y j)⟦d⟧) := rfl

theorem eY_congr {N : ℤ} {π : B ≃ B} (h : ∀ i j (d : ℤ), HZ (Y' i) ((Y' j)⟦d⟧) ↔ HZ (Y (π i)) ((Y (π j))⟦d⟧)) (i j : B) : eY N Y' i j = eY N Y (π i) (π j) := by
  unfold eY
  rw [colr_pick, colr_pick]
  simp only [h, π.injective.eq_iff]

end Cat

/-- **the category side of 5.5 for `D_N`** -/
theorem tiltsN {N : ℤ} (hN : 3 ≤ N) {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hB : REDUC.DynR B) {S : B → DN.DQN B N} (hS : HEARTN.Simples N B S) :
    Tilts S (eY N) (RU N) := by
  obtain ⟨h1, -, h2, -, h3⟩ := (unitProof_TOPN N hN B hB).2.1 S hS
  have col := COLCAT.unitProof_COLCAT N hN B hB S hS
  have hs := (base_dqn hN hB hS).smc
  refine ⟨h1, h2, h3, ?_, fun Y Y' π _ _ a => ?_, fun Y Y' π _ _ a => ?_, fun Y Y' k hY hk => ?_, fun Y Y' k hY hk => ?_, fun k q q1 q2 => ru_fn⟩
  · obtain ⟨-, -, -, h, -⟩ := HEARTN.unitProof_HEARTN N hN B
    obtain ⟨b, -⟩ := ((h (REDUC.dyn_circ hB)).1.2 S hS).2.1
    exact ⟨b⟩
  · refine eY_congr fun i j d => ?_
    obtain ⟨f⟩ := a i
    obtain ⟨g⟩ := a j
    exact ⟨fun h => h.iso f.symm ((shiftFunctor _ d).mapIso g.symm), fun h => h.iso f ((shiftFunctor _ d).mapIso g)⟩
  · refine eY_congr fun i j d => ?_
    obtain ⟨f⟩ := a i
    obtain ⟨g⟩ := a j
    have e : HZ ((Y (π i))⟦(1:ℤ)⟧) (((Y (π j))⟦(1:ℤ)⟧)⟦d⟧) ↔ HZ (Y (π i)) ((Y (π j))⟦d⟧) :=
      ⟨fun h => (hz_sh (a := d) (b := 1 + d) (by omega)).1 (h.isoR (shc _ rfl).symm), fun h => ((hz_sh (a := d) (b := 1 + d) (by omega)).2 h).isoR (shc _ rfl)⟩
    rw [← e]
    exact ⟨fun h => h.iso f.symm ((shiftFunctor _ d).mapIso g.symm), fun h => h.iso f ((shiftFunctor _ d).mapIso g)⟩
  · obtain ⟨⟨c1, c2⟩, -⟩ := (col Y hY).2.2 k Y' hk
    refine ⟨c1, fun j hj => ?_⟩
    rw [c2 j hj, eY, if_neg hj]
    split_ifs <;> simp
  · obtain ⟨-, f, -⟩ := (col Y hY).2.2 k Y' hk
    have t := (col Y' (.fwd hY hk)).2.1
    have e0 : ∀ Y : B → DN.DQN B N, ∀ i j, i ≠ j → COLCAT.colr N Y i j = eY N Y i j := fun Y i j h => by rw [eY, if_neg h]
    refine ⟨fun i => by simp [eY], fun i j hij => ?_, flip_congr (e0 Y) (e0 Y') ⟨f.one, f.two, f.thr, f.fou⟩⟩
    rw [← e0 Y' i j hij, ← e0 Y' j i hij.symm]; exact t i j hij

end CONFN

end

section

namespace CONFN

open F1 F16 FUSSPL VIII11M FMSH FLATCHARTS COLFAN

open OBCOL (Col COEF SUMN TIMES)

open FIVEFLIPS (Rem)

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W}

include hM hst in
/-- lifts of the vertices of a labelled facet; one lift may be given before -/
theorem lifts {D : B → Cl} (hi : Function.Injective D) (hF : Fct χ st m C y f (im D : Set Cl)) {k : B} {a0 : ℤ × B} (h0 : a0 ∈ C) (e0 : D k = cl χ st m a0 (y a0)) :
    ∃ b : B → ℤ × B, b k = a0 ∧ (∀ i, b i ∈ C ∧ D i = cl χ st m (b i) (y (b i))) ∧ ∀ i j, i ≠ j → ¬ SL χ st m (b i) (b j) := by
  have h : ∀ i, ∃ p, p ∈ C ∧ D i = cl χ st m p (y p) ∧ (i = k → p = a0) := fun i => by
    by_cases hi : i = k
    · subst hi; exact ⟨a0, h0, e0, fun _ => rfl⟩
    · obtain ⟨p, h1, h2⟩ := (hF.vec _).1 (Finset.mem_coe.2 (mem_im D i))
      exact ⟨p, h1, h2, fun h => absurd h hi⟩
  choose b h1 h2 h3 using h
  refine ⟨b, h3 k rfl, fun i => ⟨h1 i, h2 i⟩, fun i j hij ⟨p, hp⟩ => hij (hi ?_)⟩
  rw [h2 i, h2 j, hp, FIVEFLIPS.vtx_lift hM χ hst hF (h1 i) p]

variable (hK : COEF χ st m) (hS : SUMN χ st m)

theorem rule_nm (h5 : FLIPF χ st m) (D : B → Cl) (k : B) (hD : LF (MP hM χ hm2 hst) D) :
    RU ((m : ℤ) + 2) k ((NM hM χ hm2 hst hK hS).col D) ((NM hM χ hm2 hst hK hS).col ((NM hM χ hm2 hst hK hS).fl D k)) := by
  set F := NM hM χ hm2 hst hK hS with hFd
  obtain ⟨C, y, f, a0, e, K, hF, h1, e1, hc, e2⟩ := nF_is hM χ hm2 hst hD.2 (mem_im D k)
  obtain ⟨b, bk, bD, bn⟩ := lifts hM χ hst hD.1 hF h1 e1
  subst bk
  set D' := F.fl D k with hD'
  have lD' : LF (MP hM χ hm2 hst) D' := fl_LF F hD k
  obtain ⟨C', y', f', hF'⟩ := fct_of hM χ (by omega) hst lD'.2
  have dk : D' k = cl χ st m (e 1) ((K 0).sum (fun e r => r • y e) - y (b k)) := by
    rw [hD', Nxt.fl, Function.update_self]; exact e2
  have dn : ∀ i, i ≠ k → D' i = cl χ st m (b i) (y (b i)) := fun i hi => by rw [hD', Nxt.fl, Function.update_of_ne hi]; exact (bD i).2
  have hx1 := vtx_at hM χ hst hF' (b := e 1) (by rw [← dk]; exact Finset.mem_coe.2 (mem_im D' k))
  have hxn : ∀ i, i ≠ k → b i ∈ C' ∧ D' i = cl χ st m (b i) (y' (b i)) := fun i hi => by
    have := vtx_at hM χ hst hF' (b := b i) (u := y (b i)) (by rw [← dn i hi]; exact Finset.mem_coe.2 (mem_im D' i))
    exact ⟨this.1, (dn i hi).trans this.2⟩
  have hC : C' = ad χ st m (Rem χ st m C (b k)) (e 1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_im'.1 (Finset.mem_coe.1 ((hF'.vec _).2 ⟨x, hx, rfl⟩))
      by_cases hik : i = k
      · subst hik; rw [dk] at hi; exact .inr (cl_sl hM χ hst hi)
      · rw [dn i hik] at hi
        obtain ⟨p, rfl⟩ := cl_sl hM χ hst hi
        exact .inl ⟨hF.clu.1.sh _ (bD i).1 p, fun h => bn k i (Ne.symm hik) (SL_trans hM χ hst h (SL_symm hM χ hst ⟨p, rfl⟩))⟩
    · rintro (⟨hx, hn⟩ | ⟨p, rfl⟩)
      · obtain ⟨i, hi⟩ := mem_im'.1 (Finset.mem_coe.1 ((hF.vec _).2 ⟨x, hx, rfl⟩))
        rw [(bD i).2] at hi
        obtain ⟨p, rfl⟩ := cl_sl hM χ hst hi
        refine hF'.clu.1.sh _ (hxn i fun hik => hn ⟨p, by rw [hik]⟩).1 p
      · exact hF'.clu.1.sh _ hx1.1 p
  let b' := Function.update b k (e 1)
  have b'k : b' k = e 1 := Function.update_self _ _ _
  have b'n : ∀ i, i ≠ k → b' i = b i := fun i hi => Function.update_of_ne hi _ _
  have b'D : ∀ i, b' i ∈ C' ∧ D' i = cl χ st m (b' i) (y' (b' i)) := fun i => by
    by_cases hi : i = k
    · subst hi; rw [b'k]; exact ⟨hx1.1, dk.trans hx1.2⟩
    · rw [b'n i hi]; exact hxn i hi
  have b's : ∀ i j, i ≠ j → ¬ SL χ st m (b' i) (b' j) := fun i j hij ⟨p, hp⟩ => hij (lD'.1 (by
    rw [(b'D i).2, (b'D j).2, hp, FIVEFLIPS.vtx_lift hM χ hst hF' (b'D i).1 p]))
  have enu : ∀ x ∈ C, ∃! i, SL χ st m (b i) x := fun x hx => by
    obtain ⟨i, hi⟩ := mem_im'.1 (Finset.mem_coe.1 ((hF.vec _).2 ⟨x, hx, rfl⟩))
    rw [(bD i).2] at hi
    have h1 := cl_sl hM χ hst hi
    refine ⟨i, h1, fun j hj => ?_⟩
    by_contra hij
    exact bn j i hij (SL_trans hM χ hst hj (SL_symm hM χ hst h1))
  have q0 : ∀ i j, ∃ n : ℕ, i ≠ j → Col χ st m C (b i) (b j) n := fun i j => by
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨n, hn⟩ := col_ex χ hS hF.clu (bD j).1 (bD i).1 (bn j i (Ne.symm hij)); exact ⟨n, fun _ => hn⟩
  have q0' : ∀ i j, ∃ n : ℕ, i ≠ j → Col χ st m C' (b' i) (b' j) n := fun i j => by
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨n, hn⟩ := col_ex χ hS hF'.clu (b'D j).1 (b'D i).1 (b's j i (Ne.symm hij)); exact ⟨n, fun _ => hn⟩
  choose q hq using q0
  choose q' hq' using q0'
  have cD : ∀ i j, i ≠ j → (q i j : ℤ) = F.col D i j := fun i j hij => by
    unfold Nxt.col
    rw [if_neg hij, (bD i).2, (bD j).2]
    exact (qF_eq hM χ hm2 hst hS hF (bD i).1 (bD j).1 (bn j i (Ne.symm hij)) (hq i j hij)).symm
  have cD' : ∀ i j, i ≠ j → (q' i j : ℤ) = F.col D' i j := fun i j hij => by
    unfold Nxt.col
    rw [if_neg hij, (b'D i).2, (b'D j).2]
    exact (qF_eq hM χ hm2 hst hS hF' (b'D i).1 (b'D j).1 (b's j i (Ne.symm hij)) (hq' i j hij)).symm
  refine ⟨fun i => by simp [Nxt.col], fun i j hij => ?_, flip_congr cD cD' (h5 C hF.clu b ⟨fun i => (bD i).1, enu⟩ k e hc.lst hc.zero q q' hq fun i j hij => ?_)⟩
  · rw [← cD' i j hij, ← cD' j i (Ne.symm hij)]
    have := (hS C' hF'.clu _ (b'D j).1 _ (b'D i).1 (b's j i (Ne.symm hij))).2 _ _ (hq' i j hij) (hq' j i (Ne.symm hij))
    omega
  · rw [← hC]; exact hq' i j hij

end Fan

end CONFN

end

section

namespace CONFN

open F1 F16 FUSSPL VIII11M FMSH FLATCHARTS COLFAN

open OBCOL (Col COEF SUMN TIMES)

open FIVEFLIPS (Rem)

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

theorem vs_im (A : B → Cl) : vs A = im A := by ext x; simp [vs, im]

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (hK : COEF χ st m) (hS : SUMN χ st m)

include hM hm2 hst hS hK in
theorem flipf (hT : TIMES χ st m) : FLIPF χ st m := fun C hC b hb k e he h0 q q' hq hq' =>
  (flip_fan hM χ hst hS hK hT hm2 hC hb (fun i j hij => ⟨_, rfl, hq i j hij⟩) k he h0 fun i j hij => ⟨_, rfl, hq' i j hij⟩).1

/-- the colour is the entry of the table -/
theorem clr_iff {A : B → Cl} (hA : LF (MP hM χ hm2 hst) A) {i j : B} (hij : i ≠ j) (q : ℕ) :
    Clr χ st m (vs A) (A i) (A j) q ↔ (q : ℤ) = (NM hM χ hm2 hst hK hS).col A i j := by
  obtain ⟨C, y, f, hF⟩ := fct_of hM χ (by omega) hst hA.2
  obtain ⟨a0, h0, e0⟩ := (hF.vec _).1 (Finset.mem_coe.2 (mem_im A i))
  obtain ⟨b, -, bD, bn⟩ := lifts hM χ hst hA.1 hF h0 e0
  obtain ⟨n, hn⟩ := col_ex χ hS hF.clu (bD j).1 (bD i).1 (bn j i (Ne.symm hij))
  have e1 : (NM hM χ hm2 hst hK hS).col A i j = n := by
    unfold Nxt.col
    rw [if_neg hij, (bD i).2, (bD j).2]
    exact qF_eq hM χ hm2 hst hS hF (bD i).1 (bD j).1 (bn j i (Ne.symm hij)) hn
  rw [e1, vs_im, Nat.cast_inj]
  constructor
  · intro h
    rw [(bD i).2, (bD j).2] at h
    exact isq_un hM χ hm2 hst hS hF (bD i).1 (bD j).1 (bn j i (Ne.symm hij)) hn h
  · rintro rfl
    exact ⟨C, y, f, b i, b j, hF, (bD i).1, (bD j).1, (bD i).2, (bD j).2, hn⟩

include hm2 in
theorem lf_iff (A : B → Cl) : LF (MP hM χ hm2 hst) A ↔ Function.Injective A ∧ (vs A : Set Cl) ∈ Fcs χ st m := by
  rw [vs_im]; exact and_congr_right fun _ => mem_Fs hM χ (by omega) hst

include hM hm2 hst in
/-- the next flip of the model is the next flip of the statement, and there is only one -/
theorem nxv (A : Finset Cl) (hA : A ∈ Fs χ st m) {a : Cl} (ha : a ∈ A) : NxV χ st m A a (nF χ st m A a) ∧ ∀ v, NxV χ st m A a v → v = nF χ st m A a := by
  have h1 : NxV χ st m A a (nF χ st m A a) := by
    obtain ⟨C, y, f, a0, e, K, hF, h1, e1, hc, e2⟩ := nF_is hM χ hm2 hst hA ha
    exact ⟨C, y, f, a0, e 1, 1, K 0, hF, h1, e1, isNext hM χ hm2 hst hF.clu h1 hc, e2⟩
  have key : ∀ v, NxV χ st m A a v → v ∉ A ∧ LK χ st m A (insert v (A.erase a)) ∧ ∀ A'', LK χ st m A A'' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert v (A.erase a) := by
    rintro v ⟨C, y, f, a0, b1, c, g, hF, ha0, rfl, hn, rfl⟩
    have hP := (MP hM χ hm2 hst).self hA
    obtain ⟨g1, g2, -, g4⟩ := flipB_ex hM χ hm2 hst hF ha0 true (q0 := b1) (c0 := c) (g := g) (by rw [if_pos rfl]; exact hn) A hP fun x hx => by
      have h := (MP hM χ hm2 hst).hs hA _ ha x hx
      change hV χ st m (A : Set Cl) _ x = _ at h
      rw [h]; simp only [bsg]; split_ifs <;> norm_num
    exact ⟨g1, g2, g4⟩
  refine ⟨h1, fun v hv => ?_⟩
  obtain ⟨a1, a2, a3⟩ := key v hv
  obtain ⟨b1, b2, -⟩ := key _ h1
  have h2 := a3 _ b2 (fun h => b1 ((Finset.ext_iff.1 h _).1 (Finset.mem_insert_self _ _))) (Finset.subset_insert _ _)
  have h3 : v ∈ insert (nF χ st m A a) (A.erase a) := (Finset.ext_iff.1 h2 v).2 (Finset.mem_insert_self _ _)
  exact (Finset.mem_insert.1 h3).resolve_right fun h => a1 (Finset.mem_erase.1 h).2

end Fan

end CONFN

namespace CONFN

open F1 F16 FUSSPL VIII11M FMSH FLATCHARTS COLFAN

open OBCOL (Col COEF SUMN TIMES)

section Start

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (hK : COEF χ st m) (hS : SUMN χ st m)

/-- the labelled facet over a labelled cluster -/
theorem lab_lf {C : Set (ℤ × B)} {a : B → ℤ × B} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set Cl} (hF : Fct χ st m C y f A) (ha : ∀ i, a i ∈ C) (hu : ∀ x ∈ C, ∃! i, SL χ st m (a i) x) (c : B → B → ℕ)
    (hc : ∀ i j, i ≠ j → Col χ st m C (a i) (a j) (c i j)) :
    LF (MP hM χ hm2 hst) (fun i => cl χ st m (a i) (y (a i))) ∧ ∀ i j, i ≠ j → (NM hM χ hm2 hst hK hS).col (fun i => cl χ st m (a i) (y (a i))) i j = c i j := by
  have bn : ∀ i j, i ≠ j → ¬ SL χ st m (a i) (a j) := fun i j hij h => hij ((hu _ (ha j)).unique h ⟨0, (sh_zero' χ _).symm⟩)
  have hinj : Function.Injective (fun i => cl χ st m (a i) (y (a i))) := fun i j h => by
    by_contra hij; exact bn i j hij (cl_sl hM χ hst h)
  have hv : (vs (fun i => cl χ st m (a i) (y (a i))) : Set Cl) = A := by
    ext v
    rw [vs_im, Finset.mem_coe, mem_im', hF.vec]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨a i, ha i, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, ⟨p, hp⟩, -⟩ := hu x hx
      exact ⟨i, by rw [hp, FIVEFLIPS.vtx_lift hM χ hst hF (ha i) p]⟩
  have hl : LF (MP hM χ hm2 hst) (fun i => cl χ st m (a i) (y (a i))) := (lf_iff hM χ hm2 hst _).2 ⟨hinj, by
    rw [hv, fct_fac hM χ (by omega) hst hF 0]; exact fac_mem hM χ (by omega) hst hF.clu _ _⟩
  refine ⟨hl, fun i j hij => ((clr_iff hM χ hm2 hst hK hS hl hij (c i j)).1 ⟨C, y, f, a i, a j, by rw [hv]; exact hF, ha i, ha j, rfl, rfl, hc i j hij⟩).symm⟩

end Start

open CategoryTheory SMCD DN HEARTN TOPN in
/-- the colours of the simple objects: 1 for an arrow `j → i`, `N - 1` for an arrow `i → j`, and 0 else -/
theorem colr_simple {N : ℤ} (hN : 4 ≤ N) {B : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] (hB : REDUC.DynR B) {S : B → DQN B N} (hS : HEARTN.Simples N B S) {i j : B} (hij : i ≠ j) :
    COLCAT.colr N S i j = Fintype.card (j ⟶ i) + (N - 1) * Fintype.card (i ⟶ j) := by
  obtain ⟨-, -, -, h, -⟩ := unitProof_HEARTN N (by omega) B
  have t := (h (REDUC.dyn_circ hB)).2.2.1.2.2 S hS i j
  obtain ⟨c1, c2, -⟩ := COLCAT.unitProof_COLCAT N (by omega) B hB S hS S (.base fun i => ⟨Iso.refl _⟩)
  have c1 := c1 i j hij
  have c2 := c2 i j hij
  have ha := (REDUC.dyn_arrows hB).2 i j
  have e : ∀ d : ℤ, d ≠ 0 → Module.finrank ℂ (S i ⟶ (S j)⟦d⟧) ≠ 0 → COLCAT.colr N S i j = d := fun d hd h0 => by
    rw [c1 d] at h0; by_contra h1; exact h0 (if_neg fun h => h1 h.2)
  rcases Nat.eq_zero_or_pos (Fintype.card (j ⟶ i)) with h1 | h1
  · rcases Nat.eq_zero_or_pos (Fintype.card (i ⟶ j)) with h2 | h2
    · rw [h1, h2]
      by_contra h3
      have h3 : COLCAT.colr N S i j ≠ 0 := by simpa using h3
      have h4 := t (COLCAT.colr N S i j)
      rw [c1, if_pos ⟨h3, rfl⟩, if_neg h3, h1, h2, if_neg (show COLCAT.colr N S i j ≠ N by omega)] at h4
      simp at h4
    · have h2 : Fintype.card (i ⟶ j) = 1 := by omega
      rw [h1, h2, e (N - 1) (by omega) (by rw [t, if_neg (by omega), if_neg (by omega), if_pos rfl, h2]; norm_num)]
      simp
  · have h1' : Fintype.card (j ⟶ i) = 1 := by omega
    have h2 : Fintype.card (i ⟶ j) = 0 := by omega
    rw [h1', h2, e 1 (by omega) (by rw [t, if_neg (by omega), if_pos rfl, h1']; norm_num)]
    simp

section Main

open CategoryTheory SMCD DN

variable {B W : Type} [Fintype B] [DecidableEq B] [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable (hK : COEF χ st m) (hS : SUMN χ st m) {N : ℤ}

theorem lfac_iff (Y : B → DQN B N) (A : B → Cl) : LFac χ st m Y A ↔ LF (MP hM χ hm2 hst) A ∧ (NM hM χ hm2 hst hK hS).col A = eY N Y := by
  have h0 := lf_iff hM χ hm2 hst A
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hl := h0.2 ⟨h1, h2⟩
    refine ⟨hl, funext fun i => funext fun j => ?_⟩
    by_cases hij : i = j
    · simp [Nxt.col, eY, hij]
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = (NM hM χ hm2 hst hK hS).col A i j := by
        obtain ⟨C, y, f, hF⟩ := fct_of hM χ (by omega) hst hl.2
        obtain ⟨a0, h0, e0⟩ := (hF.vec _).1 (Finset.mem_coe.2 (mem_im A i))
        obtain ⟨b, -, bD, bn⟩ := lifts hM χ hst hl.1 hF h0 e0
        obtain ⟨n, hn⟩ := col_ex χ hS hF.clu (bD j).1 (bD i).1 (bn j i (Ne.symm hij))
        exact ⟨n, (clr_iff hM χ hm2 hst hK hS hl hij n).1 ⟨C, y, f, b i, b j, by rw [vs_im]; exact hF, (bD i).1, (bD j).1, (bD i).2, (bD j).2, hn⟩⟩
      rw [← hq, (h3 i j hij q).1 ((clr_iff hM χ hm2 hst hK hS hl hij q).2 hq), eY, if_neg hij]
  · rintro ⟨hl, h⟩
    refine ⟨(h0.1 hl).1, (h0.1 hl).2, fun i j hij q => ?_⟩
    rw [clr_iff hM χ hm2 hst hK hS hl hij q, h, eY, if_neg hij]

variable {S : B → DQN B N} {As : B → Set ((ℤ × B) × (B →₀ ℝ))} {a : (B → DQN B N) → B → Set ((ℤ × B) × (B →₀ ℝ))}

theorem fam_iff : Family χ st m S a ∧ a S = As ↔ Fam (NM hM χ hm2 hst hK hS) S (eY N) As a := by
  constructor
  · rintro ⟨h, h0⟩
    have lf := fun Y hY => (lfac_iff hM χ hm2 hst hK hS Y (a Y)).1 (h.fac Y hY)
    refine ⟨h0, lf, fun Y Y' k hY hk => ?_, fun Y Y' σ hY hY' i => funext (h.names Y Y' σ hY hY' i), fun Y Z hY hZ i => ?_, fun Y Z Z' hY hZ hZ' i i' e => h.inj Y Z Z' hY hZ hZ' i i' (by rw [vs_im, vs_im]; exact e)⟩
    · obtain ⟨h1, h2⟩ := h.tilt Y Y' k hY hk
      rw [vs_im] at h1
      funext j
      by_cases hj : j = k
      · subst hj; rw [Nxt.fl, Function.update_self]; exact (nxv hM χ hm2 hst _ (lf Y hY).1.2 (mem_im _ j)).2 _ h1
      · rw [Nxt.fl, Function.update_of_ne hj]; exact h2 j hj
    · obtain ⟨h1, n, h2, h3⟩ := h.itv Y Z hY hZ i
      rw [vs_im, vs_im] at h1
      rw [vs_im] at h3
      exact ⟨h1, n, h2, h3⟩
  · intro h
    refine ⟨⟨fun Y hY => (lfac_iff hM χ hm2 hst hK hS Y (a Y)).2 (h.lf Y hY), fun Y Y' k hY hk => ?_, fun Y Y' σ hY hY' i j => congrFun (h.names Y Y' σ hY hY' i) j, fun Y Z hY hZ i => ?_,
      fun Y Z Z' hY hZ hZ' i i' e => h.inj Y Z Z' hY hZ hZ' i i' (by rw [vs_im, vs_im] at e; exact e)⟩, h.start⟩
    · rw [h.tilt Y Y' k hY hk]
      refine ⟨?_, fun j hj => by rw [Nxt.fl, Function.update_of_ne hj]⟩
      rw [Nxt.fl, Function.update_self, vs_im]; exact (nxv hM χ hm2 hst _ (h.lf Y hY).1.2 (mem_im _ k)).1
    · obtain ⟨h1, n, h2, h3⟩ := h.itv Y Z hY hZ i
      rw [vs_im, vs_im]
      exact ⟨h1, n, h2, h3⟩

end Main

section Final

attribute [local instance] clo

attribute [local instance high] cdec

open CategoryTheory SMCD DN in
theorem unitProof_CONFN : UNIT_CONFN := by
  intro m hm2 B W _ _ _ _ _ _ M cs hM hB hQ χ st hst S hS
  have hD : REDUC.DynR B := ⟨M, W, inferInstance, inferInstance, cs, hB, hQ⟩
  obtain ⟨hK, hSu, hT⟩ := OBCOL.unitProof_COLOUR cs hM hB χ m hm2 st hst
  have T := tiltsN (N := (m : ℤ) + 2) (by omega) hD hS
  have hR := rule_nm hM χ hm2 hst hK hSu (flipf hM χ hm2 hst hK hSu hT)
  refine ⟨?_, fun A hA => ?_, fun a a' h h' e => ?_, fun a h Y Z hY hZ i D hDi hl n n1 n2 => ?_⟩
  · obtain ⟨C, a, ⟨-, h1, h2, h3⟩, h4⟩ := (OBSTART.unitProof_COLSTART cs hM χ m hm2 st hst).2 hB |>.2 hQ
    obtain ⟨y, f, A, hF, -⟩ := h3 1
    obtain ⟨l1, l2⟩ := lab_lf hM χ hm2 hst hK hSu hF h1 h2 _ h4
    refine ⟨_, (lfac_iff hM χ hm2 hst hK hSu S _).2 ⟨l1, funext fun i => funext fun j => ?_⟩⟩
    by_cases hij : i = j
    · simp [Nxt.col, eY, hij]
    · rw [l2 i j hij, eY, if_neg hij, colr_simple (by omega) hD hS hij]; push_cast; ring
  · obtain ⟨h1, h2⟩ := (lfac_iff hM χ hm2 hst hK hSu S A).1 hA
    obtain ⟨a, ha⟩ := family T hR h1 h2
    exact ⟨a, (fam_iff hM χ hm2 hst hK hSu).2 ha⟩
  · exact fam_uniq T ((fam_iff hM χ hm2 hst hK hSu).1 ⟨h, e⟩) ((fam_iff hM χ hm2 hst hK hSu).1 ⟨h', rfl⟩)
  · have hf := (fam_iff hM χ hm2 hst hK hSu).1 ⟨h, rfl⟩
    obtain ⟨g1, n', g2, g3⟩ := hf.itv Y Z hY hZ i
    rw [vs_im, vs_im] at hl
    rw [vs_im] at n2
    refine lab_uniq (P := MP hM χ hm2 hst) (hf.lf Y hY).1 hDi (hf.lf Z hZ).1.1 hl g1 fun b c => ?_
    rw [← g3 b c, ← vec_uniq T hY ((n1 b).symm.trans (g2 b))]
    exact (n2 b c).symm

end Final

end CONFN

end
