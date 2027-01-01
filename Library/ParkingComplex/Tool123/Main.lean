/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step48.EdgeAux
public import Library.ParkingComplex.Step49.Main
public import Library.ParkingComplex.Step72.Rot
public import Library.ParkingComplex.Step44.Main

@[expose] public section

/-!
# The roots left out by a reduced word of the longest element are pairwise compatible

HAND PROOF. `facetCompat`: let `D` be a set of almost positive roots such that the kept word of `D` (the letters of the levels `0, …, h + 1` whose
root is not in `D`) is a reduced word of `w₀`. Then the roots of `D` are pairwise compatible.
(1) The form `(ω_p, y ω_q)` is constant for `y` in a double coset of the stabilizers of the fundamental weights `ω_p` and `ω_q` (`dcoset_form`). (2)
Let the roots at `(j, p)` and `(k, q)` be in `D`, with `j + 2 ≤ k ≤ j + h` (`window_form_zero`). Let `R = ρ_j ⋯ ρ_(k-1)`, `L = ρ_(j+2) ⋯ ρ_(k-1)`, and
let `u` be the product of the kept letters of the levels `j, …, k - 1`. Then `L ≤ u ≤ s_p R` and `L s_q ≤ u ≤ R` in the Bruhat order. The ends of the
first chain are in the double coset of `L`, the ends of the second one are in the double coset of `R`. Double cosets are convex in the Bruhat order,
so `u` is in both, and `(ω_p, L ω_q) = (ω_p, R ω_q)`. The endpoint identity `(ω_p, R ω_q) = (ω_p, L ω_q) + 2 (α_p, R ω_q)` gives `(α_p, R ω_q) = 0`.
(3) For two roots of `D` with levels at most `h` apart, compatibility is the vanishing of a form that the hypothesis `TypeEuler` writes as `(α_p, R
ω_q)/2`. It is zero by (2), or, for equal and for adjacent levels, because `ω_q` is fixed by the block and is dual to the simple roots. (4) The only
other pair of levels is `0` and `h + 1`: both roots are negative simple roots, and these are compatible.

FIDELITY. This is a support file. It states no printed result of the paper. The facts on the Bruhat order, on the stabilizers of the weights, on the
levels, the endpoint identity and the inequalities of (2) are explicit hypotheses; other files of the library prove them. The group is finite and
irreducible.
-/

namespace HXT123

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Pos

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- (`colour(k)`, the letters of the block `ρ_k`).  The indices of colour
`decide (k % 2 = 1)`: white (`I+`) for even `k`, black (`I-`) for odd `k`, in a fixed order (`Finset.toList`). -/
noncomputable def blockLetters [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (k : ℕ) : List B :=
  (Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))).toList

/-- (`g_k`): `g_0 = t+ = c_w = χ.prod false` and `g_(k+1) = g_k ρ_k`, where `ρ_k = χ.prod (decide (k % 2 = 1))`
(`t+ = c_w` for even `k`, `t- = c_b` for odd `k`; `c = c_b c_w = t- t+`, `t+` acting first). -/
noncomputable def gLev [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : ℕ → W
  | 0 => χ.prod false
  | k + 1 => gLev χ k * χ.prod (decide (k % 2 = 1))

/-- (`β(k, t) = g_k α_t`): the root at the position `(k, t)` of the word `Q = ρ_0 ρ_1 ⋯ ρ_(h+1)`. -/
noncomputable def posRoot [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (gLev χ k) (simpleRoot t)

open Classical in
/-- (the KEPT letters of `ρ_k` for a set of roots `C`): the `t` of `blockLetters χ k` with
`posRoot cs χ k t ∉ C` (the positions of `Q` at level `k` that are not in `C`). -/
noncomputable def keptLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (k : ℕ) : List B :=
  (blockLetters χ k).filter (fun t => decide (posRoot cs χ k t ∉ C))

/-- the kept letters of the levels `i, i + 1, …, j - 1`, level by level (`j - i` is natural
subtraction: the empty word when `j ≤ i`). -/
noncomputable def keptWord [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : List B :=
  ((List.range' i (j - i)).map (keptLetters cs χ C)).flatten

/-- (`τ_i ⋯ τ_(j-1)`; `u_D` for the window `[i, j)`). -/
noncomputable def keptProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (i j : ℕ) : W :=
  cs.wordProd (keptWord cs χ C i j)

/-- the letters of the `m` consecutive blocks `ρ_i ρ_(i+1) ⋯ ρ_(i+m-1)`. -/
noncomputable def blockWord [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (i m : ℕ) : List B :=
  ((List.range' i m).map (blockLetters χ)).flatten

/-- (`M = ρ_i ⋯ ρ_(j-1)`; natural subtraction as in `keptWord`). -/
noncomputable def rhoProd [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) : W :=
  cs.wordProd (blockWord χ i (j - i))

end Pos

section Bruhat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def bruhatLE (cs : CoxeterSystem M W) (x y : W) : Prop :=
  ∃ ws ws' : List B, cs.IsReduced ws ∧ cs.wordProd ws = y ∧ ws'.Sublist ws ∧ cs.wordProd ws' = x

/-- (`W^J`): `z` has no right descent in `J`. -/
def NoRightDescent (cs : CoxeterSystem M W) (J : Set B) (z : W) : Prop :=
  ∀ s ∈ J, cs.length z < cs.length (z * cs.simple s)

/-- (`^I W`): `z` has no left descent in `I`. -/
def NoLeftDescent (cs : CoxeterSystem M W) (I : Set B) (z : W) : Prop :=
  ∀ s ∈ I, cs.length z < cs.length (cs.simple s * z)

/-- (`x^J`, the least element of `x W_J`): an element of `x W_J` with no right descent in `J`, chosen by
`Classical.epsilon` (one exists: strip right descents in `J`; it is unique, Bjorner-Brenti Prop 2.4.4). -/
noncomputable def projR (cs : CoxeterSystem M W) (J : Set B) (x : W) : W :=
  Classical.epsilon (fun z : W => (∃ v ∈ parabolic cs J, x = z * v) ∧ NoRightDescent cs J z)

/-- `y` lies in the parabolic double coset `W_I x W_J`. -/
def InDCoset (cs : CoxeterSystem M W) (I J : Set B) (x y : W) : Prop :=
  ∃ u ∈ parabolic cs I, ∃ v ∈ parabolic cs J, y = u * x * v

end Bruhat

section NamedInputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def BruhatInv (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y → bruhatLE cs x⁻¹ y⁻¹

def BruhatW0 [Finite W] (cs : CoxeterSystem M W) : Prop :=
  ∀ x y : W, bruhatLE cs x y ↔ bruhatLE cs (F16.longest cs Set.univ * y) (F16.longest cs Set.univ * x)

def ProjMono (cs : CoxeterSystem M W) : Prop :=
  ∀ (J : Set B) (x y : W), bruhatLE cs x y → bruhatLE cs (projR cs J x) (projR cs J y)

def DCosetMinUnique (cs : CoxeterSystem M W) : Prop :=
  ∀ (I J : Set B) (z z' : W), NoLeftDescent cs I z → NoRightDescent cs J z → NoLeftDescent cs I z' →
    NoRightDescent cs J z' → InDCoset cs I J z z' → z = z'

def SteinbergWord [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ i : ℕ, cs.IsReduced (blockWord χ i χ.order) ∧ cs.wordProd (blockWord χ i χ.order) = F16.longest cs Set.univ

def StabOmega (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) : Prop :=
  ∀ (t : B) (w : W), CoxeterSystem.geometricRepresentation cs w (ω t) = ω t ↔ w ∈ parabolic cs {t}ᶜ

end NamedInputs

section TaskProps

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def TypeLev [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  IsIrreducible M → ∀ p : ℕ, p ≤ χ.order + 1 → ∀ b : B →₀ ℝ,
    (b ∈ lev χ p ↔ ∃ t, χ.colour t = decide (p % 2 = 1) ∧ b = posRoot cs χ p t)

def TypeEuler [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ p q : ℕ, q ≤ p → ∀ te tf : B, χ.colour te = decide (p % 2 = 1) →
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
      (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

def IntervalUpper [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ), k ≤ j + χ.order →
    bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k)

def DCosetConvex (cs : CoxeterSystem M W) : Prop :=
  BruhatInv cs → ProjMono cs → DCosetMinUnique cs → ∀ (I J : Set B) (x a b y : W), InDCoset cs I J x a →
    InDCoset cs I J x b → bruhatLE cs a y → bruhatLE cs y b → InDCoset cs I J x y

end TaskProps

section N1Props

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def DeltaFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (D : Finset (B →₀ ℝ)) :
    Prop :=
  cs.IsReduced (keptWord cs χ D 0 (χ.order + 2)) ∧
    cs.wordProd (keptWord cs χ D 0 (χ.order + 2)) = F16.longest cs Set.univ

def KeptLeTpRho [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ) (tp : B), j < k → k ≤ j + χ.order →
    χ.colour tp = decide (j % 2 = 1) → posRoot cs χ j tp ∈ C →
      bruhatLE cs (keptProd cs χ C j k) (cs.simple tp * rhoProd cs χ j k)

def RhoLeKeptFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ j k : ℕ, j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 2 →
      bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ D j k)

def RhoTqLeKept [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ D : Finset (B →₀ ℝ), DeltaFacet cs χ D →
    ∀ (j k : ℕ) (tq : B), j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 1 → χ.colour tq = decide (k % 2 = 1) →
      posRoot cs χ k tq ∈ D → bruhatLE cs (rhoProd cs χ (j + 2) k * cs.simple tq) (keptProd cs χ D j k)

def EndpointIdentity [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ j k : ℕ, j + 2 ≤ k → ∀ tp : B, χ.colour tp = decide (j % 2 = 1) → ∀ tq : B,
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (j + 2) k) (ω tq)) +
        2 * CoxeterMatrix.geometricForm M (simpleRoot tp)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq))

def FacetCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ D : Finset (B →₀ ℝ), D ⊆ aPos cs → DeltaFacet cs χ D → D ∈ gammaC χ

end N1Props

section Compat

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma colour_succ (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
  simp only [he, decide_not]

lemma colour_two (k : ℕ) : decide ((k + 2) % 2 = 1) = decide (k % 2 = 1) := by
  rw [show (k + 2) % 2 = k % 2 by omega]

lemma mem_blockLetters [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) (t : B) :
    t ∈ blockLetters χ k ↔ χ.colour t = decide (k % 2 = 1) := by
  simp [blockLetters]

lemma block_comm [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    ∀ a ∈ blockLetters χ k, ∀ b ∈ blockLetters χ k, Commute (cs.simple a) (cs.simple b) := by
  intro a ha b hb
  exact χ.comm a b (((mem_blockLetters cs χ k a).mp ha).trans ((mem_blockLetters cs χ k b).mp hb).symm)

lemma word_block [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (k : ℕ) :
    cs.wordProd (blockLetters χ k) = χ.prod (decide (k % 2 = 1)) := by
  classical
  let S : Finset B := Finset.univ.filter (fun i => χ.colour i = decide (k % 2 = 1))
  have hc : (S.toList.toFinset : Set B).Pairwise (Function.onFun Commute cs.simple) := by
    intro a ha b hb _
    have ha' : χ.colour a = decide (k % 2 = 1) := by simpa [S] using ha
    have hb' : χ.colour b = decide (k % 2 = 1) := by simpa [S] using hb
    exact χ.comm a b (ha'.trans hb'.symm)
  have he := Finset.noncommProd_toFinset S.toList cs.simple hc S.nodup_toList
  simpa only [S, Finset.toList_toFinset, blockLetters, CoxeterSystem.wordProd, Bicolouring.prod] using he.symm

lemma words_succ (cs : CoxeterSystem M W) (f : ℕ → List B) (i n : ℕ) :
    cs.wordProd (((List.range' i (n + 1)).map f).flatten) =
      cs.wordProd (((List.range' i n).map f).flatten) * cs.wordProd (f (i + n)) := by
  rw [← List.range'_append (s := i) (m := n) (n := 1)]
  simp [List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]

lemma words_split (cs : CoxeterSystem M W) (f : ℕ → List B) (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    cs.wordProd (((List.range' i (k - i)).map f).flatten) =
      cs.wordProd (((List.range' i (j - i)).map f).flatten) *
        cs.wordProd (((List.range' j (k - j)).map f).flatten) := by
  rw [show k - i = (j - i) + (k - j) by omega, ← List.range'_append]
  simp only [Nat.one_mul, show i + (j - i) = j by omega,
    List.map_append, List.flatten_append, CoxeterSystem.wordProd_append]

lemma rhoProd_empty [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : ℕ) (hji : j ≤ i) : rhoProd cs χ i j = 1 := by
  simp [rhoProd, blockWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]

lemma rhoProd_succ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : ℕ) (hij : i ≤ j) :
    rhoProd cs χ i (j + 1) = rhoProd cs χ i j * χ.prod (decide (j % 2 = 1)) := by
  unfold rhoProd blockWord
  rw [show j + 1 - i = (j - i) + 1 by omega, words_succ,
    show i + (j - i) = j by omega, word_block]

lemma rhoProd_single [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ) :
    rhoProd cs χ i (i + 1) = χ.prod (decide (i % 2 = 1)) := by
  rw [rhoProd_succ cs χ i i le_rfl, rhoProd_empty cs χ i i le_rfl, one_mul]

lemma blockLetters_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i : ℕ) :
    blockLetters χ (i + 2) = blockLetters χ i := by
  simp only [blockLetters, colour_two]

lemma blockWord_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i n : ℕ) :
    blockWord χ (i + 2) n = blockWord χ i n := by
  unfold blockWord
  simp only [List.range'_eq_map_range, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [show i + 2 + k = (i + k) + 2 by omega, blockLetters_two]

lemma rhoProd_two [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (i j : ℕ) :
    rhoProd cs χ (i + 2) (j + 2) = rhoProd cs χ i j := by
  simp only [rhoProd, show j + 2 - (i + 2) = j - i by omega, blockWord_two]

lemma dcoset_form (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ)
    (hN4 : StabOmega cs ω) (tp tq : B) (x y : W)
    (hy : InDCoset cs {tp}ᶜ {tq}ᶜ x y) :
    CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs y (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp) (CoxeterSystem.geometricRepresentation cs x (ω tq)) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hy
  have hfa := (hN4 tp a).mpr ha
  have hfb := (hN4 tq b).mpr hb
  rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply, hfb]
  calc
    _ = CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs a (ω tp))
        (CoxeterSystem.geometricRepresentation cs a (CoxeterSystem.geometricRepresentation cs x (ω tq))) := by rw [hfa]
    _ = _ := Glue.geometricForm_geometricRepresentation cs a _ _

lemma colour_ne_succ (k : ℕ) :
    decide (k % 2 = 1) ≠ decide ((k + 1) % 2 = 1) := by
  rw [colour_succ]
  cases decide (k % 2 = 1) <;> decide

lemma word_erase [DecidableEq B] (cs : CoxeterSystem M W) (t : B) :
    ∀ l : List B, t ∈ l → (∀ a ∈ l, Commute (cs.simple t) (cs.simple a)) →
      cs.simple t * cs.wordProd l = cs.wordProd (l.erase t) := by
  intro l
  induction l with
  | nil => intro ht; simp at ht
  | cons a l ih =>
    intro ht hc
    obtain rfl | ⟨hne, ht⟩ := List.eq_or_ne_mem_of_mem ht
    · simp only [List.erase_cons_head, CoxeterSystem.wordProd_cons,
        cs.simple_mul_simple_cancel_left]
    rw [List.erase, beq_false_of_ne hne.symm, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_cons, ← mul_assoc, (hc a List.mem_cons_self).eq, mul_assoc,
      ih ht (fun b hb => hc b (List.mem_cons_of_mem a hb))]

lemma word_avoids (cs : CoxeterSystem M W) (t : B) (l : List B)
    (ht : ∀ a ∈ l, a ≠ t) : cs.wordProd l ∈ parabolic cs {t}ᶜ := by
  apply (Glue.mem_parabolic_iff_exists_wordProd_eq cs).2
  refine ⟨l, ?_, rfl⟩
  simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht

lemma block_avoids [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (k : ℕ) (t : B) (ht : χ.colour t ≠ decide (k % 2 = 1)) :
    χ.prod (decide (k % 2 = 1)) ∈ parabolic cs {t}ᶜ := by
  rw [← word_block cs χ k]
  apply word_avoids cs t
  intro a ha h
  subst a
  exact ht ((mem_blockLetters cs χ k t).1 ha)

lemma simple_block_mem [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (k : ℕ) (t : B) (ht : χ.colour t = decide (k % 2 = 1)) :
    cs.simple t * χ.prod (decide (k % 2 = 1)) ∈ parabolic cs {t}ᶜ := by
  have hm : t ∈ blockLetters χ k := (mem_blockLetters cs χ k t).2 ht
  rw [← word_block cs χ k, word_erase cs t _ hm (block_comm cs χ k t hm)]
  apply word_avoids cs t
  have hn : (blockLetters χ k).Nodup :=
    (Finset.univ.filter (fun i : B => χ.colour i = decide (k % 2 = 1))).nodup_toList
  intro a ha
  exact (hn.mem_erase_iff.mp ha).1

lemma simple_pair_mem [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (k : ℕ) (t : B) (ht : χ.colour t = decide (k % 2 = 1)) :
    cs.simple t * χ.prod (decide (k % 2 = 1)) * χ.prod (decide ((k + 1) % 2 = 1)) ∈
      parabolic cs {t}ᶜ := by
  apply (parabolic cs {t}ᶜ).mul_mem (simple_block_mem cs χ k t ht)
  apply block_avoids cs χ (k + 1) t
  simpa only [ht] using colour_ne_succ k

lemma rhoProd_split [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
    rhoProd cs χ i k = rhoProd cs χ i j * rhoProd cs χ j k :=
  words_split cs (blockLetters χ) i j k hij hjk

lemma rhoProd_prefix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (j k : ℕ) (h2 : j + 2 ≤ k) :
    rhoProd cs χ j k = χ.prod (decide (j % 2 = 1)) * χ.prod (decide ((j + 1) % 2 = 1)) *
      rhoProd cs χ (j + 2) k := by
  rw [rhoProd_split cs χ j (j + 2) k (by omega) h2,
    rhoProd_succ cs χ j (j + 1) (by omega), rhoProd_single]

lemma rhoProd_suffix [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (j k : ℕ) (h2 : j + 2 ≤ k) :
    rhoProd cs χ j k = rhoProd cs χ (j + 2) k * χ.prod (decide (k % 2 = 1)) *
      χ.prod (decide ((k + 1) % 2 = 1)) := by
  calc
    _ = rhoProd cs χ (j + 2) (k + 2) := (rhoProd_two cs χ j k).symm
    _ = _ := by rw [rhoProd_succ cs χ (j + 2) (k + 1) (by omega),
      rhoProd_succ cs χ (j + 2) k h2]

theorem window_form_zero [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (hN3 : SteinbergWord cs χ) (hInv : BruhatInv cs)
    (hW0 : BruhatW0 cs) (hMono : ProjMono cs) (hUniq : DCosetMinUnique cs) (hN4 : StabOmega cs ω)
    (hEI : EndpointIdentity cs χ ω) (hUp : IntervalUpper cs χ) (hCv : DCosetConvex cs) (hB1 : KeptLeTpRho cs χ)
    (hB4 : RhoLeKeptFacet cs χ) (hB2 : RhoTqLeKept cs χ) {D : Finset (B →₀ ℝ)} (hD : DeltaFacet cs χ D)
    {j k : ℕ} (h2 : j + 2 ≤ k) (hk : k ≤ j + χ.order) (htop : k ≤ χ.order + 1) {tp tq : B}
    (htp : χ.colour tp = decide (j % 2 = 1)) (htq : χ.colour tq = decide (k % 2 = 1))
    (hpD : posRoot cs χ j tp ∈ D) (hqD : posRoot cs χ k tq ∈ D) :
    CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0 := by
  classical
  have hleft : InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k)
      (cs.simple tp * rhoProd cs χ j k) := by
    refine ⟨cs.simple tp * χ.prod (decide (j % 2 = 1)) *
      χ.prod (decide ((j + 1) % 2 = 1)), simple_pair_mem cs χ j tp htp,
      1, (parabolic cs {tq}ᶜ).one_mem, ?_⟩
    rw [rhoProd_prefix cs χ j k h2]
    simp only [mul_one, mul_assoc]
  have hright : InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k * cs.simple tq)
      (rhoProd cs χ j k) := by
    refine ⟨1, (parabolic cs {tp}ᶜ).one_mem,
      cs.simple tq * χ.prod (decide (k % 2 = 1)) * χ.prod (decide ((k + 1) % 2 = 1)),
      simple_pair_mem cs χ k tq htq, ?_⟩
    rw [rhoProd_suffix cs χ j k h2]
    simp only [one_mul, mul_assoc, cs.simple_mul_simple_cancel_left]
  have hself (x : W) : InDCoset cs {tp}ᶜ {tq}ᶜ x x :=
    ⟨1, (parabolic cs {tp}ᶜ).one_mem, 1, (parabolic cs {tq}ᶜ).one_mem, by simp⟩
  have hleft_u := hCv hInv hMono hUniq {tp}ᶜ {tq}ᶜ _ _ _ _ (hself _) hleft
    (hB4 hN3 hInv hW0 D hD j k h2 hk (by omega))
    (hB1 hN3 D j k tp (by omega) hk htp hpD)
  have hright_u := hCv hInv hMono hUniq {tp}ᶜ {tq}ᶜ _ _ _ _ (hself _) hright
    (hB2 hN3 hInv hW0 D hD j k tq h2 hk htop htq hqD) (hUp hN3 D j k hk)
  have hfL := dcoset_form cs ω hN4 tp tq _ _ hleft_u
  have hfR := dcoset_form cs ω hN4 tp tq _ _ hright_u
  have hfM := dcoset_form cs ω hN4 tp tq _ _ hright
  have he := hEI hω j k h2 tp htp tq
  linarith

theorem facetCompat [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (hN3 : SteinbergWord cs χ)
    (hInv : BruhatInv cs) (hW0 : BruhatW0 cs) (hMono : ProjMono cs) (hUniq : DCosetMinUnique cs)
    (hN4 : StabOmega cs ω) (hLev : TypeLev cs χ) (hEu : TypeEuler cs χ ω) (hEI : EndpointIdentity cs χ ω)
    (hUp : IntervalUpper cs χ) (hCv : DCosetConvex cs) (hB1 : KeptLeTpRho cs χ) (hB4 : RhoLeKeptFacet cs χ)
    (hB2 : RhoTqLeKept cs χ) : FacetCompat cs χ := by
  classical
  intro D hDA hD
  have hL := F72.Rot.levelsL1_of cs hM χ
  have hC1 := F49.compat_c1 cs χ
  have hordered : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ∀ p q : ℕ, p ≤ q → q ≤ χ.order + 1 →
      a ∈ lev χ p → b ∈ lev χ q → Compat χ a b := by
    intro a ha b hb hab p q hpq hq hap hbq
    by_cases hgap : q ≤ p + χ.order
    · obtain ⟨ta, hta, rfl⟩ := (hLev hM p (by omega) a).1 hap
      obtain ⟨tb, htb, rfl⟩ := (hLev hM q hq b).1 hbq
      apply (F48.EdgeAux.compat_iff_form cs χ hL hC1 hpq hq hap hbq).2
      rw [hEu hω q p hpq tb ta htb]
      suffices CoxeterMatrix.geometricForm M (simpleRoot ta)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ p q) (ω tb)) = 0 by
        rw [this, mul_zero]
      by_cases heq : p = q
      · subst q
        have hne : ta ≠ tb := by rintro rfl; exact hab rfl
        rw [rhoProd_empty cs χ p p le_rfl, Glue.geometricRepresentation_one_apply, hω tb ta]
        simp [hne]
      by_cases hnext : q = p + 1
      · subst q
        have hne : ta ≠ tb := by
          intro he
          exact colour_ne_succ p (hta.symm.trans ((congrArg χ.colour he).trans htb))
        have hfix : CoxeterSystem.geometricRepresentation cs (χ.prod (decide (p % 2 = 1)))
            (ω tb) = ω tb := by
          apply (hN4 tb _).2
          apply block_avoids cs χ p tb
          intro hc
          exact colour_ne_succ p (hc.symm.trans htb)
        rw [rhoProd_single, hfix, hω tb ta]
        simp [hne]
      exact window_form_zero cs χ ω hω hN3 hInv hW0 hMono hUniq hN4 hEI hUp hCv
        hB1 hB4 hB2 hD (by omega) hgap hq hta htb ha hb
    · have hp0 : p = 0 := by omega
      have hqtop : q = χ.order + 1 := by omega
      subst p
      rw [hqtop, (F44.top_levels cs χ hL).2] at hbq
      obtain ⟨i, hi, rfl⟩ := (F48.Levels.mem_lev_zero_iff χ a).1 hap
      obtain ⟨j, hj, rfl⟩ := hbq
      have hne : i ≠ j := by intro he; simp [he, hj] at hi
      apply (F72.Rot.compat_neg_simpleRoot cs χ i (hDA hb)).2
      simp [simpleRoot, hne.symm]
  apply (F16.CpfApi.mem_gammaC_iff χ D).2
  refine ⟨hDA, ?_⟩
  intro a ha b hb hab
  obtain ⟨p, ⟨hp, hap⟩, _⟩ := hL.2.1 a (hDA ha)
  obtain ⟨q, ⟨hq, hbq⟩, _⟩ := hL.2.1 b (hDA hb)
  rcases le_total p q with hpq | hqp
  · exact hordered a ha b hb hab p q hpq hq hap hbq
  · apply (hC1.1 a (hDA ha) b (hDA hb)).2
    exact hordered b hb a ha hab.symm q p hqp hp hbq hap

end Compat

end HXT123
