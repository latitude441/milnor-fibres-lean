/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step48.Basic
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step48.RootApi
public import Library.ParkingComplex.Step48.Main
public import Library.ParkingComplex.Step72.Main
public import Library.ParkingComplex.Step72.Lev
public import Library.ParkingComplex.Step49.Main

@[expose] public section

/-!
# The Gram identity of the labels for roots of distant levels

HAND PROOF. Notation: `R(j, k)` is the product of the full blocks of the levels `j, …, k - 1`, `K(j,
k)` the product of the letters that stay when the positions of the cluster `C` are omitted, `x_a`
the vector of the root `a` and `y(C, a)` its label. The results of the other files on words, on the
Bruhat order, on double cosets and on the Gram values in the form of words are named hypotheses.

(1) `window_euler`: let `j + 2 ≤ k ≤ j + h`, `k ≤ h + 2`, let `t` have the colour of the block `j`,
and let `Q(α_t, R(j, k) ω_s) = 0`. Then `Q(ω_t, K(j, k) ω_s) = Q(ω_t, R(j, k) ω_s)`. We have `R(j +
2, k) ≤ K(j, k) ≤ R(j, k)`, and the two ends are in one double coset of the parabolic subgroups that
fix `ω_t` and `ω_s`. Double cosets are convex, so `K(j, k)` is in it too. The number `Q(ω_t, w ω_s)`
is constant on such a double coset (`dcoset_form`).

(2) `window_action`: the blocks depend only on the parity of the level, so `R(q + 2, p + 2) = R(q,
p)`; for `p = h + 1` the block that is cut off fixes `ω_t`.

(3) `form_pair_of_long_window`, `g2Middle_of_window`: let `e`, `f` be compatible roots of the levels
`p`, `q` with `q + 5 ≤ p` and `p + 3 ≤ q + h`. Compatibility gives `Q(x_e, f) = 0`, which is `½
Q(α_t, R(q, p) ω_s) = 0` for the types `s` of `e` and `t` of `f`. By (2) this is the hypothesis of
(1) for the window from `q + 2` to `min(p + 2, h + 2)`. So `Q(y(C, e), y(C, f)) = ¼ Q(ω_t, K ω_s) =
¼ Q(ω_t, R(q, p) ω_s) = Q(x_e, x_f)`.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT88

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

end Xi

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Chain

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def chainU [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  ((((List.range (χ.order + 2)).reverse).filter (fun i => decide (i ≤ θ))).map (F48.levProd χ C)).prod

noncomputable def chainV [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ))
    (θ : ℕ) : W :=
  (chainU χ C θ)⁻¹ * (χ.prod true * χ.prod false)

noncomputable def labelY [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) (p : ℕ)
    (b : B →₀ ℝ) : B →₀ ℝ :=
  CoxeterSystem.geometricRepresentation cs (chainV χ C (p + 1)) (xv χ b)

end Chain

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def FormXvCompat [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ e f : B →₀ ℝ, e ∈ aPos cs → f ∈ aPos cs → Compat χ e f → ∀ p q : ℕ, p ≤ χ.order + 1 → q ≤ p →
    e ∈ lev χ p → f ∈ lev χ q → CoxeterMatrix.geometricForm M (xv χ e) f = 0

def G2Middle [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ e ∈ aPos cs, ∀ f ∈ aPos cs, Compat χ e f →
    ∀ p q : ℕ, p ≤ χ.order + 1 → q + 5 ≤ p → p + 3 ≤ q + χ.order → e ∈ lev χ p → f ∈ lev χ q →
      CoxeterMatrix.geometricForm M (labelY cs χ C p e) (labelY cs χ C q f) =
        CoxeterMatrix.geometricForm M (xv χ e) (xv χ f)

end Inputs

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

def ClusterIsFacet [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    cs.IsReduced (keptWord cs χ C 0 (χ.order + 2)) ∧
      cs.wordProd (keptWord cs χ C 0 (χ.order + 2)) = F16.longest cs Set.univ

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

def TypeLabelForm [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsIrreducible M → IsFundamentalWeights M ω → ∀ (C : Finset (B →₀ ℝ)) (p q : ℕ), q ≤ p → p ≤ χ.order + 1 →
    ∀ te tf : B, χ.colour te = decide (p % 2 = 1) → χ.colour tf = decide (q % 2 = 1) →
      CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C (q + 2) (min (p + 2) (χ.order + 2))) (ω te))

def TypeXForm [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ p q : ℕ, q ≤ p → ∀ te tf : B, χ.colour te = decide (p % 2 = 1) →
    χ.colour tf = decide (q % 2 = 1) →
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) =
        (1 / 4 : ℝ) * CoxeterMatrix.geometricForm M (ω tf)
          (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

def TypeEuler [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) : Prop :=
  IsFundamentalWeights M ω → ∀ p q : ℕ, q ≤ p → ∀ te tf : B, χ.colour te = decide (p % 2 = 1) →
    CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (posRoot cs χ q tf) =
      (1 / 2 : ℝ) * CoxeterMatrix.geometricForm M (simpleRoot tf)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω te))

def IntervalUpper [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  SteinbergWord cs χ → ∀ (C : Finset (B →₀ ℝ)) (j k : ℕ), k ≤ j + χ.order →
    bruhatLE cs (keptProd cs χ C j k) (rhoProd cs χ j k)

def IntervalLower [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Prop :=
  ClusterIsFacet cs χ → SteinbergWord cs χ → BruhatInv cs → BruhatW0 cs → ∀ C : Finset (B →₀ ℝ), IsCluster χ C →
    ∀ j k : ℕ, j + 2 ≤ k → k ≤ j + χ.order → k ≤ χ.order + 2 →
      bruhatLE cs (rhoProd cs χ (j + 2) k) (keptProd cs χ C j k)

def DCosetConvex (cs : CoxeterSystem M W) : Prop :=
  BruhatInv cs → ProjMono cs → DCosetMinUnique cs → ∀ (I J : Set B) (x a b y : W), InDCoset cs I J x a →
    InDCoset cs I J x b → bruhatLE cs a y → bruhatLE cs y b → InDCoset cs I J x y

def EndpointsDCoset [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  StabOmega cs ω → ∀ j k : ℕ, j + 2 ≤ k → ∀ tp : B, χ.colour tp = decide (j % 2 = 1) →
    ∀ tq : B, CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0 →
      InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ j k)

def WindowEuler [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → ∀ (j k : ℕ) (tp tq : B), j + 2 ≤ k → k ≤ j + χ.order →
    k ≤ χ.order + 2 → χ.colour tp = decide (j % 2 = 1) →
    CoxeterMatrix.geometricForm M (simpleRoot tp)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq)) = 0 →
    CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (keptProd cs χ C j k) (ω tq)) =
      CoxeterMatrix.geometricForm M (ω tp)
        (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ j k) (ω tq))

end TaskProps

section Theorem

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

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

theorem window_euler [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hN1 : ClusterIsFacet cs χ) (hInv : BruhatInv cs)
    (hW0 : BruhatW0 cs) (hMono : ProjMono cs) (hUniq : DCosetMinUnique cs) (hN3 : SteinbergWord cs χ)
    (hN4 : StabOmega cs ω) (hUp : IntervalUpper cs χ) (hLo : IntervalLower cs χ) (hCv : DCosetConvex cs)
    (hEnd : EndpointsDCoset cs χ ω) :
    WindowEuler cs χ ω := by
  intro C hC j k tp tq hjk hkh hk htp hE
  have hM := hEnd hN4 j k hjk tp htp tq hE
  have hL : InDCoset cs {tp}ᶜ {tq}ᶜ (rhoProd cs χ (j + 2) k) (rhoProd cs χ (j + 2) k) := by
    exact ⟨1, (parabolic cs {tp}ᶜ).one_mem, 1, (parabolic cs {tq}ᶜ).one_mem, by simp⟩
  have hu := hCv hInv hMono hUniq {tp}ᶜ {tq}ᶜ _ _ _ _ hL hM
    (hLo hN1 hN3 hInv hW0 C hC j k hjk hkh hk) (hUp hN3 C j k hkh)
  exact (dcoset_form cs ω hN4 tp tq _ _ hu).trans (dcoset_form cs ω hN4 tp tq _ _ hM).symm

lemma colour_succ (k : ℕ) : decide ((k + 1) % 2 = 1) = !decide (k % 2 = 1) := by
  have he : (k + 1) % 2 = 1 ↔ ¬k % 2 = 1 := by omega
  simp only [he, decide_not]

lemma colour_two (k : ℕ) : decide ((k + 2) % 2 = 1) = decide (k % 2 = 1) := by
  rw [show (k + 2) % 2 = k % 2 by omega]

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

lemma rhoProd_empty [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : ℕ) (hji : j ≤ i) : rhoProd cs χ i j = 1 := by
  simp [rhoProd, blockWord, Nat.sub_eq_zero_of_le hji, CoxeterSystem.wordProd]

lemma rhoProd_succ [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (i j : ℕ) (hij : i ≤ j) :
    rhoProd cs χ i (j + 1) = rhoProd cs χ i j * χ.prod (decide (j % 2 = 1)) := by
  unfold rhoProd blockWord
  rw [show j + 1 - i = (j - i) + 1 by omega, words_succ,
    show i + (j - i) = j by omega, word_block]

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

lemma window_action [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (p q : ℕ)
    (hqp : q ≤ p) (hp : p ≤ χ.order + 1) (t : B) (ht : χ.colour t = decide (p % 2 = 1)) :
    CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (min (p + 2) (χ.order + 2))) (ω t) =
      CoxeterSystem.geometricRepresentation cs (rhoProd cs χ q p) (ω t) := by
  by_cases hph : p ≤ χ.order
  · rw [Nat.min_eq_left (by omega), rhoProd_two]
  · have he : p = χ.order + 1 := by omega
    have hne : χ.colour t ≠ decide ((p + 1) % 2 = 1) := by
      rw [ht, colour_succ]
      cases decide (p % 2 = 1) <;> decide
    have hfix := F44.Orth.prod_weight_ne cs χ hω hne
    by_cases hq : q < p
    · calc
        _ = CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (p + 1)) (ω t) := by
          rw [Nat.min_eq_right (by omega), show χ.order + 2 = p + 1 by omega]
        _ = CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (p + 2)) (ω t) := by
          rw [show p + 2 = (p + 1) + 1 by omega, rhoProd_succ cs χ (q + 2) (p + 1) (by omega),
            Glue.geometricRepresentation_mul_apply, hfix]
        _ = _ := by rw [rhoProd_two]
    · have hqe : q = p := by omega
      subst q
      rw [rhoProd_empty cs χ (p + 2) _ (by omega), rhoProd_empty cs χ p p le_rfl]

lemma form_pair_of_long_window [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
    (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (p q : ℕ) (hqp : q ≤ p) (hp : p ≤ χ.order + 1)
    (te tf : B) (hte : χ.colour te = decide (p % 2 = 1)) (htf : χ.colour tf = decide (q % 2 = 1))
    (he : posRoot cs χ p te ∈ aPos cs) (hf : posRoot cs χ q tf ∈ aPos cs)
    (hef : Compat χ (posRoot cs χ p te) (posRoot cs χ q tf))
    (hwin : q + 2 + 2 ≤ min (p + 2) (χ.order + 2)) :
    CoxeterMatrix.geometricForm M (labelY cs χ C p (posRoot cs χ p te)) (labelY cs χ C q (posRoot cs χ q tf)) =
      CoxeterMatrix.geometricForm M (xv χ (posRoot cs χ p te)) (xv χ (posRoot cs χ q tf)) := by
  have helev := (hLev hM p hp _).mpr ⟨te, hte, rfl⟩
  have hflev := (hLev hM q (by omega) _).mpr ⟨tf, htf, rfl⟩
  have hE := hFX _ _ he hf hef p q hp hqp
    helev hflev
  rw [hEu hω p q hqp te tf hte] at hE
  have hEw : CoxeterMatrix.geometricForm M (simpleRoot tf)
      (CoxeterSystem.geometricRepresentation cs (rhoProd cs χ (q + 2) (min (p + 2) (χ.order + 2))) (ω te)) = 0 := by
    rw [window_action cs χ ω hω p q hqp hp te hte]
    linarith
  have hw := hWE C hC (q + 2) (min (p + 2) (χ.order + 2)) tf te hwin (by omega)
    (Nat.min_le_right _ _) (by rw [colour_two]; exact htf) hEw
  rw [hLab hM hω C p q hqp hp te tf hte htf, hX hω p q hqp te tf hte htf,
    hw, window_action cs χ ω hω p q hqp hp te hte]

/-- THE END STATEMENT: `G2Middle`, from the window lemma and the type form.
Hand proof (BRIDGE.txt (iii)): let `C` be a cluster, `e ∈ lev p`, `f ∈ lev q` compatible, `q + 5 ≤ p ≤ h + 1`,
`p + 3 ≤ q + h`.  `hLev`: `e = g_p α_te`, `f = g_q α_tf` (colours of `p`, `q`).  `hFX`: `B(x_e, f) = 0`, so by `hEu`
`B(α_tf, σ(ρ_q ⋯ ρ_(p-1)) ω_te) = 0`.  Put `j = q + 2`, `k = min (p + 2) (h + 2)`: `j + 2 ≤ k`, `k ≤ j + h`,
`k ≤ h + 2`, and `tf` has the colour of `j`.  `rhoProd cs χ (i + 2) (i' + 2) = rhoProd cs χ i i'` (the blocks depend
on parity only), and for `p = h + 1` the extra block `ρ_(h+2)` (the colour of `h`) fixes `ω_te`; so the Euler form
of the window `[j, k)` is `0` and `B(ω_tf, ρ_q ⋯ ρ_(p-1) ω_te) = B(ω_tf, σ(rhoProd cs χ j k) ω_te)`.  `hWE` at
`(C, j, k, tf, te)`, then `hLab` and `hX` give `B(y(C, e), y(C, f)) = B(x_e, x_f)`. -/
theorem g2Middle_of_window [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hM : IsIrreducible M) (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (hLev : TypeLev cs χ) (hLab : TypeLabelForm cs χ ω) (hX : TypeXForm cs χ ω) (hEu : TypeEuler cs χ ω)
    (hFX : FormXvCompat cs χ) (hWE : WindowEuler cs χ ω) :
    G2Middle cs χ := by
  intro C hC e he f hf hef p q hp hgap htop hep hfq
  obtain ⟨te, hte, rfl⟩ := (hLev hM p hp e).mp hep
  obtain ⟨tf, htf, rfl⟩ := (hLev hM q (by omega) f).mp hfq
  exact form_pair_of_long_window cs hM χ ω hω hLev hLab hX hEu hFX hWE
    C hC p q (by omega) hp te tf hte htf he hf hef (by omega)

end Theorem

end HXT88
