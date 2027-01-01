/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.MemGammaM

@[expose] public section

/-!
# The complex `Δ` by labels, and the shelling from its restriction faces

The first part has the definitions: the rotation of the coloured roots, the compatibility, the `m`-cluster complex `gammaP`, the position of a label, the lexicographic order of the clusters, the set `T(C, z)`, and the complex `cpfL` of the faces `[f, z]` with the vertices `(a, z λ(a))`, `a ∈ f`.

HAND PROOF of `unitProof_THM51A`. Hypotheses: `THM52` (a part `f` of `C_i` has `[f, z_i]` in no earlier facet if and only if `f` contains `T(C_i, z_i)`) and `LEM43B` (each face of the `m`-cluster complex is in an `m`-cluster).
1. For a fixed `z` the map from labels to vertices is injective. So `[f, z]` has as many vertices as `f`, and `[f, z] ⊆ [g, z]` if and only if `f ⊆ g`.
2. So the facet `[C_i, z_i]` has `n` vertices and contains `[T(C_i, z_i), z_i]`. A set `S` of its vertices is `[f, z_i]` with `f ⊆ C_i` (`sub_pf`), and it is a face, because a subset of a compatible set is compatible.
3. By `THM52` and step 1, `S` is in no earlier facet if and only if it contains `[T(C_i, z_i), z_i]`.
4. A face `[f, z]` is in a facet: take an `m`-cluster `C` with `f ⊆ C` by `LEM43B`. The pair `(C, z)` is in the list.

FIDELITY STATEMENT. This is a support file. It states no printed result of the paper. The theorem is a reduction: the two statements above are its hypotheses.
-/

namespace P1OF

open F1 F16 FUSS

attribute [local instance] FUSS.FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `λ` of Section 4.1 on a label, the colour forgotten: `λ(b) = Σ_{j ∈ J} b_j ω_j - Σ_{i ∈ K} b_i ω_i`, where `J` is the
class of the black nodes (colour `true`) and `K` the class of the white nodes (colour `false`); this is `TWU.lamV χ`
(`λ(α_i) = ε_i ω_i`, `ε_i = 1` on black and `-1` on white nodes, `ω_i` the fundamental weights). -/
noncomputable def lamL {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : (B →₀ ℝ) × ℕ) : B →₀ ℝ :=
  TWU.lamV χ a.1

open Classical in
/-- The paper's ROTATION on the almost positive roots (Section 4.1), `t_K t_J` (`t_J` first), `J` the black class (colour
`true`), `K` the white class: `t_J` fixes `-α_i` for `i ∈ K` and is `c_J` elsewhere, `t_K` likewise. Written out: `α_j ↦ -α_j`
for `j ∈ J` (`t_J α_j = c_J α_j = -α_j`, then `t_K` fixes `-α_j`); `-α_i ↦ α_i` for `i ∈ K` (`t_J` fixes `-α_i`, then
`t_K(-α_i) = c_K(-α_i) = α_i`); every other `b ↦ c_K c_J b` (`t_J b = c_J b`, which is not some `-α_j`, `j ∈ J`, as `b ≠ α_j`, so
`t_K` acts by `c_K`). `c_J = χ.prod true`, `c_K = χ.prod false`. -/
noncomputable def RP [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (x : B →₀ ℝ) : B →₀ ℝ :=
  if ∃ j, χ.colour j = true ∧ x = simpleRoot j then -x
  else if ∃ i, χ.colour i = false ∧ x = -simpleRoot i then -x
  else CoxeterSystem.geometricRepresentation cs (χ.prod false * χ.prod true) x

open Classical in
/-- The ROTATION `R` of the labels (Section 4.1): `b^k ↦ b^(k+1)` for a positive root `b` and `k < m`; on `b^m` and on `-α_i`
it is `t_K t_J` (`RP`), the result getting the colour `1`. -/
noncomputable def rotP [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) :
    (B →₀ ℝ) × ℕ :=
  if a.1 ∈ positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (RP χ a.1, 1)

/-- COMPATIBLE (Section 4.1): the `R`-invariant relation in which `-α_i` and `a` are compatible iff `a_i = 0`, in the
exists form: for some `n` and `i`, `R^n a = -α_i` and the `α_i`-coefficient of `R^n b` is `0` (that the relation exists and
is symmetric, and every orbit meets a `-α_i`, is cited: (Z2), [4, Theorem 3.4]). -/
def CompatP [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a b : (B →₀ ℝ) × ℕ) : Prop :=
  ∃ (n : ℕ) (i : B), (rotP χ m)^[n] a = (-simpleRoot i, 1) ∧ ((rotP χ m)^[n] b).1 i = 0

open Classical in
/-- The `m`-CLUSTER COMPLEX of Section 4.1 for the colouring `(J, K)` (`J` black): the sets of labels (`FUSS.labelsM`)
that are pairwise compatible. -/
noncomputable def gammaP [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) :
    Finset (Finset ((B →₀ ℝ) × ℕ)) :=
  (labelsM cs m).powerset.filter fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatP χ m a b

open Classical in
/-- An `m`-CLUSTER (Section 4.1: "a cluster a face with `n` labels"): a face of the paper's `m`-cluster complex `gammaP`
with as many labels as nodes. -/
def IsCl [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (C : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  C ∈ gammaP χ m ∧ C.card = Fintype.card B

/-- The root `b` lies in SLICE `s` (Section 4.1): `1 ≤ s ≤ h` (`h = χ.order`, the order of `c_J c_K`) and
`b = c_J c_K c_J ⋯ α_i` (`s - 1` factors, starting with `c_J`) with `i ∈ J` for `s` odd and `i ∈ K` for `s` even. -/
def InSlice [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (s : ℕ) (b : B →₀ ℝ) : Prop :=
  1 ≤ s ∧ s ≤ χ.order ∧ ∃ i : B, χ.colour i = decide (s % 2 = 1) ∧
    CoxeterSystem.geometricRepresentation cs (altProd (χ.prod true) (χ.prod false) (s - 1)) (simpleRoot i) = b

/-- The slice of a root: the least `s` with `InSlice χ s b` (each positive root lies in exactly one slice, (Z1), cited). -/
noncomputable def sliceOf [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (b : B →₀ ℝ) : ℕ :=
  sInf {s | InSlice χ s b}

open Classical in
/-- The POSITION of a label (Section 4.1): `pos(-α_i) = 0` for `i ∈ K`, `pos(b^k) = s + (k - 1) h` for `b` in slice
`s`, and `pos(-α_j) = m h + 1` for `j ∈ J`. -/
noncomputable def pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : ℕ :=
  if ∃ i, χ.colour i = false ∧ a.1 = -simpleRoot i then 0
  else if ∃ j, χ.colour j = true ∧ a.1 = -simpleRoot j then m * χ.order + 1
  else sliceOf χ a.1 + (a.2 - 1) * χ.order

/-- An ORDER OF THE LABELS by position, ties fixed in any way (Section 4.1): a rank `ρ`, injective on the labels, with
`pos a < pos b → ρ a < ρ b`. -/
def IsLabOrd [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) : Prop :=
  Set.InjOn ρ ↑(labelsM cs m) ∧ ∀ a ∈ labelsM cs m, ∀ b ∈ labelsM cs m, pos χ m a < pos χ m b → ρ a < ρ b

open Classical in
/-- LEX (Section 4.2): clusters are written as increasing lists of labels and compared lexicographically; here the
increasing list of the ranks `ρ` of the labels of `C` against that of `C'`. -/
def lexLt (ρ : (B →₀ ℝ) × ℕ → ℕ) (C C' : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  List.Lex (· < ·) ((C.image ρ).sort (· ≤ ·)) ((C'.image ρ).sort (· ≤ ·))

open Classical in
/-- `D(C)` (Section 4.2): the labels `k ∈ C` such that `C \ k` lies in an earlier cluster. -/
noncomputable def Dset [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) : Finset ((B →₀ ℝ) × ℕ) :=
  C.filter fun k => ∃ C', IsCl χ m C' ∧ C.erase k ⊆ C' ∧ lexLt ρ C' C

/-- The WALL ROOT of the label `k` of `C` for the vector map `y` (Section 2.1 `r_C(k)` for `y = λ`; Lemma 4.4 `g(C, k)`):
a positive root orthogonal to `y(a)` for every `a ∈ C`, `a ≠ k` (chosen; it is unique by Lemma 4.4). -/
noncomputable def wallR {α : Type*} (cs : CoxeterSystem M W) (y : α → B →₀ ℝ) (C : Finset α) (k : α) : B →₀ ℝ :=
  Classical.epsilon fun r : B →₀ ℝ =>
    r ∈ positiveRoots cs ∧ ∀ a ∈ C, a ≠ k → F16.CoxeterMatrix.geometricForm M r (y a) = 0

/-- `v` is a NEGATIVE ROOT (`v < 0`, `v ∈ -Φ⁺`). -/
def IsNegRoot (cs : CoxeterSystem M W) (v : B →₀ ℝ) : Prop := -v ∈ positiveRoots cs

open Classical in
/-- The face `[f, z] = {(a, z λ(a)) : a ∈ f}` (Section 5.1), a vertex being (root, colour, point). -/
noncomputable def pf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    Finset (FussVtx B) :=
  f.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B)

open Classical in
/-- `CPF^(m)(W)` as in Section 5.1: the faces `[f, z]`, `f` a face of the `m`-cluster complex `gammaP`, `z ∈ W`. -/
noncomputable def cpfL [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) :
    Finset (Finset (FussVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((gammaP χ m) ×ˢ (Finset.univ : Finset W)).image fun p => pf χ p.1 p.2

/-- A LISTING of the facets `[C, z]` in the order of Theorem 5.1 (A): for `i < N` the pairs `(Cs i, zs i)` run through all
pairs (an `m`-cluster, an element of `W`), each once; listed by the length of `z`, and for equal `z` by LEX. -/
def IsPaperList [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W) : Prop :=
  (∀ i < N, IsCl χ m (Cs i)) ∧
  (∀ C z, IsCl χ m C → ∃ i < N, Cs i = C ∧ zs i = z) ∧
  (∀ i < N, ∀ j < N, Cs i = Cs j → zs i = zs j → i = j) ∧
  ∀ i j, i < j → j < N →
    cs.length (zs i) ≤ cs.length (zs j) ∧ (zs i = zs j → lexLt ρ (Cs i) (Cs j))

open Classical in
/-- `T(C, z) = D(C) ∪ {k ∈ C : z g(C, k) < 0}` (Theorem 5.2), `g(C, k)` the wall root for `λ`. -/
noncomputable def Tset [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) : Finset ((B →₀ ℝ) × ℕ) :=
  Dset χ m ρ C ∪ C.filter fun k => IsNegRoot cs (CoxeterSystem.geometricRepresentation cs z (wallR cs (lamL χ) C k))

/-- `Φ⁺(f)` (Section 4.3): the positive roots orthogonal to `λ(a)` for all `a ∈ f`. -/
def PhiP (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : Set (B →₀ ℝ) :=
  {r | r ∈ positiveRoots cs ∧ ∀ a ∈ f, F16.CoxeterMatrix.geometricForm M r (lamL χ a) = 0}

/-- `Π(f)` (Section 4.3): the simple roots of `Φ⁺(f)`, the elements of `Φ⁺(f)` that are not a nonnegative combination of
other elements of `Φ⁺(f)`. -/
def PiF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : Set (B →₀ ℝ) :=
  {r | r ∈ PhiP cs χ f ∧ ¬ ∃ (s : Finset (B →₀ ℝ)) (c : (B →₀ ℝ) → ℝ),
      (↑s : Set (B →₀ ℝ)) ⊆ PhiP cs χ f \ {r} ∧ (∀ x ∈ s, 0 ≤ c x) ∧ r = ∑ x ∈ s, c x • x}

/-- `C` is THE FIRST CLUSTER THAT CONTAINS `f` (Lemma 4.5, Corollary 4.6): an `m`-cluster containing `f` that comes before
every other `m`-cluster containing `f` in LEX. -/
def IsFirst [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (ρ : (B →₀ ℝ) × ℕ → ℕ)
    (C f : Finset ((B →₀ ℝ) × ℕ)) : Prop :=
  IsCl χ m C ∧ f ⊆ C ∧ ∀ C', IsCl χ m C' → f ⊆ C' → C' ≠ C → lexLt ρ C C'

end Defs

end P1OF

namespace P1F5

open F1 F16 FUSS P1OF

attribute [local instance] FUSS.FussVtx.linearOrder

def THM52 : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        ∀ i < N, ∀ f, f ⊆ Cs i →
          ((∀ j < i, ¬ pf χ f (zs i) ⊆ pf χ (Cs j) (zs j)) ↔ Tset cs χ m ρ (Cs i) (zs i) ⊆ f)

/-- A named hypothesis here: every face of the `m`-cluster complex lies in an
`m`-cluster. -/
def LEM43B : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ f ∈ gammaP χ m, ∃ C, IsCl χ m C ∧ f ⊆ C

/-- **This order is a shelling with these restriction faces.** For every finite
irreducible Coxeter system, every colouring, every `m ≥ 1`, every order of the labels by position and every listing of
the facets `[C, z]` of `CPF^(m)(W)` by the length of `z` and then LEX: the facets `Fc i = [Cs i, zs i]` with the faces
`τ i = [T(Cs i, zs i), zs i]` are interval-shelling data of `CPF^(m)(W)` with facets of `n` vertices (the body of
`SHL.IvShell`): the faces of `Fc i` in no earlier facet are exactly those that contain `τ i`, and every face lies in a
facet. -/
def THM51A : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W),
    IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ ρ : (B →₀ ℝ) × ℕ → ℕ, IsLabOrd cs χ m ρ →
      ∀ (N : ℕ) (Cs : ℕ → Finset ((B →₀ ℝ) × ℕ)) (zs : ℕ → W), IsPaperList cs χ m ρ N Cs zs →
        (∀ i < N, (pf χ (Cs i) (zs i)).card = Fintype.card B ∧
            pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i) ⊆ pf χ (Cs i) (zs i) ∧
            ∀ S, S ⊆ pf χ (Cs i) (zs i) →
              ((S ∈ cpfL cs χ m ∧ ∀ j < i, ¬ S ⊆ pf χ (Cs j) (zs j)) ↔
                pf χ (Tset cs χ m ρ (Cs i) (zs i)) (zs i) ⊆ S)) ∧
          ∀ S ∈ cpfL cs χ m, ∃ i < N, S ⊆ pf χ (Cs i) (zs i)

section Proof

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
theorem pf_inj {cs : CoxeterSystem M W} (χ : Bicolouring cs) (z : W) :
    Function.Injective (fun a : (B →₀ ℝ) × ℕ =>
      (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B)) := by
  intro a b h
  simp only [FussVtx.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

open Classical in
theorem pf_card {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    (pf χ f z).card = f.card := by
  unfold pf
  convert Finset.card_image_of_injective f (pf_inj χ z)

open Classical in
theorem pf_sub_iff {cs : CoxeterSystem M W} (χ : Bicolouring cs) (f g : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    pf χ f z ⊆ pf χ g z ↔ f ⊆ g := by
  unfold pf
  convert Finset.image_subset_image_iff (pf_inj χ z)

open Classical in
theorem Tset_sub [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ)
    (ρ : (B →₀ ℝ) × ℕ → ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W) : Tset cs χ m ρ C z ⊆ C := by
  intro x hx
  unfold Tset at hx
  rcases Finset.mem_union.mp hx with h | h
  · unfold Dset at h
    exact (Finset.mem_filter.mp h).1
  · exact (Finset.mem_filter.mp h).1

open Classical in
theorem gammaP_sub [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ)
    {f C : Finset ((B →₀ ℝ) × ℕ)} (hC : C ∈ gammaP χ m) (hf : f ⊆ C) : f ∈ gammaP χ m := by
  unfold gammaP at hC ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hC ⊢
  exact ⟨hf.trans hC.1, fun a ha b hb hab => hC.2 a (hf ha) b (hf hb) hab⟩

open Classical in
theorem sub_pf {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset ((B →₀ ℝ) × ℕ)) (z : W)
    (S : Finset (FussVtx B)) (hS : S ⊆ pf χ C z) : ∃ f, f ⊆ C ∧ pf χ f z = S := by
  refine ⟨C.filter fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (lamL χ a)⟩ : FussVtx B) ∈ S,
    fun a ha => (Finset.mem_filter.mp ha).1, ?_⟩
  ext v
  unfold pf
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  · intro hv
    have hv' := hS hv
    unfold pf at hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hv⟩, rfl⟩

end Proof

theorem unitProof_THM51A (h52 : THM52) (h43 : LEM43B) : THM51A := by
  classical
  intro B W _ _ M _ _ cs hirr χ m hm ρ hρ N Cs zs hL
  refine ⟨fun i hi => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [pf_card]
    exact (hL.1 i hi).2
  · exact (pf_sub_iff χ _ _ _).2 (Tset_sub cs χ m ρ _ _)
  · intro S hS
    obtain ⟨f, hf, rfl⟩ := sub_pf χ (Cs i) (zs i) S hS
    have hmem : pf χ f (zs i) ∈ cpfL cs χ m := by
      simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
      exact ⟨f, zs i, gammaP_sub χ m (hL.1 i hi).1 hf, rfl⟩
    rw [pf_sub_iff, ← h52 B W M cs hirr χ m hm ρ hρ N Cs zs hL i hi f hf]
    exact ⟨fun h => h.2, fun h => ⟨hmem, h⟩⟩
  · intro S hS
    simp only [cpfL, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists] at hS
    obtain ⟨f, z, hp, rfl⟩ := hS
    obtain ⟨C, hC, hfC⟩ := h43 B W M cs hirr χ m hm f hp
    obtain ⟨i, hi, hCi, hzi⟩ := hL.2.1 C z hC
    refine ⟨i, hi, ?_⟩
    rw [hCi, hzi]
    exact (pf_sub_iff χ f C z).2 hfC

end P1F5
