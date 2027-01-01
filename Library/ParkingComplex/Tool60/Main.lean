/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step73.Bridge
public import Mathlib

@[expose] public section

/-!
# The sheet of the second half of a facet is unique

HAND PROOF. Two vertices are adjacent by the rule if one group element sends the first point to a positive multiple of a fundamental weight omega_i,
and the second to a positive multiple of u omega_j, where the word u depends only on i and on the two labels.
`form_eq_of_mixedAdj`: if (a, y), (b, z) are adjacent and (a, g y), (b, g' z) are adjacent, then B(g y, g' z) = B(y, z). A positive multiple of a
fundamental weight is in the closed chamber, and the closed chamber meets each orbit in one point (`weight_orbit_unique`). So the two adjacencies use
the same i, the same j and the same multiples, and both inner products are equal to the inner product of the same two vectors.
`label_unique`: let C be a cluster such that the points x_a, a in C, span the space. If y and g y, both with the label b, are adjacent to (a, x_a) for
all a in C, then g y = y. The products B(x_a, y) and B(x_a, g y) are equal for all a in C, and the form is nondegenerate (`eq_of_cluster_pairings`).
`sheet_unique` and `oneSheet_of_exists`: for two clusters C and C' there is at most one group element r such that all (a, x_a), a in C, are adjacent
to all (b, r x_b), b in C'. Two such elements agree on all x_b by `label_unique`, these points span the space, and the representation is faithful.
`sheet_labels_agree`: if the second clusters are different, the two elements still agree on x_b for the common labels b.

FIDELITY. This is a support file. It states no printed result of the paper. The hypothesis that the points of each cluster span the space is explicit
in the statements.
-/

namespace HXT60

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def absDk [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (v w : CPFVtx B) : ℕ :=
  min (k w.root + 1 - k v.root).val (2 * (χ.order + 2) - (k w.root + 1 - k v.root).val)

def mixedAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v w : CPFVtx B) : Prop :=
  ∃ (g : W) (i j : B) (t s : ℝ), 0 < t ∧ 0 < s ∧
    CoxeterSystem.geometricRepresentation cs g v.pt = t • ω i ∧
    CoxeterSystem.geometricRepresentation cs g w.pt =
      s • CoxeterSystem.geometricRepresentation cs
        (altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i)) (absDk χ k v w - 2)) (ω j)

def IsCluster [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (C : Finset (B →₀ ℝ)) : Prop :=
  C ∈ gammaC χ ∧ ∀ D ∈ gammaC χ, C ⊆ D → C = D

def SheetAdj [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (C C' : Finset (B →₀ ℝ)) (r : W) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C', mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩

end Xi

section Inputs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def ClusterSpans [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : Prop :=
  ∀ C : Finset (B →₀ ℝ), IsCluster χ C → Submodule.span ℝ (xv χ '' (C : Set (B →₀ ℝ))) = ⊤

end Inputs

section Sheets

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

lemma weight_chamber [Fintype B] [DecidableEq B] (ω : B → B →₀ ℝ)
    (hω : IsFundamentalWeights M ω) (i : B) (t : ℝ) (ht : 0 ≤ t) :
    ∀ j, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot j) (t • ω i) := by
  intro j
  rw [map_smul, hω]
  split_ifs <;> simp_all only [smul_eq_mul, mul_one, mul_zero, le_refl]

lemma weight_orbit_unique [Fintype B] [DecidableEq B] [Finite W]
    (cs : CoxeterSystem M W) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (i j : B) (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x : B →₀ ℝ) (p q : W)
    (hp : CoxeterSystem.geometricRepresentation cs p x = t • ω i)
    (hq : CoxeterSystem.geometricRepresentation cs q x = s • ω j) : i = j ∧ t = s := by
  unfold IsFundamentalWeights at hω
  have he : CoxeterSystem.geometricRepresentation cs (q * p⁻¹) (t • ω i) = s • ω j := by
    rw [← hp, Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply, hq]
  have hc := F73.Bridge.eq_of_mem_closedChamber cs (weight_chamber ω hω i t ht.le)
    (w := q * p⁻¹) (by rw [he]; exact weight_chamber ω hω j s hs.le)
  rw [he] at hc
  have hi := congrArg (CoxeterMatrix.geometricForm M (simpleRoot i)) hc
  simp only [map_smul, hω, ite_true, smul_eq_mul, mul_one] at hi
  have hij : i = j := by
    by_contra hn
    simp only [if_neg hn, mul_zero] at hi
    linarith
  subst j
  simp only [ite_true, mul_one] at hi
  exact ⟨rfl, hi.symm⟩

/-- THE METRIC SHADOW OF THE RULE ("INNER PRODUCT"): if `(a, y)`, `(b, z)` are adjacent and so
are `(a, σ(g) y)`, `(b, σ(g') z)`, then the two pairs have the same inner product.  (The closed chamber meets each
orbit once, so `i`, `t`, `j`, `s` and the word `u` of the rule are fixed by the two orbits and the two roots.) -/
theorem form_eq_of_mixedAdj [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (a b y z : B →₀ ℝ) (g g' : W)
    (h₁ : mixedAdj cs χ ω k ⟨a, y⟩ ⟨b, z⟩)
    (h₂ : mixedAdj cs χ ω k ⟨a, CoxeterSystem.geometricRepresentation cs g y⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs g' z⟩) :
    CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs g y)
        (CoxeterSystem.geometricRepresentation cs g' z) =
      CoxeterMatrix.geometricForm M y z := by
  obtain ⟨p, i, j, t, s, ht, hs, hy, hz⟩ := h₁
  obtain ⟨q, i', j', t', s', ht', hs', hy', hz'⟩ := h₂
  have he := weight_orbit_unique cs ω hω i i' t t' ht ht' y p (q * g) hy
    (by simpa only [Glue.geometricRepresentation_mul_apply] using hy')
  rcases he with ⟨hi, htEq⟩
  subst i'
  subst t'
  let u := altProd (χ.prod (χ.colour i)) (χ.prod (!χ.colour i))
    (absDk χ k ⟨a, y⟩ ⟨b, z⟩ - 2)
  change CoxeterSystem.geometricRepresentation cs p z =
    s • CoxeterSystem.geometricRepresentation cs u (ω j) at hz
  change CoxeterSystem.geometricRepresentation cs q (CoxeterSystem.geometricRepresentation cs g' z) =
    s' • CoxeterSystem.geometricRepresentation cs u (ω j') at hz'
  have hp : CoxeterSystem.geometricRepresentation cs (u⁻¹ * p) z = s • ω j := by
    rw [Glue.geometricRepresentation_mul_apply, hz, map_smul,
      Glue.geometricRepresentation_inv_apply_apply]
  have hq : CoxeterSystem.geometricRepresentation cs (u⁻¹ * (q * g')) z = s' • ω j' := by
    rw [Glue.geometricRepresentation_mul_apply, Glue.geometricRepresentation_mul_apply,
      hz', map_smul, Glue.geometricRepresentation_inv_apply_apply]
  have he2 := weight_orbit_unique cs ω hω j j' s s' hs hs' z _ _ hp hq
  rcases he2 with ⟨hj, hsEq⟩
  subst j'
  subst s'
  calc
    _ = CoxeterMatrix.geometricForm M
        (CoxeterSystem.geometricRepresentation cs q (CoxeterSystem.geometricRepresentation cs g y))
        (CoxeterSystem.geometricRepresentation cs q (CoxeterSystem.geometricRepresentation cs g' z)) :=
      (Glue.geometricForm_geometricRepresentation cs q _ _).symm
    _ = CoxeterMatrix.geometricForm M (t • ω i)
        (s • CoxeterSystem.geometricRepresentation cs u (ω j)) := by rw [hy', hz']
    _ = CoxeterMatrix.geometricForm M (CoxeterSystem.geometricRepresentation cs p y)
        (CoxeterSystem.geometricRepresentation cs p z) := by rw [hy, hz]
    _ = _ := Glue.geometricForm_geometricRepresentation cs p y z

lemma eq_of_cluster_pairings [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (hCS : ClusterSpans χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C)
    (y z : B →₀ ℝ)
    (h : ∀ a ∈ C, CoxeterMatrix.geometricForm M (xv χ a) y =
      CoxeterMatrix.geometricForm M (xv χ a) z) : y = z := by
  have hl : (CoxeterMatrix.geometricForm M).flip y = (CoxeterMatrix.geometricForm M).flip z := by
    apply LinearMap.ext_on (hCS C hC)
    rintro v ⟨a, ha, rfl⟩
    exact h a ha
  have hd : CoxeterMatrix.geometricForm M (y - z) (y - z) = 0 := by
    rw [map_sub]
    have he := DFunLike.congr_fun hl (y - z)
    change CoxeterMatrix.geometricForm M (y - z) y = CoxeterMatrix.geometricForm M (y - z) z at he
    rw [he, sub_self]
  by_contra hn
  have hp := Glue.geometricForm_pos cs (y - z) (sub_ne_zero.mpr hn)
  linarith

/-- UNIQUENESS: over a cluster `C` and a root `b`, at
most one point of an orbit `W y` is adjacent to every vertex `(a, x_a)`, `a ∈ C`, of `(C, 1)+`. -/
theorem label_unique [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b y : B →₀ ℝ) (g : W)
    (hy : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, y⟩)
    (hgy : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩ ⟨b, CoxeterSystem.geometricRepresentation cs g y⟩) :
    CoxeterSystem.geometricRepresentation cs g y = y := by
  apply eq_of_cluster_pairings cs χ hCS C hC
  intro a ha
  have ht := form_eq_of_mixedAdj cs χ ω hω k a b (xv χ a) y 1 g (hy a ha)
    (by simpa only [Glue.geometricRepresentation_one_apply] using hgy a ha)
  simpa only [Glue.geometricRepresentation_one_apply] using ht

lemma sheet_label_eq [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hCS : ClusterSpans χ)
    (C : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (b : B →₀ ℝ) (r r' : W)
    (hr : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs r (xv χ b)⟩)
    (hr' : ∀ a ∈ C, mixedAdj cs χ ω k ⟨a, xv χ a⟩
      ⟨b, CoxeterSystem.geometricRepresentation cs r' (xv χ b)⟩) :
    CoxeterSystem.geometricRepresentation cs r (xv χ b) =
      CoxeterSystem.geometricRepresentation cs r' (xv χ b) := by
  have he := label_unique cs χ ω hω k hCS C hC b
    (CoxeterSystem.geometricRepresentation cs r (xv χ b)) (r' * r⁻¹) hr
    (by simpa only [Glue.geometricRepresentation_mul_apply,
      Glue.geometricRepresentation_inv_apply_apply] using hr')
  simpa only [Glue.geometricRepresentation_mul_apply,
    Glue.geometricRepresentation_inv_apply_apply] using he.symm

theorem sheet_unique [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hC' : IsCluster χ C') (r r' : W)
    (hr : SheetAdj cs χ ω k C C' r) (hr' : SheetAdj cs χ ω k C C' r') :
    r = r' := by
  apply Glue.geometricRepresentation_injective cs
  apply LinearMap.ext_on (hCS C' hC')
  rintro v ⟨b, hb, rfl⟩
  exact sheet_label_eq cs χ ω hω k hCS C hC b r r'
    (fun a ha => hr a ha b hb) (fun a ha => hr' a ha b hb)

theorem oneSheet_of_exists [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C C' : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (hC' : IsCluster χ C')
    (hex : ∃ r : W, SheetAdj cs χ ω k C C' r) :
    ∃! r : W, SheetAdj cs χ ω k C C' r := by
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, hr, fun r' hr' => sheet_unique cs χ ω hω k hCS C C' hC hC' r' r hr' hr⟩

/-- THE X- SIDE (the mirror form): two sheets out of one cluster `C`
agree on the common labels, `r x_b = r₂ x_b` for `b ∈ C' ∩ C'₂` (both are THE label over `b` adjacent to `(C, 1)+`). -/
theorem sheet_labels_agree [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (hω : IsFundamentalWeights M ω) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hCS : ClusterSpans χ) (C C' C'₂ : Finset (B →₀ ℝ)) (hC : IsCluster χ C) (r r₂ : W)
    (hr : SheetAdj cs χ ω k C C' r) (hr₂ : SheetAdj cs χ ω k C C'₂ r₂) (b : B →₀ ℝ) (hb : b ∈ C')
    (hb₂ : b ∈ C'₂) :
    CoxeterSystem.geometricRepresentation cs r (xv χ b) = CoxeterSystem.geometricRepresentation cs r₂ (xv χ b) := by
  exact sheet_label_eq cs χ ω hω k hCS C hC b r r₂
    (fun a ha => hr a ha b hb) (fun a ha => hr₂ a ha b hb₂)

end Sheets

end HXT60
