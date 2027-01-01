/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.BrOfLe
public import Library.MilnorTools.MapMemFacesPush

@[expose] public section

/-!
# The Fuss complex, noncrossing partitions, and simple facts on fixed and moved spaces

HAND PROOF. The file has mostly definitions: the coloured labels, their rotation and compatibility, the `m`-cluster complex, the complex `CPF^(m)(W)`, the reflection length, the absolute order, the noncrossing partitions and the products of the reflections of a face.
`Fix(w)` is the kernel and `Mov(w)` the image of `w - 1` in the reflection representation, so their dimensions have the sum `|B|` (`fin_mov`).
`mov_mul`: `Mov(ab) ⊆ Mov(a) + Mov(b)`, because `ab v - v = (a (b v) - b v) + (b v - v)`.
`root_mov`: for a simple reflection `s v - v` is a multiple of the simple root; the general case follows by conjugation.
`fix_c_bot`: the bipartite Coxeter element fixes only 0, because `1 - c` is bijective.
`reflLen_inv`, `reflLen_conj`: the inverse and the conjugates of a reflection are reflections. So a word for `w` gives a word of the same length for `w⁻¹` and for `g w g⁻¹`, and the converse holds by the same step.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace FUSS

open F1 F16

attribute [local instance high] Finset.decidableDforallFinset

/-- A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`. -/
structure FussVtx (B : Type) where
  /-- The almost positive root. -/
  root : B →₀ ℝ
  /-- The colour. -/
  colour : ℕ
  /-- The point. -/
  pt : B →₀ ℝ

@[instance_reducible]
noncomputable def FussVtx.linearOrder (B : Type) : LinearOrder (FussVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
/-- The COLOURED LABELS for `m ≥ 1`: `(β, k)` with `β` a positive root and `1 ≤ k ≤ m`, and `(-α_i, 1)` with `α_i` a simple root: a negative simple root has the one colour `1`. -/
noncomputable def labelsM [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) : Finset ((B →₀ ℝ) × ℕ) :=
  (aPos cs ×ˢ Finset.Icc 1 m).filter fun a => a.1 ∈ positiveRoots cs ∨ a.2 = 1

open Classical in
noncomputable def rotM [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a : (B →₀ ℝ) × ℕ) : (B →₀ ℝ) × ℕ :=
  if a.1 ∈ positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (Rphi χ a.1, 1)

def CompatM [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) (a b : (B →₀ ℝ) × ℕ) : Prop :=
  ∃ (n : ℕ) (i : B), (rotM χ m)^[n] a = (-simpleRoot i, 1) ∧ ((rotM χ m)^[n] b).1 i = 0

open Classical in
/-- The `m`-CLUSTER COMPLEX (generalized cluster complex of Fomin and Reading): the sets of pairwise compatible coloured labels. -/
noncomputable def gammaM [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (m : ℕ) : Finset (Finset ((B →₀ ℝ) × ℕ)) :=
  (labelsM cs m).powerset.filter fun f => ∀ a ∈ f, ∀ b ∈ f, a ≠ b → CompatM χ m a b

open Classical in
/-- The FUSS COMPLEX `CPF^(m)(W)` of `m`-cluster parking functions: the faces `{(β, k, σ(u) x_β) : (β, k) ∈ f}`, `f` a face of the `m`-cluster complex, `u ∈ W`. The point depends on the root
alone, not on the colour. -/
noncomputable def cpfM [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Finset (Finset (FussVtx B)) :=
  letI : Fintype W := Fintype.ofFinite W
  ((gammaM χ m) ×ˢ (Finset.univ : Finset W)).image fun p =>
    p.1.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs p.2 (xv χ a.1)⟩ : FussVtx B)

end Defs

end FUSS

namespace PRINTBR

open F1 F16 FUSS

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FussVtx.linearOrder

section Defs

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The FIXED SPACE `V^w := ker (σ(w) - 1)` of `w` in the geometric representation `σ` (Douvropoulos and Josuat-Vergès,
arXiv 2402.03052, Section 2.2). -/
noncomputable def fixSp (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.ker (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)

/-- The MOVED SPACE `Mov(w) := im (σ(w) - 1)` of `w` (Armstrong, Definition 2.4.6). -/
noncomputable def movSp (cs : CoxeterSystem M W) (w : W) : Submodule ℝ (B →₀ ℝ) :=
  LinearMap.range (CoxeterSystem.geometricRepresentation cs w - LinearMap.id)

/-- The REFLECTION LENGTH `ℓ(w)`: the least `k` such that `w` is a product of `k` reflections, a reflection being a
conjugate `u s_i u⁻¹` of a simple reflection (Section 2.2). -/
noncomputable def reflLen (cs : CoxeterSystem M W) (w : W) : ℕ :=
  sInf {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}

/-- The BIPARTITE COXETER ELEMENT `c = c_• c_◦` (Section 2.4): `c_•` is the product of the simple reflections of colour
`true` (the class `Π_•`), `c_◦` that of colour `false` (the class `Π_◦`). -/
noncomputable def coxC [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) : W :=
  χ.prod true * χ.prod false

/-- The ABSOLUTE ORDER relation `ℓ(u) + ℓ(u⁻¹ v) = ℓ(v)`: this is `u ≥ v` in the convention of Section 2.2 of
arXiv 2402.03052 (where `c` is the minimum), and `u ≼ v` in Athanasiadis and Tzanaki, Section 2.3. -/
def absOrd (cs : CoxeterSystem M W) (u v : W) : Prop :=
  reflLen cs u + reflLen cs (u⁻¹ * v) = reflLen cs v

/-- The NONCROSSING PARTITIONS `NC := {π ∈ W : π ≥ c}` for the absolute order of Section 2.2
(`v ≥ w ⇔ ℓ(v) + ℓ(v⁻¹ w) = ℓ(w)`), i.e. `ℓ(π) + ℓ(π⁻¹ c) = ℓ(c)`. -/
def NC [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : Set W :=
  {π | absOrd cs π (coxC χ)}

/-- The PRODUCTS `∏ f` of Proposition 2.17 and Definition 2.18: for an indexing `f = {α_1^{i_1}, …, α_k^{i_k}}` of the
face `f` (a list `l` without repetition whose set is `f`), the product `t_{α_1} ⋯ t_{α_k}` of the reflections of the
roots (the colour is forgotten; `t_α` is the reflection of the root `α`, so `t_{-α} = t_α`), when it lies in `NC` and is
a reduced factorization (`ℓ = k = #f`). -/
def prodF [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) : Set W :=
  {p | ∃ (l : List ((B →₀ ℝ) × ℕ)) (ts : List W), l.Nodup ∧ l.toFinset = f ∧
      List.Forall₂ (fun a t => IsRootReflection cs a.1 t) l ts ∧ p = ts.prod ∧ p ∈ NC cs χ ∧
      reflLen cs p = f.card}

end Defs

end PRINTBR

namespace HXPRINTBR

open F1 F16 FUSS PRINTBR

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FussVtx.linearOrder

section Lin

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `σ(w)`. -/
noncomputable abbrev sg (cs : CoxeterSystem M W) (w : W) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) :=
  CoxeterSystem.geometricRepresentation cs w

theorem sg_mul (cs : CoxeterSystem M W) (a b : W) (v : B →₀ ℝ) : sg cs (a * b) v = sg cs a (sg cs b v) := by
  show CoxeterSystem.geometricRepresentation cs (a * b) v = _
  rw [map_mul]; rfl

theorem sg_one (cs : CoxeterSystem M W) (v : B →₀ ℝ) : sg cs 1 v = v := by
  simp [sg]

theorem sg_inv_sg (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) : sg cs a⁻¹ (sg cs a v) = v := by
  rw [← sg_mul, inv_mul_cancel, sg_one]

theorem sg_sg_inv (cs : CoxeterSystem M W) (a : W) (v : B →₀ ℝ) : sg cs a (sg cs a⁻¹ v) = v := by
  rw [← sg_mul, mul_inv_cancel, sg_one]

theorem mem_fix {cs : CoxeterSystem M W} {w : W} {v : B →₀ ℝ} : v ∈ fixSp cs w ↔ sg cs w v = v := by
  simp [fixSp, LinearMap.mem_ker, sub_eq_zero]

theorem sub_mem_mov (cs : CoxeterSystem M W) (w : W) (v : B →₀ ℝ) : sg cs w v - v ∈ movSp cs w :=
  ⟨v, by simp [sg]⟩

theorem fix_one (cs : CoxeterSystem M W) (v : B →₀ ℝ) : v ∈ fixSp cs 1 := mem_fix.2 (sg_one cs v)

theorem fin_mov [Fintype B] (cs : CoxeterSystem M W) (w : W) :
    Module.finrank ℝ (movSp cs w) + Module.finrank ℝ (fixSp cs w) = Fintype.card B := by
  have h := LinearMap.finrank_range_add_finrank_ker (sg cs w - LinearMap.id)
  rw [Module.finrank_finsupp_self] at h
  exact h

theorem mov_mul (cs : CoxeterSystem M W) (a b : W) : movSp cs (a * b) ≤ movSp cs a ⊔ movSp cs b := by
  rintro _ ⟨v, rfl⟩
  have h : (sg cs (a * b) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) v = (sg cs a (sg cs b v) - sg cs b v) + (sg cs b v - v) := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, sg_mul]; abel
  rw [h]
  exact Submodule.add_mem_sup (sub_mem_mov cs a _) (sub_mem_mov cs b v)

theorem mov_one (cs : CoxeterSystem M W) : movSp cs (1 : W) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨v, rfl⟩
  simp [sg_one]

theorem simple_mov (cs : CoxeterSystem M W) (i : B) (u : B →₀ ℝ) :
    sg cs (cs.simple i) u - u ∈ Submodule.span ℝ {simpleRoot i} := by
  have h : sg cs (cs.simple i) = CoxeterMatrix.geometricReflection M i := by
    simp [sg, CoxeterSystem.geometricRepresentation, CoxeterSystem.lift_apply_simple]
  rw [h]
  simp only [CoxeterMatrix.geometricReflection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.toSpanSingleton_apply]
  rw [sub_sub_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem root_mov (cs : CoxeterSystem M W) {β : B →₀ ℝ} {t : W} (h : IsRootReflection cs β t) :
    movSp cs t ≤ Submodule.span ℝ {β} := by
  obtain ⟨w, i, hβ, rfl⟩ := h
  rintro _ ⟨v, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (simple_mov cs i (sg cs w⁻¹ v))
  have : (sg cs (w * cs.simple i * w⁻¹) - LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) v = sg cs w (sg cs (cs.simple i) (sg cs w⁻¹ v) - sg cs w⁻¹ v) := by
    rw [LinearMap.sub_apply, LinearMap.id_apply, sg_mul, sg_mul, map_sub, sg_sg_inv]
  rw [this, ← hr, map_smul, hβ]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Lin

section Key

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem fix_c_bot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) : fixSp cs (coxC χ) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  have h0 : ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - sg cs (coxC χ)) v = ((LinearMap.id : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ)) - sg cs (coxC χ)) 0 := by
    simp [mem_fix.1 hv]
  exact (Submodule.mem_bot ℝ).2 ((F16.one_sub_cox_bijective cs χ).1.1 h0)

theorem isRefl_inv (cs : CoxeterSystem M W) {t : W} (h : cs.IsReflection t) : cs.IsReflection t⁻¹ := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨w, i, by simp [mul_assoc, CoxeterSystem.inv_simple]⟩

theorem isRefl_conj (cs : CoxeterSystem M W) (g : W) {t : W} (h : cs.IsReflection t) : cs.IsReflection (g * t * g⁻¹) := by
  obtain ⟨w, i, rfl⟩ := h
  exact ⟨g * w, i, by group⟩

theorem len_inv_le (cs : CoxeterSystem M W) {w : W} {k : ℕ}
    (h : k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}) :
    k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w⁻¹} := by
  obtain ⟨l, hl, hr, hp⟩ := h
  refine ⟨(l.map fun x => x⁻¹).reverse, by simp [hl], ?_, by rw [← List.prod_inv_reverse, hp]⟩
  intro t ht
  rw [List.mem_reverse, List.mem_map] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  exact isRefl_inv cs (hr x hx)

theorem reflLen_inv (cs : CoxeterSystem M W) (w : W) : reflLen cs w⁻¹ = reflLen cs w := by
  unfold reflLen
  congr 1
  ext k
  constructor
  · intro h; have := len_inv_le cs h; rwa [inv_inv] at this
  · exact len_inv_le cs

theorem len_conj_le (cs : CoxeterSystem M W) (g : W) {w : W} {k : ℕ}
    (h : k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = w}) :
    k ∈ {k | ∃ l : List W, l.length = k ∧ (∀ t ∈ l, cs.IsReflection t) ∧ l.prod = g * w * g⁻¹} := by
  obtain ⟨l, hl, hr, hp⟩ := h
  refine ⟨l.map (MulAut.conj g), by simp [hl], ?_, ?_⟩
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    rw [MulAut.conj_apply]
    exact isRefl_conj cs g (hr x hx)
  · rw [← map_list_prod, hp, MulAut.conj_apply]

theorem reflLen_conj (cs : CoxeterSystem M W) (g w : W) : reflLen cs (g * w * g⁻¹) = reflLen cs w := by
  unfold reflLen
  congr 1
  ext k
  constructor
  · intro h; have := len_conj_le cs g⁻¹ h; rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at this
  · exact len_conj_le cs g

theorem prod_inv_self [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (b : Bool) : (χ.prod b)⁻¹ = χ.prod b :=
  inv_eq_of_mul_eq_one_right (F9.Bic.prod_mul_self' cs (F16.Glue.toF9 χ) b)

end Key

section Poset

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A chosen element of a set of `W`. -/
noncomputable def rep (C : Set W) : W := @Classical.epsilon W ⟨1⟩ (· ∈ C)

/-- A face of `FUSS.cpfM`: the labels of `f` with the points `σ(z) x_a`. -/
noncomputable def face [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) :
    Finset (FussVtx B) :=
  f.image fun a => (⟨a.1, a.2, CoxeterSystem.geometricRepresentation cs z (xv χ a.1)⟩ : FussVtx B)

/-- The bridge map: `(C, f) ↦` the face of `f` at `rep C · c_◦`. -/
noncomputable def Phi [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (x : Set W × Finset ((B →₀ ℝ) × ℕ)) :
    Finset (FussVtx B) :=
  face cs χ x.2 (rep x.1 * χ.prod false)

end Poset

end HXPRINTBR
