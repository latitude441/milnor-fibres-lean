/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step16.Main
public import Library.ParkingComplex.Step1.Glue
public import Library.ParkingComplex.Step44.Main
public import Library.ParkingComplex.Step48.XApi
public import Library.ParkingComplex.Step72.Lev

@[expose] public section

/-!
# The rays of the doubled complex near a chamber of the real space

HAND PROOF. Let `h` be the order of the product of the two colour classes and `N = h + 2`. A vertex
of the doubled complex is a vertex `(a, y)` of one of two copies of `X`. Its ray is `(cos θ · y, sin
θ · y)` with `θ = π (k + ε) / N`, where `k` is the level of the root `a` and `ε` is `0` on the first
copy and `1` on the second. The facts on levels are named hypotheses.

(1) The levels of the simple roots and their negatives: `-α_i` has the level `0` and `α_i` the level
`h` for `i` of the first colour; `α_j` has the level `1` and `-α_j` the level `h + 1` for `j` of the
second colour (`levIdx_simpleRoot`). The vectors: with `t` the class of the first colour, `g t`
sends `x_(-α_i)` to `½ g ω_i` for the first colour and `x_(α_j)` to `½ g ω_j` for the second; the
other sign of the root gives the other sign of the vector.

(2) `xiRay_baseVtx`: over `-α_i` take the first copy for the first colour (`θ = 0`) and the second
copy for the second colour (`θ = π`). In both cases the ray is a positive multiple of `(g ω_i, 0)`.

(3) `xiRay_starVtx`: in the other copy the four cases of the sign and of the colour have `θ = π/N`
or `θ = π - π/N`. The ray is a positive multiple of `(cos(π/N) g ω_i, ± sin(π/N) g ω_i)`, with `+`
exactly if the sign and the colour agree.

(4) `sin_xiAngle_eq_zero_iff`: `0 ≤ θ ≤ π`, so `sin θ = 0` only for `θ = 0` (first copy, level `0`)
and `θ = π` (second copy, level `h + 1`), that is, for the roots of (2).

(5) `eq_baseVtx_of_onRay`: let the ray of a vertex of a facet be a positive multiple of `(g ω_i,
0)`. Then `sin θ = 0`, so (4) gives the root `-α_j` and the copy, and the vector is a multiple of a
translate of `ω_j`. The closed chamber meets each orbit once, so `j = i` and the factor is `1`. So
the vertex is that of (2). The theorem `xiStarRays` puts (2), (3) and (5) together.

FIDELITY. This is a support file. It states no printed result.
-/

namespace HXT96

open F1 F16

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

section Decoration

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

def IsFundamentalWeights [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) : Prop :=
  ∀ i j, CoxeterMatrix.geometricForm M (simpleRoot j) (ω i) = if j = i then 1 else 0

end Decoration

structure XiVtx (B : Type) where
  /-- `false` = the copy `X+`, `true` = the copy `X-`. -/
  half : Bool
  /-- The vertex of `CPF(W)`. -/
  vtx : CPFVtx B

@[instance_reducible]
noncomputable def XiVtx.linearOrder (B : Type) : LinearOrder (XiVtx B) :=
  IsWellOrder.linearOrder WellOrderingRel

attribute [local instance] XiVtx.linearOrder

section Xi

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

noncomputable def xiAngle [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : ℝ :=
  Real.pi * (((k v.vtx.root).val : ℝ) + (if v.half then 1 else 0)) / ((χ.order : ℝ) + 2)

noncomputable def xiRay [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (v : XiVtx B) : (B →₀ ℝ) × (B →₀ ℝ) :=
  (Real.cos (xiAngle χ k v) • v.vtx.pt, Real.sin (xiAngle χ k v) • v.vtx.pt)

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

open Classical in
noncomputable def xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Finset (Finset (XiVtx B)) :=
  ((F1.facets (cpf cs χ) ×ˢ F1.facets (cpf cs χ)).filter
      (fun p => ∀ v ∈ p.1, ∀ w ∈ p.2, mixedAdj cs χ ω k v w)).image
    fun p => p.1.image (XiVtx.mk false) ∪ p.2.image (XiVtx.mk true)

end Xi

section Witness

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

open Classical in
noncomputable def levIdx [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) : ℕ :=
  if h : ∃ i, i ≤ χ.order + 1 ∧ a ∈ lev χ i then Nat.find h else 0

/-- THE DECORATION: the level index read in `ℤ/2(h+2)`, i.e. `ζ(a) = exp(iπ levIdx(a)/(h+2))`
(`k(R^m(-α_i)) = 2m`, `k(R^m(α_j)) = 2m+1`; `k(α_i) = h` for `i` white, `k(-α_j) = h+1` for `j` black). -/
noncomputable def kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) (a : B →₀ ℝ) :
    ZMod (2 * (χ.order + 2)) :=
  (levIdx χ a : ZMod (2 * (χ.order + 2)))

end Witness

/-- `u` lies on the open ray through `v`: `u = t • v` with `t > 0`. -/
def OnRay {U : Type*} [AddCommGroup U] [Module ℝ U] (u v : U) : Prop :=
  ∃ t : ℝ, 0 < t ∧ u = t • v

section Star

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The vertex of node `i` in `starBase g` (`X+` for a white node, `X-` for a black one). -/
noncomputable def baseVtx [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (i : B) : XiVtx B :=
  ⟨χ.colour i, ⟨-simpleRoot i, CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i))⟩⟩

/-- The vertex of node `i` in `starFacet g e` outside `starBase g` (`X+` over `±α_i` for a black node, `X-` for a
white one; the sign is `e i`). -/
noncomputable def starVtx [Fintype B] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (g : W) (e : B → Bool) (i : B) : XiVtx B :=
  ⟨!χ.colour i, ⟨if e i then simpleRoot i else -simpleRoot i,
    CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (if e i then simpleRoot i else -simpleRoot i))⟩⟩

def XiStarRays [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (ω : B → B →₀ ℝ)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) : Prop :=
  ∀ g : W,
    (∀ i, OnRay (xiRay χ k (baseVtx cs χ g i))
      (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ))) ∧
    (∀ (e : B → Bool) (i : B), OnRay (xiRay χ k (starVtx cs χ g e i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        (if e i = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2))
          else -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) • CoxeterSystem.geometricRepresentation cs g (ω i))) ∧
    ∀ F ∈ xiFacets cs χ ω k, ∀ v ∈ F, ∀ i,
      OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ)) → v = baseVtx cs χ g i

end Star

section Aux

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- Helper: a vertex of a facet of `X = CPF(W)` lies over an almost positive root at a point `σ(u) x_a`. -/
theorem aux_vtx_of_mem_facets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {s : Finset (CPFVtx B)} (hs : s ∈ F1.facets (cpf cs χ)) {w : CPFVtx B} (hw : w ∈ s) :
    w.root ∈ aPos cs ∧ ∃ u : W, w.pt = CoxeterSystem.geometricRepresentation cs u (xv χ w.root) := by
  have hcpf : s ∈ cpf cs χ := (F1.Glue.mem_facets_iff.1 hs).1
  obtain ⟨f, hf, u, hu⟩ := (F16.CpfApi.mem_cpf_iff cs χ s).1 hcpf
  obtain ⟨a, ha, rfl⟩ := (hu w).1 hw
  exact ⟨((F16.CpfApi.mem_gammaC_iff χ f).1 hf).1 ha, u, rfl⟩

/-- Helper: level `0` is `-Π_w`. -/
theorem aux_lev_zero [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    lev χ 0 = {a | ∃ j, χ.colour j = false ∧ a = -simpleRoot j} := by
  simp [lev]

/-- Helper: level `1` is `Π_b`. -/
theorem aux_lev_one [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) :
    lev χ 1 = {a | ∃ j, χ.colour j = true ∧ a = simpleRoot j} := by
  simp [lev]

/-- Helper: `α_i ∈ Φ_{≥-1}` (level `1` or level `h`, inside `Φ_{≥-1}` by (L1)). -/
theorem aux_simple_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (i : B) : simpleRoot i ∈ aPos cs := by
  obtain ⟨hsub, -, -⟩ := F72.Rot.levelsL1_of cs hirr χ
  have htop := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  cases hc : χ.colour i
  · have hm : simpleRoot i ∈ lev χ χ.order := by rw [htop.1]; exact ⟨i, hc, rfl⟩
    exact hsub χ.order (by omega) hm
  · have hm : simpleRoot i ∈ lev χ 1 := by rw [aux_lev_one χ]; exact ⟨i, hc, rfl⟩
    exact hsub 1 (by omega) hm

/-- Helper: `-α_i ∈ Φ_{≥-1}`. -/
theorem aux_neg_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs :=
  (F16.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

/-- Helper: the value of `kDec` below `h + 2`. -/
theorem aux_val_kDec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : levIdx χ a ≤ χ.order + 1) : (kDec χ a).val = levIdx χ a := by
  unfold kDec
  exact ZMod.val_cast_of_lt (by omega)

/-- Helper: the angle of a vertex over an almost positive root. -/
theorem aux_xiAngle [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    {v : XiVtx B} (hv : v.vtx.root ∈ aPos cs) (hle : levIdx χ v.vtx.root ≤ χ.order + 1) :
    xiAngle χ k v = Real.pi * (((levIdx χ v.vtx.root : ℕ) : ℝ) + (if v.half then 1 else 0)) /
      ((χ.order : ℝ) + 2) := by
  unfold xiAngle
  rw [hDEC _ hv, aux_val_kDec χ hle]

/-- Helper: the ray of an explicit vertex with known level and angle. -/
theorem aux_xiRay_mk [Fintype B] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs)
    {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (H : Bool) {r y : B →₀ ℝ} (hr : r ∈ aPos cs) {p : ℕ} (hp : levIdx χ r = p) (hle : p ≤ χ.order + 1)
    {θ : ℝ} (hθ : Real.pi * ((p : ℝ) + (if H then 1 else 0)) / ((χ.order : ℝ) + 2) = θ) :
    xiRay χ k (⟨H, ⟨r, y⟩⟩ : XiVtx B) = (Real.cos θ • y, Real.sin θ • y) := by
  have hA : xiAngle χ k (⟨H, ⟨r, y⟩⟩ : XiVtx B) = θ := by
    unfold xiAngle
    rw [hDEC r hr, aux_val_kDec χ (a := r) (by omega), hp]
    exact hθ
  show (Real.cos (xiAngle χ k _) • y, Real.sin (xiAngle χ k _) • y) = _
  rw [hA]

/-- Helper angles. -/
theorem aux_ang_00 (n : ℕ) : Real.pi * (((0 : ℕ) : ℝ) + 0) / ((n : ℝ) + 2) = 0 := by
  simp

theorem aux_ang_01 (n : ℕ) : Real.pi * (((0 : ℕ) : ℝ) + 1) / ((n : ℝ) + 2) = Real.pi / ((n : ℝ) + 2) := by
  simp

theorem aux_ang_10 (n : ℕ) : Real.pi * (((1 : ℕ) : ℝ) + 0) / ((n : ℝ) + 2) = Real.pi / ((n : ℝ) + 2) := by
  simp

theorem aux_ang_h1 (n : ℕ) :
    Real.pi * ((n : ℝ) + 1) / ((n : ℝ) + 2) = Real.pi - Real.pi / ((n : ℝ) + 2) := by
  have hN : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hN]
  ring

theorem aux_ang_s0 (n : ℕ) :
    Real.pi * (((n + 1 : ℕ) : ℝ) + 0) / ((n : ℝ) + 2) = Real.pi - Real.pi / ((n : ℝ) + 2) := by
  have hN : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hN]
  push_cast
  ring

theorem aux_ang_s1 (n : ℕ) :
    Real.pi * (((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 2) = Real.pi := by
  have hN : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [div_eq_iff hN]
  push_cast
  ring

/-- Helper: `sin (π q / N) > 0` for `0 < q < N`. -/
theorem aux_sin_pos {q N : ℝ} (hq : 0 < q) (hqN : q < N) : 0 < Real.sin (Real.pi * q / N) := by
  have hN : 0 < N := hq.trans hqN
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos hq) hN
  · rw [div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left hqN Real.pi_pos

/-- Helper: `σ(c_e) ω_i`. -/
theorem aux_prod_weight [Fintype B] [DecidableEq B] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (i : B) (e : Bool) :
    CoxeterSystem.geometricRepresentation cs (χ.prod e) (ω i) =
      if χ.colour i = e then ω i - (2 : ℝ) • simpleRoot i else ω i := by
  by_cases h : χ.colour i = e
  · rw [if_pos h]
    exact F44.Orth.prod_weight_eq cs χ hω h
  · rw [if_neg h]
    exact F44.Orth.prod_weight_ne cs χ hω h

theorem aux_xv_black [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {j : B} (hj : χ.colour j = true) :
    xv χ (simpleRoot j) = (1 / 2 : ℝ) • ω j := by
  apply (F48.XApi.xv_eq_iff cs χ _ _).mpr
  rw [map_smul, F16.Glue.geometricRepresentation_mul_apply, aux_prod_weight cs χ hω j false,
    if_neg (by rw [hj]; decide), aux_prod_weight cs χ hω j true, if_pos hj]
  module

theorem aux_xv_neg_white [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) {i : B}
    (hi : χ.colour i = false) :
    xv χ (-simpleRoot i) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs (χ.prod false) (ω i) := by
  apply (F48.XApi.xv_eq_iff cs χ _ _).mpr
  rw [map_smul, F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod false),
    F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply,
    aux_prod_weight cs χ hω i true, if_neg (by rw [hi]; decide), aux_prod_weight cs χ hω i false,
    if_pos hi]
  module

/-- Helper: `σ(g t+) x_{α_j} = ½ σ(g) ω_j` for `j` black. -/
theorem aux_pt_black_pos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g : W) {j : B}
    (hj : χ.colour j = true) :
    CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (simpleRoot j)) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs g (ω j) := by
  rw [aux_xv_black cs χ hω hj, map_smul, F16.Glue.geometricRepresentation_mul_apply,
    aux_prod_weight cs χ hω j false, if_neg (by rw [hj]; decide)]

/-- Helper: `σ(g t+) x_{-α_j} = -½ σ(g) ω_j` for `j` black. -/
theorem aux_pt_black_neg [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g : W) {j : B}
    (hj : χ.colour j = true) :
    CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot j)) =
      (-(1 / 2 : ℝ)) • CoxeterSystem.geometricRepresentation cs g (ω j) := by
  rw [F48.XApi.xv_neg cs χ, map_neg, aux_pt_black_pos cs χ hω g hj, neg_smul]

/-- Helper: `σ(g t+) x_{-α_i} = ½ σ(g) ω_i` for `i` white (`t+ t+ = 1`). -/
theorem aux_pt_white_neg [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g : W) {i : B}
    (hi : χ.colour i = false) :
    CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i)) =
      (1 / 2 : ℝ) • CoxeterSystem.geometricRepresentation cs g (ω i) := by
  rw [aux_xv_neg_white cs χ hω hi, map_smul, F16.Glue.geometricRepresentation_mul_apply,
    ← F16.Glue.geometricRepresentation_mul_apply cs (χ.prod false) (χ.prod false),
    F44.Bridge.prod_mul_self, F16.Glue.geometricRepresentation_one_apply]

/-- Helper: `σ(g t+) x_{α_i} = -½ σ(g) ω_i` for `i` white. -/
theorem aux_pt_white_pos [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (g : W) {i : B}
    (hi : χ.colour i = false) :
    CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (simpleRoot i)) =
      (-(1 / 2 : ℝ)) • CoxeterSystem.geometricRepresentation cs g (ω i) := by
  have hx := F48.XApi.xv_neg cs χ (-simpleRoot i)
  rw [neg_neg] at hx
  rw [hx, map_neg, aux_pt_white_neg cs χ hω g hi, neg_smul]

/-- Helper: a ray `(a s y, b s y)` on the real ray of `y`. -/
theorem aux_onRay_real {y : B →₀ ℝ} {a b s t : ℝ} (ht : 0 < t) (h1 : a * s = t) (h2 : b * s = 0) :
    OnRay (a • s • y, b • s • y) (y, (0 : B →₀ ℝ)) :=
  ⟨t, ht, by simp only [Prod.smul_mk, smul_smul, h1, h2, zero_smul, smul_zero]⟩

/-- Helper: a ray `(a s y, b s y)` on the ray of `(c y, d y)`. -/
theorem aux_onRay_mk {y : B →₀ ℝ} {a b c d s t : ℝ} (ht : 0 < t) (h1 : a * s = t * c)
    (h2 : b * s = t * d) : OnRay (a • s • y, b • s • y) (c • y, d • y) :=
  ⟨t, ht, by simp only [Prod.smul_mk, smul_smul, h1, h2]⟩

/-- Helper: `σ(g) ω_i ≠ 0`. -/
theorem aux_rep_ne_zero [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) (g : W) (i : B) :
    CoxeterSystem.geometricRepresentation cs g (ω i) ≠ 0 := by
  unfold IsFundamentalWeights at hω
  intro h0
  have h2 : ω i = 0 := by
    have h3 := congrArg (fun z => CoxeterSystem.geometricRepresentation cs g⁻¹ z) h0
    simp only [F16.Glue.geometricRepresentation_inv_apply_apply, map_zero] at h3
    exact h3
  have h1 := hω i i
  rw [h2, map_zero, if_pos rfl] at h1
  exact zero_ne_one h1

/-- Helper: from `s σ(w) x = t σ(g) y`, `σ(g⁻¹ w) x = (t / s) y`. -/
theorem aux_rescale (cs : CoxeterSystem M W) {g w : W} {x y : B →₀ ℝ} {s t : ℝ} (hs : s ≠ 0)
    (h : s • CoxeterSystem.geometricRepresentation cs w x =
      t • CoxeterSystem.geometricRepresentation cs g y) :
    CoxeterSystem.geometricRepresentation cs (g⁻¹ * w) x = (t / s) • y := by
  have h2 := congrArg (fun z => s⁻¹ • CoxeterSystem.geometricRepresentation cs g⁻¹ z) h
  simp only [map_smul, F16.Glue.geometricRepresentation_inv_apply_apply, smul_smul,
    inv_mul_cancel₀ hs, one_smul] at h2
  rw [F16.Glue.geometricRepresentation_mul_apply, h2, div_eq_inv_mul]

/-- Helper (the closed chamber meets each orbit once): `σ(w) ω_j = c ω_i` with `c > 0` forces `j = i`, `c = 1`. -/
theorem aux_weight_eq [Finite W] [DecidableEq B] (cs : CoxeterSystem M W) {ω : B → B →₀ ℝ}
    (hω : IsFundamentalWeights M ω) {w : W} {i j : B} {c : ℝ} (hc : 0 < c)
    (h : CoxeterSystem.geometricRepresentation cs w (ω j) = c • ω i) : j = i ∧ c = 1 := by
  unfold IsFundamentalWeights at hω
  have hx : ∀ l : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l) (ω j) := by
    intro l
    rw [hω j l]
    split_ifs <;> norm_num
  have hwx : ∀ l : B, 0 ≤ CoxeterMatrix.geometricForm M (simpleRoot l)
      (CoxeterSystem.geometricRepresentation cs w (ω j)) := by
    intro l
    rw [h, map_smul, hω i l, smul_eq_mul]
    split_ifs <;> simp [hc.le]
  have heq : CoxeterSystem.geometricRepresentation cs w (ω j) = ω j :=
    F9.Glue.eq_of_mem_closedChamber cs hx hwx
  rw [heq] at h
  have h1 := hω j j
  rw [h, map_smul, hω i j, if_pos rfl, smul_eq_mul] at h1
  by_cases hji : j = i
  · rw [if_pos hji, mul_one] at h1
    exact ⟨hji, h1⟩
  · rw [if_neg hji, mul_zero] at h1
    exact absurd h1 zero_ne_one

end Aux

section Theorems

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

theorem vtx_of_mem_xiFacets [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) {F : Finset (XiVtx B)}
    (hF : F ∈ xiFacets cs χ ω k) {v : XiVtx B} (hv : v ∈ F) :
    v.vtx.root ∈ aPos cs ∧
      ∃ u : W, v.vtx.pt = CoxeterSystem.geometricRepresentation cs u (xv χ v.vtx.root) := by
  unfold xiFacets at hF
  rw [Finset.mem_image] at hF
  obtain ⟨⟨s1, s2⟩, hp, rfl⟩ := hF
  simp only [Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨hs1, hs2⟩, -⟩ := hp
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
  rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
  · exact aux_vtx_of_mem_facets cs χ hs1 hw
  · exact aux_vtx_of_mem_facets cs χ hs2 hw

theorem levIdx_simpleRoot [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p) (i : B) :
    (χ.colour i = false → levIdx χ (-simpleRoot i) = 0 ∧ levIdx χ (simpleRoot i) = χ.order) ∧
      (χ.colour i = true → levIdx χ (simpleRoot i) = 1 ∧ levIdx χ (-simpleRoot i) = χ.order + 1) := by
  have htop := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  refine ⟨fun hi => ⟨hEQ (by omega) ?_, hEQ (by omega) ?_⟩, fun hi => ⟨hEQ (by omega) ?_, hEQ le_rfl ?_⟩⟩
  · rw [aux_lev_zero χ]
    exact ⟨i, hi, rfl⟩
  · rw [htop.1]
    exact ⟨i, hi, rfl⟩
  · rw [aux_lev_one χ]
    exact ⟨i, hi, rfl⟩
  · rw [htop.2]
    exact ⟨i, hi, rfl⟩

theorem sin_xiAngle_eq_zero_iff [Fintype B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2)))
    (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    (v : XiVtx B) (hv : v.vtx.root ∈ aPos cs) :
    Real.sin (xiAngle χ k v) = 0 ↔
      (v.half = false ∧ ∃ i, χ.colour i = false ∧ v.vtx.root = -simpleRoot i) ∨
        (v.half = true ∧ ∃ j, χ.colour j = true ∧ v.vtx.root = -simpleRoot j) := by
  have htop := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hirr χ)
  obtain ⟨hle, hlev⟩ := hSPEC hv
  have hA := aux_xiAngle χ hDEC hv hle
  generalize hp : levIdx χ v.vtx.root = p at hA hle hlev
  rw [hA]
  have hple : (p : ℝ) ≤ (χ.order : ℝ) + 1 := by exact_mod_cast hle
  cases hh : v.half
  · rw [if_neg Bool.false_ne_true, add_zero]
    constructor
    · intro hsin
      left
      refine ⟨rfl, ?_⟩
      rcases Nat.eq_zero_or_pos p with h0 | hpos
      · rw [h0, aux_lev_zero χ] at hlev
        exact hlev
      · exfalso
        have hq : (0 : ℝ) < p := by exact_mod_cast hpos
        have hs := aux_sin_pos (N := (χ.order : ℝ) + 2) hq (by linarith)
        linarith
    · rintro (⟨-, i, hi, hr⟩ | ⟨h, -⟩)
      · have h0 : p = 0 := by
          rw [← hp, hr]
          exact ((levIdx_simpleRoot cs hirr χ hEQ i).1 hi).1
        rw [h0]
        simp
      · exact absurd h Bool.false_ne_true
  · rw [if_pos rfl]
    constructor
    · intro hsin
      right
      refine ⟨rfl, ?_⟩
      rcases Nat.lt_or_ge p (χ.order + 1) with hlt | hge
      · exfalso
        have hlt' : (p : ℝ) < (χ.order : ℝ) + 1 := by exact_mod_cast hlt
        have hq : (0 : ℝ) < (p : ℝ) + 1 := by positivity
        have hs := aux_sin_pos (N := (χ.order : ℝ) + 2) hq (by linarith)
        linarith
      · have h1 : p = χ.order + 1 := by omega
        rw [h1, htop.2] at hlev
        exact hlev
    · rintro (⟨h, -⟩ | ⟨-, j, hj, hr⟩)
      · exact absurd h (by decide)
      · have h1 : p = χ.order + 1 := by
          rw [← hp, hr]
          exact ((levIdx_simpleRoot cs hirr χ hEQ j).2 hj).2
        rw [h1, aux_ang_s1]
        exact Real.sin_pi

theorem xiRay_baseVtx [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p) (g : W) (i : B) :
    OnRay (xiRay χ k (baseVtx cs χ g i))
      (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ)) := by
  have hneg := aux_neg_mem_aPos cs i
  obtain ⟨hw, hb⟩ := levIdx_simpleRoot cs hirr χ hEQ i
  unfold baseVtx
  cases hc : χ.colour i
  · rw [aux_xiRay_mk χ hDEC false hneg (hw hc).1 (by omega) (θ := 0)
      (by rw [if_neg Bool.false_ne_true]; exact aux_ang_00 _), aux_pt_white_neg cs χ hω g hc]
    exact aux_onRay_real (t := 1 / 2) (by norm_num) (by simp) (by simp)
  · rw [aux_xiRay_mk χ hDEC true hneg (hb hc).2 le_rfl (θ := Real.pi)
      (by rw [if_pos rfl]; exact aux_ang_s1 _), aux_pt_black_neg cs χ hω g hc]
    exact aux_onRay_real (t := 1 / 2) (by norm_num) (by simp) (by simp)

theorem xiRay_starVtx [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p) (g : W) (e : B → Bool)
    (i : B) :
    OnRay (xiRay χ k (starVtx cs χ g e i))
      (Real.cos (Real.pi / ((χ.order : ℝ) + 2)) • CoxeterSystem.geometricRepresentation cs g (ω i),
        (if e i = χ.colour i then Real.sin (Real.pi / ((χ.order : ℝ) + 2))
          else -Real.sin (Real.pi / ((χ.order : ℝ) + 2))) • CoxeterSystem.geometricRepresentation cs g (ω i)) := by
  have hneg := aux_neg_mem_aPos cs i
  have hpos := aux_simple_mem_aPos cs hirr χ i
  obtain ⟨hw, hb⟩ := levIdx_simpleRoot cs hirr χ hEQ i
  cases he : e i <;> cases hc : χ.colour i
  ·
    have hs : starVtx cs χ g e i = ⟨true, ⟨-simpleRoot i,
        CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i))⟩⟩ := by
      (unfold starVtx; rw [he, hc]) <;> rfl
    rw [hs, aux_xiRay_mk χ hDEC true hneg (hw hc).1 (by omega) (θ := Real.pi / ((χ.order : ℝ) + 2))
      (by rw [if_pos rfl]; exact aux_ang_01 _), aux_pt_white_neg cs χ hω g hc]
    refine aux_onRay_mk (t := 1 / 2) (by norm_num) (by ring) ?_
    rw [if_pos rfl]
    ring
  ·
    have hs : starVtx cs χ g e i = ⟨false, ⟨-simpleRoot i,
        CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (-simpleRoot i))⟩⟩ := by
      (unfold starVtx; rw [he, hc]) <;> rfl
    rw [hs, aux_xiRay_mk χ hDEC false hneg (hb hc).2 le_rfl
      (θ := Real.pi - Real.pi / ((χ.order : ℝ) + 2))
      (by rw [if_neg Bool.false_ne_true]; exact aux_ang_s0 _), aux_pt_black_neg cs χ hω g hc]
    refine aux_onRay_mk (t := 1 / 2) (by norm_num) (by rw [Real.cos_pi_sub]; ring) ?_
    rw [if_neg Bool.false_ne_true, Real.sin_pi_sub]
    ring
  ·
    have hs : starVtx cs χ g e i = ⟨true, ⟨simpleRoot i,
        CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (simpleRoot i))⟩⟩ := by
      (unfold starVtx; rw [he, hc]) <;> rfl
    rw [hs, aux_xiRay_mk χ hDEC true hpos (hw hc).2 (by omega)
      (θ := Real.pi - Real.pi / ((χ.order : ℝ) + 2))
      (by rw [if_pos rfl]; exact aux_ang_h1 _), aux_pt_white_pos cs χ hω g hc]
    refine aux_onRay_mk (t := 1 / 2) (by norm_num) (by rw [Real.cos_pi_sub]; ring) ?_
    rw [if_neg (show ¬ (true = false) by decide), Real.sin_pi_sub]
    ring
  ·
    have hs : starVtx cs χ g e i = ⟨false, ⟨simpleRoot i,
        CoxeterSystem.geometricRepresentation cs (g * χ.prod false) (xv χ (simpleRoot i))⟩⟩ := by
      (unfold starVtx; rw [he, hc]) <;> rfl
    rw [hs, aux_xiRay_mk χ hDEC false hpos (hb hc).1 (by omega) (θ := Real.pi / ((χ.order : ℝ) + 2))
      (by rw [if_neg Bool.false_ne_true]; exact aux_ang_10 _), aux_pt_black_pos cs χ hω g hc]
    refine aux_onRay_mk (t := 1 / 2) (by norm_num) (by ring) ?_
    rw [if_pos rfl]
    ring

theorem eq_baseVtx_of_onRay [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W)
    (hirr : IsIrreducible M) (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p)
    {F : Finset (XiVtx B)} (hF : F ∈ xiFacets cs χ ω k) {v : XiVtx B} (hv : v ∈ F) (g : W) (i : B)
    (hray : OnRay (xiRay χ k v) (CoxeterSystem.geometricRepresentation cs g (ω i), (0 : B →₀ ℝ))) :
    v = baseVtx cs χ g i := by
  obtain ⟨hva, u, hu⟩ := vtx_of_mem_xiFacets cs χ ω k hF hv
  obtain ⟨t, ht, hteq⟩ := hray
  unfold xiRay at hteq
  rw [Prod.smul_mk, smul_zero, Prod.mk.injEq] at hteq
  obtain ⟨hcos, hsin⟩ := hteq
  have hy := aux_rep_ne_zero cs hω g i
  have hpt0 : v.vtx.pt ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hcos
    exact hy ((smul_eq_zero.1 hcos.symm).resolve_left ht.ne')
  have hs : Real.sin (xiAngle χ k v) = 0 := (smul_eq_zero.1 hsin).resolve_right hpt0
  have he1 : v = ⟨v.half, ⟨v.vtx.root, v.vtx.pt⟩⟩ := rfl
  rcases (sin_xiAngle_eq_zero_iff cs hirr χ k hDEC hSPEC hEQ v hva).1 hs with
    ⟨hh, j, hj, hr⟩ | ⟨hh, j, hj, hr⟩
  ·
    have hl : levIdx χ v.vtx.root = 0 := by
      rw [hr]
      exact ((levIdx_simpleRoot cs hirr χ hEQ j).1 hj).1
    have hθ : xiAngle χ k v = 0 := by
      rw [aux_xiAngle χ hDEC hva (by omega), hl, hh, if_neg Bool.false_ne_true]
      exact aux_ang_00 _
    rw [hθ, Real.cos_zero, one_smul] at hcos
    have hc2 := hcos
    rw [hu, hr, aux_xv_neg_white cs χ hω hj, map_smul,
      ← F16.Glue.geometricRepresentation_mul_apply] at hc2
    have hw := aux_rescale cs (show (1 / 2 : ℝ) ≠ 0 by norm_num) hc2
    obtain ⟨hji, h1⟩ := aux_weight_eq cs hω (div_pos ht (by norm_num)) hw
    rw [div_eq_one_iff_eq (show (1 / 2 : ℝ) ≠ 0 by norm_num)] at h1
    subst hji
    rw [he1, hh, hr, hcos, h1]
    unfold baseVtx
    rw [hj, aux_pt_white_neg cs χ hω g hj]
  ·
    have hl : levIdx χ v.vtx.root = χ.order + 1 := by
      rw [hr]
      exact ((levIdx_simpleRoot cs hirr χ hEQ j).2 hj).2
    have hθ : xiAngle χ k v = Real.pi := by
      rw [aux_xiAngle χ hDEC hva (by omega), hl, hh, if_pos rfl]
      exact aux_ang_s1 _
    rw [hθ, Real.cos_pi, neg_one_smul] at hcos
    have hc2 := hcos
    rw [hu, hr, F48.XApi.xv_neg cs χ, aux_xv_black cs χ hω hj, map_neg, map_smul, neg_neg] at hc2
    have hw := aux_rescale cs (show (1 / 2 : ℝ) ≠ 0 by norm_num) hc2
    obtain ⟨hji, h1⟩ := aux_weight_eq cs hω (div_pos ht (by norm_num)) hw
    rw [div_eq_one_iff_eq (show (1 / 2 : ℝ) ≠ 0 by norm_num)] at h1
    have hpt : v.vtx.pt = (-t) • CoxeterSystem.geometricRepresentation cs g (ω i) := by
      rw [neg_smul, ← hcos, neg_neg]
    subst hji
    rw [he1, hh, hr, hpt, h1]
    unfold baseVtx
    rw [hj, aux_pt_black_neg cs χ hω g hj]

theorem xiStarRays [Fintype B] [DecidableEq B] [Finite W] (cs : CoxeterSystem M W) (hirr : IsIrreducible M)
    (χ : Bicolouring cs) {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω)
    (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (hDEC : ∀ a ∈ aPos cs, k a = kDec χ a)
    (hSPEC : ∀ {a : B →₀ ℝ}, a ∈ aPos cs → levIdx χ a ≤ χ.order + 1 ∧ a ∈ lev χ (levIdx χ a))
    (hEQ : ∀ {a : B →₀ ℝ} {p : ℕ}, p ≤ χ.order + 1 → a ∈ lev χ p → levIdx χ a = p) :
    XiStarRays cs χ ω k := by
  intro g
  exact ⟨fun i => xiRay_baseVtx cs hirr χ hω k hDEC hEQ g i,
    fun e i => xiRay_starVtx cs hirr χ hω k hDEC hEQ g e i,
    fun F hF v hv i hray => eq_baseVtx_of_onRay cs hirr χ hω k hDEC hSPEC hEQ hF hv g i hray⟩

end Theorems

end HXT96
