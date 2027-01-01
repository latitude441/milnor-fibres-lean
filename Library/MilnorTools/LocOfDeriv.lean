/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.OpenSumCongr
public import Library.MilnorTools.TransUnique
public import Library.MilnorTools.ImageCones
public import Library.MilnorTools.DetNeZero
public import Library.MilnorTools.SparseWindow

@[expose] public section

/-!
# The half shift of the cluster stability space and its flow

HAND PROOF of `unitProof_CLHALF`. `W` is finite and irreducible with any two-colouring, and `h` is its Coxeter number. On the tropical points put `(Tφ)(b) = φ(b⁺)`, and on pairs put `J(x, y) = (T y, x)`.
1. In the coordinates of the real form `J` is the multiplication by `e^(-iπ/(h+2))` (`zeta_pt`, `half_shift`), and it maps the cluster stability space `S` to itself. So `J^n = 1` if and only if `e^(iπn/(h+2))` acts as an element of `W`. The order of `J` is `h+2` if `-1 ∈ W`, and `2(h+2)` if not (`J_order`).
2. In the first chart `T` is an explicit piecewise linear map (`q_That`, `col_O`, by cases on the colours and the roots). In a cluster that contains the support of `φ` the coordinates of `Tφ` are `-φ(a)` (`q_T`).
3. The change from the chart `A` to the chart `D` is linear, with the matrix `G(A, D)⁻¹`, on the cone of the vectors `G y - v` with `y, v ≥ 0`. The proof follows a segment through the charts (`path`, `linear_piece`).
4. `S` is the union of open sets with complex charts, formed from the coordinates of `x` and the opposite coordinates of `y`. The changes of charts are locally real linear maps of the complex coordinates (`face`, `cocycle`, `trans_real`). So multiplication by a complex number is defined locally.
5. The curve `e^(iθ)(q_A(x) + i q_A(y))`, `0 ≤ θ ≤ π/2`, stays in `S` and is an integral curve of the Euler field (`cur_S`, `cur_loc`). At `θ = π/2` it is at `J(x, y)` (`cur_quarter`). Quarter turns glue (`loc_glue`). With the real scaling they give an action of `ℂ` (`flow_exists`).
6. (`loc_of_deriv`) A continuous curve whose derivative in each chart is `λ` times the point is locally an exponential curve. So integral curves are unique (`loc_uniq`), and there is only one such flow (`flow_unique`). The time `πi/2` of the flow is `J`, and the time `πi` is `T × T`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

namespace CLHALF

/-- `act` is the flow of the Euler field `E = ∑ w_a ∂/∂w_a` on the space `S`, that has the charts `w a : U a → V`: an action of the group `ℂ`, continuous in both
variables, and in each chart the complex derivative of `s ↦ w(act s p)` is `w(act s p)`. -/
structure IsFlow {Z ι V : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V] (U : ι → Set Z) (w : ι → Z → V) (S : Set Z) (act : ℂ → S → S) : Prop where
  zero : ∀ p, act 0 p = p
  add : ∀ s t p, act (s + t) p = act s (act t p)
  cont : Continuous fun z : ℂ × S => act z.1 z.2
  deriv : ∀ a s p, (act s p).1 ∈ U a → HasDerivAt (fun s' => w a (act s' p).1) (w a (act s p).1) s

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section Defs

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- The label `b⁺`: the label `b` moved by `(t, i) ↦ (t + 2, i)`. -/
noncomputable def up (χ : Bicolouring cs) (b : Lbl cs) : Lbl cs := ⟨Rphi χ b.1, (F47.Shared.rphi_bijOn cs χ).mapsTo b.2⟩

/-- The shift `T` of the tropical points: `(T φ)(b⁻) = φ(b)`, that is `(T φ)(b) = φ(b⁺)`. -/
noncomputable def Tf (χ : Bicolouring cs) (φ : Lbl cs → ℝ) : Lbl cs → ℝ := fun b => φ (up χ b)

noncomputable def q (χ : Bicolouring cs) (c : B → B →₀ ℝ) (φ : Lbl cs → ℝ) : B → ℝ := qC (GG cs χ c) φ

/-- The cluster stability space `S` in the space `X × X`: some cluster has all its coordinates `q_c(x)_i + i q_c(y)_i` in the half-plane `{z ≠ 0, 0 ≤ arg z < π}`. -/
def CS (χ : Bicolouring cs) : Set (TT χ × TT χ) :=
  {z | ∃ c : B → B →₀ ℝ, Lists χ c ∧ ∀ i, ((q χ c z.1.1 i : ℂ) + (q χ c z.2.1 i : ℂ) * Complex.I) ∈ Hhalf}

/-- Multiplication by `e^(iθ)` on `V_ℂ`. -/
noncomputable def zc (cs : CoxeterSystem M W) (θ : ℝ) (e : VC cs) : VC cs := toVC cs (ROTCM.rotL B θ ((toVC cs).symm e))

/-- The label number `i` of the cluster with the list `c`. -/
def lab {χ : Bicolouring cs} {c : B → B →₀ ℝ} (hc : Lists χ c) (i : B) : Lbl cs := ⟨c i, mem_ap cs χ hc i⟩

/-- The names of the charts: a cluster `C` with a list `c`, and a set `β` of positions (the subset `{c i : i ∈ β}` of `C`). -/
abbrev Idx (χ : Bicolouring cs) : Type := {c : B → B →₀ ℝ // Lists χ c} × Finset B

/-- The open set `U(C, B)`: `B ⊆ supp y`, and `q_C(x)_a > 0` for all `a ∈ C - B`. -/
def Ut (χ : Bicolouring cs) (α : Idx χ) : Set (TT χ × TT χ) :=
  {z | (∀ i ∈ α.2, 0 < z.2.1 (lab α.1.2 i)) ∧ ∀ i, i ∉ α.2 → 0 < q χ α.1.1 z.1.1 i}

/-- The vector `u + i v`. -/
noncomputable def cx (u v : B → ℝ) : B → ℂ := fun i => (u i : ℂ) + (v i : ℂ) * Complex.I

/-- The chart `w_C(x, y) = q_C(x) + i q̄_C(y)`; `q̄_C` is the chart of `C` for the opposite colouring. -/
noncomputable def wm (χ : Bicolouring cs) (α : Idx χ) (z : TT χ × TT χ) : B → ℂ := cx (q χ α.1.1 z.1.1) (q (QGFan.op χ) α.1.1 z.2.1)

/-- The matrix `G(A, C)`: column `j` is the vector of the coordinates of the label `c j` at the cluster `A`. -/
noncomputable def Gm (cs : CoxeterSystem M W) (χ : Bicolouring cs) (a c : B → B →₀ ℝ) : Matrix B B ℝ := Matrix.of fun i j => col cs χ a (c j) i

/-- The first half of the shift in the first chart, read at the white positions: `-u_i + ∑_j v₀(i, j) max(0, -u_j)`. -/
noncomputable def ThatW (χ : Bicolouring cs) (u : B → ℝ) : B → ℝ := fun i => -u i + ∑ j, v0 χ i j * max 0 (-u j)

/-- The shift in the chart of the first cluster: `T̂(u)_i = -u_i + ∑_j v₀(i, j) max(0, -u_j)` for `i` white (`false`) and
`T̂(u)_j = -u_j + ∑_i v₀(j, i) max(0, T̂(u)_i)` for `j` black (`true`). -/
noncomputable def That (χ : Bicolouring cs) (u : B → ℝ) : B → ℝ := fun i =>
  if χ.colour i = false then ThatW χ u i else -u i + ∑ j, v0 χ i j * max 0 (ThatW χ u j)

/-- Complex conjugation of `V_ℂ`. -/
noncomputable def cj (cs : CoxeterSystem M W) (e : VC cs) : VC cs := toVC cs (((toVC cs).symm e).1, -((toVC cs).symm e).2)

end Defs

def UNIT_CLHALF : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → ∀ χ : Bicolouring cs,
    ∃ (T : TT χ ≃ₜ TT χ) (J : (TT χ × TT χ) ≃ₜ (TT χ × TT χ)), (∀ φ b, (T φ).1 b = φ.1 (up χ b)) ∧ (∀ x y, J (x, y) = (T y, x)) ∧ (CS χ).Nonempty ∧
    (∀ c : B → B →₀ ℝ, Lists χ c → IsG χ c (GG cs χ c) ∧ (∀ G, IsG χ c G → G = GG cs χ c) ∧ IsG (QGFan.op χ) c (GG cs (QGFan.op χ) c)) ∧
    (∀ φ, q χ O (T φ).1 = That χ (q χ O φ.1)) ∧
    (∀ ω, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ p, IsForget cs χ k p →
      (∀ e, p (zc cs (-(Real.pi / ((χ.order : ℝ) + 2))) e) = (That χ (p e).2, (p e).1)) ∧
      (∃ P : VC cs → TT χ × TT χ, ∀ e, p e = (q χ O (P e).1.1, q χ O (P e).2.1)) ∧
      ∀ P : VC cs → TT χ × TT χ, (∀ e, p e = (q χ O (P e).1.1, q χ O (P e).2.1)) → ∀ e, P (zc cs (-(Real.pi / ((χ.order : ℝ) + 2))) e) = J (P e)) ∧
    ((∀ z, z ∈ CS χ ↔ J z ∈ CS χ) ∧ (∀ n : ℕ, (J.toEquiv ^ n : Equiv.Perm (TT χ × TT χ)) = 1 ↔ ∃ g : W, ∀ e : VC cs, g • e = zc cs (n * (Real.pi / ((χ.order : ℝ) + 2))) e) ∧
      ((∃ g : W, ∀ v, F16.CoxeterSystem.geometricRepresentation cs g v = -v) → orderOf (J.toEquiv : Equiv.Perm (TT χ × TT χ)) = χ.order + 2) ∧
      ((¬∃ g : W, ∀ v, F16.CoxeterSystem.geometricRepresentation cs g v = -v) → orderOf (J.toEquiv : Equiv.Perm (TT χ × TT χ)) = 2 * (χ.order + 2))) ∧
    (∀ (c : B → B →₀ ℝ) (hc : Lists χ c), (∀ (b : Lbl cs) (j : B), up χ b = lab hc j → ∀ i, col cs χ c b.1 i = if i = j then -1 else 0) ∧
      ∀ φ : TT χ, φ.1 ∈ TTD χ c → ∀ i, q χ c (T φ).1 i = -φ.1 (lab hc i)) ∧
    (∀ a d : B → B →₀ ℝ, Lists χ a → Lists χ d → IsUnit (Gm cs χ a d) ∧
      ∀ (φ : TT χ) (y v : B → ℝ), (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ v i) → q χ a φ.1 = (Gm cs χ a d).mulVec y - v → (Gm cs χ a d).mulVec (q χ d φ.1) = q χ a φ.1) ∧
    ((∀ x y : TT χ, (x, y) ∈ CS χ ↔ (q χ O x.1, q χ O y.1) ∈ CLCHART.S (v0 χ)) ∧ CS χ = ⋃ α, Ut χ α ∧ (∀ α, IsOpen (Ut χ α) ∧ IsHomeomorph (wm χ α)) ∧
      (∀ (α : Idx χ), ∀ z ∈ Ut χ α, ∀ d : B → B →₀ ℝ, Lists χ d → z.2.1 ∈ TTD χ d →
        cx (q χ d z.1.1) (q χ d z.2.1) = ((Gm cs χ d α.1.1).map ((↑) : ℝ → ℂ)).mulVec (wm χ α z)) ∧
      ∀ (α α' : Idx χ) (z : TT χ × TT χ), z ∈ Ut χ α → z ∈ Ut χ α' →
        ∃ N : Matrix B B ℝ, IsUnit N ∧ ∀ᶠ z' in nhds z, wm χ α z' = (N.map ((↑) : ℝ → ℂ)).mulVec (wm χ α' z')) ∧
    ∃ act : ℂ → CS χ → CS χ,
      IsFlow (Ut χ) (wm χ) (CS χ) act ∧ (∀ act', IsFlow (Ut χ) (wm χ) (CS χ) act' → act' = act) ∧
      (∀ s α α' (z : CS χ), z.1 ∈ Ut χ α → (act s z).1 ∈ Ut χ α' → ∃ L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ), ∀ᶠ z' in nhds z, wm χ α' (act s z').1 = L (wm χ α z'.1)) ∧
      (∀ (z : CS χ) (a : B → B →₀ ℝ), Lists χ a → (∀ i, ((q χ a z.1.1.1 i : ℂ) + (q χ a z.1.2.1 i : ℂ) * Complex.I) ∈ Hhalf) → ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        cx (q χ a (act ((θ : ℂ) * Complex.I) z).1.1.1) (q χ a (act ((θ : ℂ) * Complex.I) z).1.2.1) = Complex.exp ((θ : ℂ) * Complex.I) • cx (q χ a z.1.1.1) (q χ a z.1.2.1)) ∧
      (∀ z : CS χ, (act ((Real.pi : ℂ) / 2 * Complex.I) z).1 = (T z.1.2, z.1.1)) ∧ (∀ z : CS χ, (act ((Real.pi : ℂ) * Complex.I) z).1 = (T z.1.1, T z.1.2)) ∧
      ∀ ω, IsFundamentalWeights M ω → ∀ k, IsDecoration cs χ k → ∀ p, IsForget cs χ k p → ∀ P : VC cs → TT χ × TT χ, (∀ e, p e = (q χ O (P e).1.1, q χ O (P e).2.1)) →
        (∀ e, P e ∈ CS χ ↔ e ∈ Reg cs) ∧
        (∀ e (h : P e ∈ CS χ), P (zc cs (-(Real.pi / ((χ.order : ℝ) + 2))) e) = (act ((Real.pi : ℂ) / 2 * Complex.I) ⟨P e, h⟩).1) ∧
        ∀ e (h : P (cj cs e) ∈ CS χ), P (cj cs (zc cs (Real.pi / ((χ.order : ℝ) + 2)) e)) = (act ((Real.pi : ℂ) / 2 * Complex.I) ⟨P (cj cs e), h⟩).1

end CLHALF

namespace CLHALF

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section Shift0

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the function on the labels of a formal combination of labels -/
noncomputable def toT (cs : CoxeterSystem M W) (ψ : (B →₀ ℝ) →₀ ℝ) : Lbl cs → ℝ := fun b => ψ b.1

end Shift0

section Shift

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem up_inj : Function.Injective (up χ) := fun b b' h =>
  Subtype.ext ((F47.Shared.rphi_bijOn cs χ).injOn b.2 b'.2 (congrArg Subtype.val h))

theorem up_bij : Function.Bijective (up χ) := Finite.injective_iff_bijective.1 (up_inj cs χ)

include hM in
theorem Tf_iff (φ : Lbl cs → ℝ) : Tf χ φ ∈ TT χ ↔ φ ∈ TT χ := by
  constructor
  · intro h
    refine ⟨fun b => ?_, fun b b' hb hb' hne => ?_⟩
    · obtain ⟨c, rfl⟩ := (up_bij cs χ).2 b; exact h.1 c
    · obtain ⟨c, rfl⟩ := (up_bij cs χ).2 b
      obtain ⟨c', rfl⟩ := (up_bij cs χ).2 b'
      have hcc : c ≠ c' := fun e => hne (by rw [e])
      exact (F44.Bridge.compat_rphi cs hM χ c.2 c'.2 fun e => hcc (Subtype.ext e)).2 (h.2 c c' hb hb' hcc)
  · intro h
    refine ⟨fun b => h.1 _, fun b b' hb hb' hne => ?_⟩
    exact (F44.Bridge.compat_rphi cs hM χ b.2 b'.2 fun e => hne (Subtype.ext e)).1 (h.2 (up χ b) (up χ b') hb hb' fun e => hne (up_inj cs χ e))

theorem cont_at (b : Lbl cs) : Continuous fun φ : TT χ => φ.1 b := (continuous_apply b).comp continuous_subtype_val

/-- the shift as a homeomorphism of the tropical space -/
noncomputable def TH : TT χ ≃ₜ TT χ where
  toFun φ := ⟨Tf χ φ.1, (Tf_iff cs χ hM _).2 φ.2⟩
  invFun φ := ⟨fun b => φ.1 ((Equiv.ofBijective _ (up_bij cs χ)).symm b), (Tf_iff cs χ hM _).1 (by
    have : Tf χ (fun b => φ.1 ((Equiv.ofBijective _ (up_bij cs χ)).symm b)) = φ.1 := funext fun b => congrArg φ.1 ((Equiv.ofBijective _ (up_bij cs χ)).symm_apply_apply b)
    rw [this]; exact φ.2)⟩
  left_inv φ := Subtype.ext (funext fun b => congrArg φ.1 ((Equiv.ofBijective _ (up_bij cs χ)).apply_symm_apply b))
  right_inv φ := Subtype.ext (funext fun b => congrArg φ.1 ((Equiv.ofBijective _ (up_bij cs χ)).symm_apply_apply b))
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun b => cont_at cs χ (up χ b)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun b => cont_at cs χ ((Equiv.ofBijective _ (up_bij cs χ)).symm b)) _

/-- the half shift `J(x, y) = (T y, x)` -/
noncomputable def JH : (TT χ × TT χ) ≃ₜ (TT χ × TT χ) := (Homeomorph.prodComm _ _).trans ((TH cs χ hM).prodCongr (Homeomorph.refl _))

theorem JH_apply (z : TT χ × TT χ) : JH cs χ hM z = (⟨Tf χ z.2.1, (Tf_iff cs χ hM _).2 z.2.2⟩, z.1) := rfl

include hM in
theorem col_pre {a : B → B →₀ ℝ} (ha : Lists χ a) {b : B →₀ ℝ} (hb : b ∈ aPos cs) {j : B} (h : Rphi χ b = a j) (i : B) : col cs χ a b i = if i = j then -1 else 0 := by
  refine (congrFun (col_unique cs χ hM ha (g := fun i => if i = j then -1 else 0) ?_) i).symm
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← h, (FANDET.lift_R cs χ hM hb).1]; simp

include hM in
/-- LEMMA B: the coordinates of `T φ` at a cluster that contains the support of `φ` are the numbers `-φ(a)`. -/
theorem q_T {a : B → B →₀ ℝ} (ha : Lists χ a) {φ : Lbl cs → ℝ} (hφ : ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, a j = b.1) (i : B) :
    q χ a (Tf χ φ) i = -φ ⟨a i, mem_ap cs χ ha i⟩ := by
  obtain ⟨b0, hb0⟩ := (up_bij cs χ).2 ⟨a i, mem_ap cs χ ha i⟩
  show ∑ b, GG cs χ a i b * φ (up χ b) = _
  rw [Finset.sum_eq_single b0]
  · rw [hb0]
    have : GG cs χ a i b0 = -1 := by
      show col cs χ a b0.1 i = -1
      rw [col_pre cs χ hM ha b0.2 (congrArg Subtype.val hb0), ite_eq_left rfl]
    rw [this]; ring
  · intro b _ hne
    by_cases h0 : φ (up χ b) = 0
    · rw [h0, mul_zero]
    obtain ⟨j, hj⟩ := hφ _ h0
    have : GG cs χ a i b = 0 := by
      show col cs χ a b.1 i = 0
      rw [col_pre cs χ hM ha b.2 hj.symm, ite_eq_right]
      rintro rfl
      exact hne (up_inj cs χ ((Subtype.ext hj.symm).trans hb0.symm))
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem ofF_toT {b : B → B →₀ ℝ} (hb : Lists χ b) (x : B → ℝ) : ofF cs (toT cs (vec b x)) = vec b x := by
  ext y
  by_cases hy : y ∈ aPos cs
  · exact ofF_apply cs (toT cs (vec b x)) ⟨y, hy⟩
  · rw [ofF_out cs _ hy, vec_out]
    rintro j rfl
    exact hy (mem_ap cs χ hb j)

theorem q_toT {b : B → B →₀ ℝ} (hb : Lists χ b) (x : B → ℝ) (a : B → B →₀ ℝ) : q χ a (toT cs (vec b x)) = Q cs χ a (vec b x) := by
  unfold q; rw [← Q_ofF, ofF_toT cs χ hb]

theorem toT_mem {b : B → B →₀ ℝ} (hb : Lists χ b) {x : B → ℝ} (hx : ∀ j, 0 ≤ x j) : toT cs (vec b x) ∈ TTD χ b :=
  (TTD_iff cs χ hb).2 ⟨fun y => (trop_vec cs χ hb hx).1 _, fun y hy => by
    by_contra hc; push Not at hc; exact hy (vec_out x hc)⟩

include hM in
theorem Tf_toT {b : B → B →₀ ℝ} (hb : Lists χ b) (x : B → ℝ) : Tf χ (toT cs (vec (fun j => Rphi χ (b j)) x)) = toT cs (vec b x) := by
  have hR : Lists χ (fun j => Rphi χ (b j)) := FANDET.lists_R cs χ hM hb
  funext β
  show vec (fun j => Rphi χ (b j)) x (Rphi χ β.1) = vec b x β.1
  by_cases h : ∃ j, b j = β.1
  · obtain ⟨j, hj⟩ := h
    rw [← hj, vec_apply hb.1]
    exact vec_apply hR.1 x j
  · push Not at h
    rw [vec_out x h, vec_out]
    intro j hj
    exact h j ((F47.Shared.rphi_bijOn cs χ).injOn (mem_ap cs χ hb j) β.2 hj)

end Shift

section Zeta

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder XiVtx.linearOrder

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

include hM hω hk in
/-- multiplication by `ζ` moves the point of a chamber to the point of a chamber: the first combination becomes the second one, and the second one becomes the first one with the labels rotated -/
theorem zeta_pt {a b : B → B →₀ ℝ} (ha : Lists χ a) (hb : Lists χ b) {r : W} (hr : IsTrans χ a b r) (g : W) {y x : B → ℝ} (hy : ∀ i, 0 ≤ y i) (hx : ∀ j, 0 ≤ x j) :
    ∃ (g' : W) (a' b' : B → B →₀ ℝ) (r' : W) (y' x' : B → ℝ), Lists χ a' ∧ Lists χ b' ∧ IsTrans χ a' b' r' ∧ (∀ i, 0 ≤ y' i) ∧ (∀ j, 0 ≤ x' j) ∧
      FANZETA.zmul χ (CLSTAB.act cs g (pt cs χ k a b r y x)) = CLSTAB.act cs g' (pt cs χ k a' b' r' y' x') ∧
      vec b' x' = vec a y ∧ vec a' y' = vec (fun j => Rphi χ (b j)) x := by
  have hR : Lists χ (fun j => Rphi χ (b j)) := FANDET.lists_R cs χ hM hb
  have hF := Fac_facet cs χ hM hω hk ha hb hr g
  have hFX := (Finset.mem_filter.1 hF).1
  have hI := FANZETA.Xi_zeta cs hM χ hω k hk hFX
  obtain ⟨f, hf, hsub⟩ : ∃ f ∈ facets (Xi cs χ ω k), (Fac cs χ a b r g).image (FANZETA.Zv χ) ⊆ f := by
    obtain ⟨f, hf, hmax⟩ := Finset.exists_max_image ((Xi cs χ ω k).filter fun t => (Fac cs χ a b r g).image (FANZETA.Zv χ) ⊆ t) Finset.card
      ⟨_, Finset.mem_filter.2 ⟨hI, Finset.Subset.refl _⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    exact ⟨f, Finset.mem_filter.2 ⟨h1, fun t ht hft => Finset.eq_of_subset_of_card_le hft (hmax t (Finset.mem_filter.2 ⟨ht, h2.trans hft⟩))⟩, h2⟩
  obtain ⟨a', b', r', g', ha', hb', hr', rfl⟩ := facet_Fac cs χ hM hω hk hf
  have hvx : ∀ v ∈ Fac cs χ a b r g, v.vtx ∈ verts (cpf cs χ) := fun v hv => F74.Def.mem_verts_of_mem_Xi cs χ ω k hFX hv
  have h1 : ∀ i, (∃ j, b' j = a i) ∧ σ g (xv χ (a i)) = σ (g' * r') (xv χ (a i)) := fun i => by
    have h : (⟨false, ⟨a i, σ g (xv χ (a i))⟩⟩ : XiVtx B) ∈ Fac cs χ a b r g := (mem_F cs χ).2 ⟨⟨i, rfl⟩, rfl⟩
    exact (mem_T cs χ).1 (hsub (Finset.mem_image_of_mem (FANZETA.Zv χ) h))
  have hroot : ∀ v : CPFVtx B, v ∈ verts (cpf cs χ) → (Rx χ v).root = Rphi χ v.root := fun v hv => by
    rw [(F44.rx_eq cs χ (F44.OptApi.levelsL1_at cs hM χ) v hv).1]
  have h2 : ∀ j, (∃ i, a' i = Rphi χ (b j)) ∧ Rx χ ⟨b j, σ (g * r) (xv χ (b j))⟩ = ⟨Rphi χ (b j), σ g' (xv χ (Rphi χ (b j)))⟩ := fun j => by
    have h : (⟨true, ⟨b j, σ (g * r) (xv χ (b j))⟩⟩ : XiVtx B) ∈ Fac cs χ a b r g := (mem_T cs χ).2 ⟨⟨j, rfl⟩, rfl⟩
    have h3 := hsub (Finset.mem_image_of_mem (FANZETA.Zv χ) h)
    have h4 := hroot _ (hvx _ h)
    rw [FANZETA.Zv_true] at h3
    generalize Rx χ ⟨b j, σ (g * r) (xv χ (b j))⟩ = v at h3 h4
    obtain ⟨e, p⟩ := v
    obtain ⟨h5, h6⟩ := (mem_F cs χ).1 h3
    simp only at h4
    subst h4
    exact ⟨h5, by rw [h6]⟩
  have hvb : ∀ e, vec a y e ≠ 0 → ∃ j, b' j = e := fun e he => by
    obtain ⟨i, rfl⟩ : ∃ i, a i = e := by by_contra hc; push Not at hc; exact he (vec_out y hc)
    exact (h1 i).1
  have hva : ∀ e, vec (fun j => Rphi χ (b j)) x e ≠ 0 → ∃ j, a' j = e := fun e he => by
    obtain ⟨i, rfl⟩ : ∃ i, Rphi χ (b i) = e := by by_contra hc; push Not at hc; exact he (vec_out x hc)
    exact (h2 i).1
  have e1 := eq_vec hb'.1 hvb
  have e2 := eq_vec ha'.1 hva
  refine ⟨g', a', b', r', fun i => vec (fun j => Rphi χ (b j)) x (a' i), fun j => vec a y (b' j), ha', hb', hr', fun i => (trop_vec cs χ hR hx).1 _, fun j => (trop_vec cs χ ha hy).1 _, ?_, e1.symm, e2.symm⟩
  rw [pt_vec cs χ g' a' b', ← e1, ← e2, sum_lists (fun e => xiRay χ k ⟨false, ⟨e, σ g' (xv χ e)⟩⟩), sum_lists (fun e => xiRay χ k ⟨true, ⟨e, σ (g' * r') (xv χ e)⟩⟩), act_pt, FANZETA.zmul_eq, map_add, map_sum, map_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h : (⟨true, ⟨b j, σ (g * r) (xv χ (b j))⟩⟩ : XiVtx B) ∈ Fac cs χ a b r g := (mem_T cs χ).2 ⟨⟨j, rfl⟩, rfl⟩
    rw [map_smul, ← FANZETA.zmul_eq, ← FANZETA.ray_R0 cs χ k hk (hvx _ h), (h2 j).2]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← FANZETA.zmul_eq, ← FANZETA.ray_true, (h1 i).2]

variable {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p)

local notation "θ₀" => (Real.pi / ((χ.order : ℝ) + 2))

theorem zc_add (θ η : ℝ) (e : VC cs) : zc cs (θ + η) e = zc cs θ (zc cs η e) := by
  unfold zc; rw [LinearEquiv.symm_apply_apply, ROTCM.rotL_add]

theorem zc_zero (e : VC cs) : zc cs 0 e = e := by
  unfold zc; rw [ROTCM.rotL_apply]; simp

include hM in
theorem q_inj {a : B → B →₀ ℝ} (ha : Lists χ a) {φ ψ : TT χ} (h : q χ a φ.1 = q χ a ψ.1) : φ = ψ := (homeo cs χ hM ha).injective h

include hM hω hk hp in
/-- STATEMENT (2) for the map in the labels: `P(ζ⁻¹ e) = J(P(e))` -/
theorem half_shift {P : VC cs → TT χ × TT χ} (hP : ∀ e, p e = (q χ O (P e).1.1, q χ O (P e).2.1)) (e : VC cs) : P (zc cs (-θ₀) e) = JH cs χ hM (P e) := by
  obtain ⟨u, rfl⟩ : ∃ u, e = zc cs θ₀ u := ⟨zc cs (-θ₀) e, by rw [← zc_add, add_neg_cancel, zc_zero]⟩
  rw [← zc_add, neg_add_cancel, zc_zero]
  obtain ⟨g, a, b, r, y, x, ha, hb, hr, hy, hx, rfl⟩ := cover cs χ hM hω hk u
  obtain ⟨g', a', b', r', y', x', ha', hb', hr', hy', hx', h1, h2, h3⟩ := zeta_pt cs χ hM hω hk ha hb hr g hy hx
  have hR : Lists χ (fun j => Rphi χ (b j)) := FANDET.lists_R cs χ hM hb
  have e1 := forget_eq cs χ hM hp ha hb hr hy hx (g := g)
  have e2 := forget_eq cs χ hM hp ha' hb' hr' hy' hx' (g := g')
  have e3 : zc cs θ₀ (toVC cs (CLSTAB.act cs g (pt cs χ k a b r y x))) = toVC cs (CLSTAB.act cs g' (pt cs χ k a' b' r' y' x')) := by
    unfold zc; rw [LinearEquiv.symm_apply_apply, ← h1]; rfl
  rw [e3]
  rw [hP, ← q_toT cs χ hb, ← q_toT cs χ ha] at e1
  rw [hP, h2, h3, ← q_toT cs χ hR, ← q_toT cs χ ha] at e2
  have l1 := q_inj cs χ hM (lists_O cs χ) (ψ := ⟨_, (toT_mem cs χ hb hx).1⟩) (congrArg Prod.fst e1)
  have l2 := q_inj cs χ hM (lists_O cs χ) (ψ := ⟨_, (toT_mem cs χ ha hy).1⟩) (congrArg Prod.snd e1)
  have l3 := q_inj cs χ hM (lists_O cs χ) (ψ := ⟨_, (toT_mem cs χ ha hy).1⟩) (congrArg Prod.fst e2)
  have l4 := q_inj cs χ hM (lists_O cs χ) (ψ := ⟨_, (toT_mem cs χ hR hx).1⟩) (congrArg Prod.snd e2)
  rw [JH_apply]
  refine Prod.ext ?_ ?_
  · rw [l1]; refine Subtype.ext ?_
    show toT cs (vec b x) = Tf χ _
    rw [l4]; exact (Tf_toT cs χ hM hb x).symm
  · rw [l2]; exact l3.symm

end Zeta

end CLHALF

namespace CLHALF

open Topology

section Path

variable {I C : Type} [Fintype I] [DecidableEq I] [Finite C]

/-- the chart `c` is linear on the plane cone of `V` and `-v` -/
def Good (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (V v : I → ℝ) (c : C) : Prop :=
  ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → F c (t • V - s • v) = t • F c V + s • F c (-v)

/-- the numbers of the segment from `v` to `V` -/
def seg (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (V v : I → ℝ) (c : C) (s : ℝ) (i : I) : ℝ := s * F c V i - (1 - s) * F c (-v) i

theorem seg_cont (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (V v : I → ℝ) (c : C) (i : I) : Continuous fun s => seg F V v c s i := by
  unfold seg; fun_prop

theorem seg_step (F : C → (I → ℝ) ≃ₜ (I → ℝ))
    (hflip : ∀ c k, ∃ c', ∃ m : I → ℝ, ∀ w, F c w k ≤ 0 → ∀ e, F c' w e = if e = k then -F c w k else F c w e + m e * F c w k)
    {V v : I → ℝ} (h1 : ∀ c i, F c (-v) i ≠ 0) (h2 : ∀ c i j, i ≠ j → F c (-v) i * F c V j ≠ F c (-v) j * F c V i)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {c : C} (hc : Good F V v c) (hs : ∀ i, 0 ≤ seg F V v c x i) :
    ∃ c', Good F V v c' ∧ ∀ᶠ s in 𝓝[>] x, ∀ i, 0 ≤ seg F V v c' s i := by
  have hlin : ∀ c s i, seg F V v c s i = seg F V v c x i + (s - x) * (F c V i + F c (-v) i) := fun c s i => by unfold seg; ring
  have hpos : ∀ {f : ℝ → ℝ}, Continuous f → 0 < f x → ∀ᶠ s in 𝓝[>] x, 0 ≤ f s := fun {f} hf h =>
    ((hf.tendsto x).eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds |>.mono fun s hs => hs.le
  by_cases hz : ∃ k, seg F V v c x k = 0 ∧ F c V k + F c (-v) k < 0
  · obtain ⟨k, hk0, hk1⟩ := hz
    have hx : 0 < x := by
      rcases hx0.eq_or_lt with h | h
      · subst h
        exfalso; apply h1 c k
        unfold seg at hk0; linarith
      · exact h
    have hx' : 0 < 1 - x := by linarith
    have hk2 : x * F c V k = (1 - x) * F c (-v) k := by unfold seg at hk0; linarith
    have hVk : F c V k < 0 := by
      by_contra h; push Not at h
      have h3 : 0 ≤ (1 - x) * F c (-v) k := hk2 ▸ mul_nonneg hx.le h
      have h4 : 0 ≤ F c (-v) k := nonneg_of_mul_nonneg_right h3 hx'
      linarith
    have hNk : F c (-v) k < 0 := by
      by_contra h; push Not at h
      have h3 : 0 ≤ x * F c V k := hk2 ▸ mul_nonneg hx'.le h
      have h4 : 0 ≤ F c V k := nonneg_of_mul_nonneg_right h3 hx
      linarith
    obtain ⟨c', m, hm⟩ := hflip c k
    have hV := hm V hVk.le
    have hN := hm (-v) hNk.le
    have hseg : ∀ s e, seg F V v c' s e = if e = k then -seg F V v c s k else seg F V v c s e + m e * seg F V v c s k := fun s e => by
      unfold seg; rw [hV e, hN e]; split_ifs <;> ring
    refine ⟨c', fun t s ht hs => ?_, ?_⟩
    · have h3 := hc t s ht hs
      have h4 : F c (t • V - s • v) k ≤ 0 := by
        rw [h3]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [mul_nonneg ht (neg_nonneg.2 hVk.le), mul_nonneg hs (neg_nonneg.2 hNk.le)]
      funext e
      rw [hm _ h4 e, h3]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hV e, hN e]
      split_ifs <;> ring
    · rw [Filter.eventually_all]
      intro e
      by_cases he : e = k
      · filter_upwards [self_mem_nhdsWithin] with s hs'
        rw [hseg, if_pos he, hlin, hk0]
        have : 0 < s - x := sub_pos.2 hs'
        nlinarith
      · refine hpos (seg_cont F V v c' e) ?_
        rw [hseg, if_neg he, hk0, mul_zero, add_zero]
        refine lt_of_le_of_ne (hs e) fun h => h2 c k e (Ne.symm he) ?_
        have h5 : x * F c V e = (1 - x) * F c (-v) e := by unfold seg at h; linarith
        have h6 : (1 - x) * (F c (-v) k * F c V e) = (1 - x) * (F c (-v) e * F c V k) := by
          calc (1 - x) * (F c (-v) k * F c V e) = ((1 - x) * F c (-v) k) * F c V e := by ring
            _ = (x * F c V e) * F c V k := by rw [← hk2]; ring
            _ = _ := by rw [h5]; ring
        exact mul_left_cancel₀ hx'.ne' h6
  · push Not at hz
    refine ⟨c, hc, ?_⟩
    rw [Filter.eventually_all]
    intro e
    rcases (hs e).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      rw [hlin, ← h, zero_add]
      exact mul_nonneg (sub_pos.2 hs').le (hz e h.symm)
    · exact hpos (seg_cont F V v c e) h

theorem path (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (a : C) (hFa : ∀ w, F a w = w)
    (hflip : ∀ c k, ∃ c', ∃ m : I → ℝ, ∀ w, F c w k ≤ 0 → ∀ e, F c' w e = if e = k then -F c w k else F c w e + m e * F c w k)
    {V v : I → ℝ} (hv : ∀ i, 0 ≤ v i) (h1 : ∀ c i, F c (-v) i ≠ 0) (h2 : ∀ c i j, i ≠ j → F c (-v) i * F c V j ≠ F c (-v) j * F c V i) :
    ∃ c, Good F V v c ∧ ∀ i, 0 ≤ F c V i := by
  let U : Set ℝ := {s | ∃ c, Good F V v c ∧ ∀ i, 0 ≤ seg F V v c s i}
  have hU : U = ⋃ c ∈ {c | Good F V v c}, {s | ∀ i, 0 ≤ seg F V v c s i} := by
    ext s; simp [U]
  have hcl : IsClosed U := by
    rw [hU]
    refine (Set.toFinite {c | Good F V v c}).isClosed_biUnion fun c _ => ?_
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (seg_cont F V v c i)
  have h0 : (0 : ℝ) ∈ U := ⟨a, fun t s _ _ => by rw [hFa, hFa, hFa, smul_neg, sub_eq_add_neg], fun i => by unfold seg; rw [hFa, hFa]; simpa using hv i⟩
  have h := IsClosed.Icc_subset_of_forall_exists_gt (a := (0 : ℝ)) (b := 1) (s := U) (hcl.inter isClosed_Icc) h0 fun x hx y hy => by
    obtain ⟨⟨c, hc, hs⟩, hx0, hx1⟩ := hx
    obtain ⟨c', hc', hev⟩ := seg_step F hflip h1 h2 hx0 hx1 hc hs
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioc_mem_nhdsGT hy)).exists
    exact ⟨s, ⟨c', hc', hs1⟩, hs2⟩
  obtain ⟨c, hc, hs⟩ := h ⟨zero_le_one, le_rfl⟩
  exact ⟨c, hc, fun i => by have := hs i; unfold seg at this; linarith⟩

theorem ne_dense (l : (I → ℝ) →ₗ[ℝ] ℝ) (h : l ≠ 0) : IsOpen {u | l u ≠ 0} ∧ Dense {u | l u ≠ 0} := by
  have hc : Continuous l := l.continuous_of_finiteDimensional
  refine ⟨isOpen_ne_fun hc continuous_const, ?_⟩
  have h1 : interior ((LinearMap.ker l : Submodule ℝ (I → ℝ)) : Set (I → ℝ)) = ∅ := by
    by_contra hne
    exact h (LinearMap.ker_eq_top.1 (Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 hne)))
  rw [interior_eq_empty_iff_dense_compl] at h1
  exact h1

theorem orth_closure {K : Set (I → ℝ)} (hK : IsClosed K) (h : ∀ y : I → ℝ, (∀ i, 0 < y i) → y ∈ K) {y : I → ℝ} (hy : ∀ i, 0 ≤ y i) : y ∈ K := by
  have h1 : Set.univ.pi (fun _ : I => Set.Ioi (0 : ℝ)) ⊆ K := fun y hy => h y fun i => hy i (Set.mem_univ i)
  have h2 := hK.closure_subset_iff.2 h1
  rw [closure_pi_set] at h2
  exact h2 fun i _ => by rw [closure_Ioi]; exact hy i

/-- LEMMA 4, abstract form: on the cone `{G y - v : y, v ≥ 0}` the chart `d` is the linear map `G⁻¹`. -/
theorem linear_piece (F : C → (I → ℝ) ≃ₜ (I → ℝ)) (a d : C) (hFa : ∀ w, F a w = w)
    (hflip : ∀ c k, ∃ c', ∃ m : I → ℝ, ∀ w, F c w k ≤ 0 → ∀ e, F c' w e = if e = k then -F c w k else F c w e + m e * F c w k)
    (G : (I → ℝ) ≃ₗ[ℝ] (I → ℝ)) (hG : ∀ y, (∀ i, 0 ≤ y i) → F d (G y) = y)
    (huniq : ∀ c y, (∀ i, 0 < y i) → (∀ i, 0 ≤ F c (G y) i) → ∃ e : I ≃ I, ∀ w i, F c w i = F d w (e i))
    {y v : I → ℝ} (hy : ∀ i, 0 ≤ y i) (hv : ∀ i, 0 ≤ v i) : G (F d (G y - v)) = G y - v := by
  classical
  have hGc : Continuous G := G.toLinearMap.continuous_of_finiteDimensional
  have gen : ∀ y v : I → ℝ, (∀ i, 0 < y i) → (∀ i, 0 ≤ v i) → (∀ c i, F c (-v) i ≠ 0) → (∀ c i j, i ≠ j → F c (-v) i * F c (G y) j ≠ F c (-v) j * F c (G y) i) →
      G (F d (G y - v)) = G y - v := by
    intro y v hy hv h1 h2
    obtain ⟨c, hc, hs⟩ := path F a hFa hflip hv h1 h2
    obtain ⟨e, he⟩ := huniq c y hy hs
    have hd : Good F (G y) v d := fun t s ht hs => by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      have := congrFun (hc t s ht hs) i
      simp only [Pi.add_apply, Pi.smul_apply] at this ⊢
      rwa [he, he, he] at this
    obtain ⟨z, rfl⟩ := G.surjective v
    obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ ∀ i, z i ≤ t * y i := by
      refine ⟨∑ i, |z i| / y i, Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hy i).le, fun i => ?_⟩
      have h3 : |z i| / y i ≤ ∑ i, |z i| / y i := Finset.single_le_sum (f := fun i => |z i| / y i) (fun i _ => div_nonneg (abs_nonneg _) (hy i).le) (Finset.mem_univ i)
      calc z i ≤ |z i| := le_abs_self _
        _ = |z i| / y i * y i := by rw [div_mul_cancel₀ _ (hy i).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hy i).le
    have hV : F d (G y) = y := hG y fun i => (hy i).le
    have h4 : F d (-G z) = -z := by
      have h5 := hG (t • y - z) fun i => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [ht i]
      have h6 := hd t 1 ht0 zero_le_one
      rw [one_smul, one_smul, hV] at h6
      rw [map_sub, map_smul, h6] at h5
      have h7 : t • y + F d (-G z) = t • y + -z := by rw [h5, sub_eq_add_neg]
      exact add_left_cancel h7
    have h8 := hd 1 1 zero_le_one zero_le_one
    simp only [one_smul] at h8
    rw [h8, hV, h4, map_add, map_neg, sub_eq_add_neg]
  let Gh : (I → ℝ) ≃ₜ (I → ℝ) := G.toContinuousLinearEquiv.toHomeomorph
  have hGh : ∀ y, Gh y = G y := fun y => rfl
  have D1 : Dense {v : I → ℝ | ∀ c i, F c (-v) i ≠ 0} := by
    have : {v : I → ℝ | ∀ c i, F c (-v) i ≠ 0} = ⋂ ci : C × I, ((Homeomorph.neg (I → ℝ)).trans (F ci.1)) ⁻¹' {u | (LinearMap.proj ci.2 : (I → ℝ) →ₗ[ℝ] ℝ) u ≠ 0} := by
      ext v; simp
    rw [this]
    have h3 : ∀ i : I, (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ) ≠ 0 := fun i h => by
      have := LinearMap.congr_fun h (Pi.single i 1); simp at this
    exact dense_iInter_of_isOpen (fun ci => (ne_dense _ (h3 ci.2)).1.preimage (Homeomorph.continuous _)) fun ci => (ne_dense _ (h3 ci.2)).2.preimage (Homeomorph.isOpenMap _)
  have D2 : ∀ v : I → ℝ, (∀ c i, F c (-v) i ≠ 0) → Dense {y : I → ℝ | ∀ c i j, i ≠ j → F c (-v) i * F c (G y) j ≠ F c (-v) j * F c (G y) i} := by
    intro v h1
    let l : C × I × I → ((I → ℝ) →ₗ[ℝ] ℝ) := fun p => F p.1 (-v) p.2.1 • LinearMap.proj p.2.2 - F p.1 (-v) p.2.2 • LinearMap.proj p.2.1
    have hl : ∀ p : {p : C × I × I // p.2.1 ≠ p.2.2}, l p.1 ≠ 0 := fun p h => by
      have := LinearMap.congr_fun h (Pi.single p.1.2.2 1)
      simp [l, Pi.single_apply, p.2] at this
      exact h1 _ _ this
    have : {y : I → ℝ | ∀ c i j, i ≠ j → F c (-v) i * F c (G y) j ≠ F c (-v) j * F c (G y) i} =
        ⋂ p : {p : C × I × I // p.2.1 ≠ p.2.2}, (Gh.trans (F p.1.1)) ⁻¹' {u | l p.1 u ≠ 0} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Homeomorph.trans_apply, hGh]
      constructor
      · intro h p hp
        refine h p.1.1 p.1.2.1 p.1.2.2 p.2 (sub_eq_zero.1 ?_)
        simpa [l] using hp
      · intro h c i j hij he
        refine h ⟨(c, i, j), hij⟩ ?_
        simp only [l, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        exact sub_eq_zero.2 he
    rw [this]
    exact dense_iInter_of_isOpen (fun p => (ne_dense _ (hl p)).1.preimage (Homeomorph.continuous _)) fun p => (ne_dense _ (hl p)).2.preimage (Homeomorph.isOpenMap _)
  have hO : IsOpen (Set.univ.pi (fun _ : I => Set.Ioi (0 : ℝ))) := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hK1 : ∀ v, IsClosed {y : I → ℝ | G (F d (G y - v)) = G y - v} := fun v =>
    isClosed_eq (hGc.comp ((F d).continuous.comp (hGc.sub continuous_const))) (hGc.sub continuous_const)
  have hK2 : ∀ y, IsClosed {v : I → ℝ | G (F d (G y - v)) = G y - v} := fun y =>
    isClosed_eq (hGc.comp ((F d).continuous.comp (continuous_const.sub continuous_id))) (continuous_const.sub continuous_id)
  have st1 : ∀ v : I → ℝ, (∀ i, 0 ≤ v i) → (∀ c i, F c (-v) i ≠ 0) → ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → G (F d (G y - v)) = G y - v := by
    intro v hv h1 y hy
    refine orth_closure (hK1 v) (fun y hy => ?_) hy
    have h3 := (D2 v h1).open_subset_closure_inter hO
    refine (hK1 v).closure_subset_iff.2 ?_ (h3 fun i _ => hy i)
    rintro z ⟨hz1, hz2⟩
    exact gen z v (fun i => hz1 i (Set.mem_univ i)) hv h1 hz2
  refine orth_closure (hK2 y) (fun v hv => ?_) hv
  refine (hK2 y).closure_subset_iff.2 ?_ (D1.open_subset_closure_inter hO fun i _ => hv i)
  rintro z ⟨hz1, hz2⟩
  exact st1 z (fun i => (hz1 i (Set.mem_univ i)).le) hz2 y hy

end Path

end CLHALF

namespace CLHALF

open Topology Filter

section Flow

variable {Z ι V : Type} [TopologicalSpace Z] [T2Space Z] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

variable (U : ι → Set Z) (hU : ∀ a, IsOpen (U a)) (w : ι → Z ≃ₜ V)

variable (hT : ∀ a b p, p ∈ U a → p ∈ U b → ∃ L : V ≃ₗ[ℂ] V, ∀ᶠ z in 𝓝 p, w a z = L (w b z))

/-- `c` is an integral curve of the field `lam • E` on `I`: near each time it is a rotation in some chart -/
def Loc (lam : ℂ) (I : Set ℝ) (c : ℝ → Z) : Prop :=
  ∀ t ∈ I, ∃ a, c t ∈ U a ∧ ∀ᶠ s in 𝓝[I] t, w a (c s) = Complex.exp (lam * ((s - t : ℝ) : ℂ)) • w a (c t)

variable {U w}

theorem loc_tend {lam : ℂ} {l : Filter ℝ} {t : ℝ} (hl : l ≤ 𝓝 t) {a : ι} {c : ℝ → Z} (h : ∀ᶠ s in l, w a (c s) = Complex.exp (lam * ((s - t : ℝ) : ℂ)) • w a (c t)) :
    Tendsto c l (𝓝 (c t)) := by
  have h2 : Continuous fun s : ℝ => (w a).symm (Complex.exp (lam * ((s - t : ℝ) : ℂ)) • w a (c t)) :=
    (w a).symm.continuous.comp (by fun_prop)
  have h1 := h2.tendsto t
  simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Homeomorph.symm_apply_apply] at h1
  refine (h1.mono_left hl).congr' (h.mono fun s hs => ?_)
  rw [← hs, Homeomorph.symm_apply_apply]

include hT in
theorem loc_conv {lam : ℂ} {l : Filter ℝ} {t : ℝ} (hl : l ≤ 𝓝 t) {a b : ι} {c : ℝ → Z} (ha : c t ∈ U a) (hb : c t ∈ U b)
    (h : ∀ᶠ s in l, w a (c s) = Complex.exp (lam * ((s - t : ℝ) : ℂ)) • w a (c t)) : ∀ᶠ s in l, w b (c s) = Complex.exp (lam * ((s - t : ℝ) : ℂ)) • w b (c t) := by
  obtain ⟨L, hL⟩ := hT b a (c t) hb ha
  have h0 := hL.self_of_nhds
  filter_upwards [h, (loc_tend hl h).eventually hL] with s h1 h2
  rw [h2, h1, map_smul, h0]

include hT in
theorem loc_all {lam : ℂ} {I : Set ℝ} {c : ℝ → Z} (h : Loc U w lam I c) {t : ℝ} (ht : t ∈ I) {b : ι} (hb : c t ∈ U b) :
    ∀ᶠ s in 𝓝[I] t, w b (c s) = Complex.exp (lam * ((s - t : ℝ) : ℂ)) • w b (c t) := by
  obtain ⟨a, ha, h1⟩ := h t ht
  exact loc_conv hT nhdsWithin_le_nhds ha hb h1

theorem loc_cont {lam : ℂ} {I : Set ℝ} {c : ℝ → Z} (h : Loc U w lam I c) : ContinuousOn c I := fun t ht => by
  obtain ⟨a, ha, h1⟩ := h t ht
  exact loc_tend nhdsWithin_le_nhds h1

theorem loc_mono {lam : ℂ} {I I' : Set ℝ} {c : ℝ → Z} (h : Loc U w lam I c) (hI : I' ⊆ I) : Loc U w lam I' c := fun t ht => by
  obtain ⟨a, ha, h1⟩ := h t (hI ht)
  exact ⟨a, ha, h1.filter_mono (nhdsWithin_mono t hI)⟩

include hT in
theorem loc_uniq {lam : ℂ} {I : Set ℝ} (hI : IsPreconnected I) {c c' : ℝ → Z} (h : Loc U w lam I c) (h' : Loc U w lam I c') {t0 : ℝ} (ht0 : t0 ∈ I) (e : c t0 = c' t0) :
    ∀ t ∈ I, c t = c' t := by
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI
  have hcl : IsClosed {t : I | c t = c' t} := isClosed_eq (loc_cont h).restrict (loc_cont h').restrict
  have hop : IsOpen {t : I | c t = c' t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have ht' : c t = c' t := ht
    obtain ⟨a, ha, h1⟩ := h t.1 t.2
    have h2 := loc_all hT h' t.2 (b := a) (ht' ▸ ha)
    have h3 : {s | c s = c' s} ∈ 𝓝[I] t.1 := by
      filter_upwards [h1, h2] with s h1 h2
      exact (w a).injective (by rw [h1, h2, ht'])
    exact preimage_coe_mem_nhds_subtype.2 h3
  have h4 := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨t0, ht0⟩, e⟩
  intro t ht
  have h5 : (⟨t, ht⟩ : I) ∈ {t : I | c t = c' t} := h4 ▸ Set.mem_univ _
  exact h5

theorem loc_shift {lam : ℂ} {c : ℝ → Z} (h : Loc U w lam Set.univ c) (u : ℝ) : Loc U w lam Set.univ fun t => c (t + u) := fun t _ => by
  obtain ⟨a, ha, h1⟩ := h (t + u) (Set.mem_univ _)
  refine ⟨a, ha, ?_⟩
  rw [nhdsWithin_univ] at h1 ⊢
  have h2 : Tendsto (fun s : ℝ => s + u) (𝓝 t) (𝓝 (t + u)) := (continuous_id.add continuous_const).tendsto t
  filter_upwards [h2.eventually h1] with s hs
  rw [hs, add_sub_add_right_eq_sub]

include hU in
theorem loc_of_deriv {lam : ℂ} {c : ℝ → Z} (hc : Continuous c) (hS : ∀ t, ∃ a, c t ∈ U a) (hd : ∀ t a, c t ∈ U a → HasDerivAt (fun s => w a (c s)) (lam • w a (c t)) t) :
    Loc U w lam Set.univ c := by
  intro t _
  obtain ⟨a, ha⟩ := hS t
  refine ⟨a, ha, ?_⟩
  rw [nhdsWithin_univ]
  have h0 : ∀ᶠ s in 𝓝 t, c s ∈ U a := hc.continuousAt.eventually ((hU a).mem_nhds ha)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have hf : ∀ s ∈ Metric.ball t ε, HasDerivAt (fun s : ℝ => Complex.exp (-(lam * ((s - t : ℝ) : ℂ))) • w a (c s)) 0 s := by
    intro s hs
    have h1 := hd s a (hb s hs)
    have h3 : HasDerivAt (fun s : ℝ => -(lam * ((s - t : ℝ) : ℂ))) (-lam) s := by
      have h6 : HasDerivAt (fun s : ℝ => ((s - t : ℝ) : ℂ)) 1 s := by
        have := ((hasDerivAt_id s).sub_const t).ofReal_comp
        simpa using this
      have := h6.const_mul (-lam)
      simpa only [neg_mul, mul_one] using this
    have h4 := h3.cexp.smul h1
    convert h4 using 1
    rw [smul_smul, ← add_smul]
    have : Complex.exp (-(lam * ((s - t : ℝ) : ℂ))) * lam + Complex.exp (-(lam * ((s - t : ℝ) : ℂ))) * -lam = 0 := by ring
    rw [this, zero_smul]
  filter_upwards [Metric.ball_mem_nhds t hε] with s hs
  have h5 := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t ε).isPreconnected (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) hs (Metric.mem_ball_self hε)
  simp only [sub_self, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h5
  rw [← h5, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

variable {S : Set Z} (hS : ∀ z, z ∈ S ↔ ∃ a, z ∈ U a)

include hT in
/-- quarter turns glue to an integral curve on the real line -/
theorem loc_glue {A : ℝ} (hA : 0 < A) (J : Equiv.Perm S) (hQ : ∀ p : S, ∃ c : ℝ → Z, c 0 = p ∧ c A = J p ∧ Loc U w Complex.I (Set.Icc 0 A) c) (p : S) :
    ∃ c : ℝ → Z, c 0 = p ∧ c A = J p ∧ Loc U w Complex.I Set.univ c := by
  choose Φ h0 hAA hL using hQ
  let P : ℤ → S := fun m => (J ^ m) p
  have hP : ∀ m, P (m + 1) = J (P m) := fun m => by
    show (J ^ (m + 1)) p = J ((J ^ m) p)
    rw [add_comm, zpow_one_add]; rfl
  let γ : ℝ → Z := fun t => Φ (P ⌊t / A⌋) (t - ⌊t / A⌋ * A)
  have key : ∀ (m : ℤ) (t : ℝ), m * A ≤ t → t ≤ (m + 1) * A → γ t = Φ (P m) (t - m * A) := by
    intro m t h1 h2
    show Φ (P ⌊t / A⌋) (t - ⌊t / A⌋ * A) = _
    rcases h2.eq_or_lt with h | h
    · have h3 : ⌊t / A⌋ = m + 1 := by
        rw [h, mul_div_cancel_right₀ _ hA.ne']; exact_mod_cast Int.floor_intCast (R := ℝ) (m + 1)
      rw [h3, h]
      have h4 : ((m : ℝ) + 1) * A - ((m + 1 : ℤ) : ℝ) * A = 0 := by push_cast; ring
      have h5 : ((m : ℝ) + 1) * A - (m : ℝ) * A = A := by ring
      rw [h4, h5, h0, hAA, hP]
    · have h3 : ⌊t / A⌋ = m := Int.floor_eq_iff.2 ⟨(le_div_iff₀ hA).2 h1, (div_lt_iff₀ hA).2 h⟩
      rw [h3]
  have piece : ∀ (m : ℤ) (t : ℝ), m * A ≤ t → t ≤ (m + 1) * A → ∃ a, γ t ∈ U a ∧
      ∀ᶠ s in 𝓝[Set.Icc (m * A) ((m + 1) * A)] t, w a (γ s) = Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) • w a (γ t) := by
    intro m t h1 h2
    obtain ⟨a, ha, h⟩ := hL (P m) (t - m * A) ⟨by linarith, by linarith⟩
    refine ⟨a, by rwa [key m t h1 h2], ?_⟩
    have ht : Tendsto (fun s : ℝ => s - m * A) (𝓝[Set.Icc (m * A) ((m + 1) * A)] t) (𝓝[Set.Icc 0 A] (t - m * A)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with s h3 h4
    rw [key m s h4.1 h4.2, key m t h1 h2, h3, sub_sub_sub_cancel_right]
  have hP0 : P 0 = p := by show (J ^ (0 : ℤ)) p = p; rw [zpow_zero]; rfl
  refine ⟨γ, ?_, ?_, fun t _ => ?_⟩
  · rw [key 0 0 (by simp) (by simpa using hA.le), hP0]; simp [h0]
  · rw [key 0 A (by simpa using hA.le) (by simp), hP0]; simp [hAA]
  · have r1 : (⌊t / A⌋ : ℝ) * A ≤ t := (le_div_iff₀ hA).1 (Int.floor_le _)
    have r2 : t < ((⌊t / A⌋ : ℝ) + 1) * A := (div_lt_iff₀ hA).1 (Int.lt_floor_add_one _)
    have l1 : ((⌈t / A⌉ - 1 : ℤ) : ℝ) * A < t := (lt_div_iff₀ hA).1 (by push_cast; linarith [Int.ceil_lt_add_one (t / A)])
    have l2 : t ≤ (((⌈t / A⌉ - 1 : ℤ) : ℝ) + 1) * A := (div_le_iff₀ hA).1 (by push_cast; linarith [Int.le_ceil (t / A)])
    obtain ⟨a, ha, hr⟩ := piece _ t r1 r2.le
    obtain ⟨b, hb, hl⟩ := piece _ t l1.le l2
    have hl' := loc_conv hT nhdsWithin_le_nhds hb ha hl
    refine ⟨a, ha, ?_⟩
    rw [nhdsWithin_univ, ← nhdsLE_sup_nhdsGE t]
    exact Filter.eventually_sup.2 ⟨hl'.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsLE_of_mem ⟨l1, l2⟩)), hr.filter_mono (nhdsWithin_le_iff.2 (Icc_mem_nhdsGE_of_mem ⟨r1, r2⟩))⟩

/-- `act s` is linear near `p`, in the chart `a` at `p` and some chart at the image -/
def LinAt (U : ι → Set Z) (w : ι → Z ≃ₜ V) (act : ℂ → S → S) (a : ι) (p : S) (s : ℂ) : Prop :=
  ∃ b, (act s p).1 ∈ U b ∧ ∃ L : V ≃ₗ[ℂ] V, ∀ᶠ q in 𝓝 p, w b (act s q).1 = L (w a q.1)

theorem lin_tend {act : ℂ → S → S} {a : ι} {p : S} {s : ℂ} (h : LinAt U w act a p s) : Tendsto (act s) (𝓝 p) (𝓝 (act s p)) := by
  obtain ⟨b, hb, L, hL⟩ := h
  rw [tendsto_subtype_rng]
  have h1 : Continuous fun q : S => (w b).symm (L (w a q.1)) :=
    (w b).symm.continuous.comp (L.toLinearMap.continuous_of_finiteDimensional.comp ((w a).continuous.comp continuous_subtype_val))
  have h2 := h1.tendsto p
  rw [← hL.self_of_nhds, Homeomorph.symm_apply_apply] at h2
  exact h2.congr' (hL.mono fun q hq => by rw [← hq, Homeomorph.symm_apply_apply])

include hT in
theorem lin_step {act : ℂ → S → S} (hadd : ∀ s t p, act (s + t) p = act s (act t p)) {a b : ι} {p : S} {s t : ℂ} (h : LinAt U w act a p t) (hb : (act t p).1 ∈ U b)
    (hev : ∀ᶠ y in 𝓝 (act t p), (act s y).1 ∈ U b ∧ w b (act s y).1 = Complex.exp s • w b y.1) : LinAt U w act a p (s + t) := by
  have ht := lin_tend h
  obtain ⟨b1, hb1, L1, hL1⟩ := h
  obtain ⟨L2, hL2⟩ := hT b b1 _ hb hb1
  refine ⟨b, by rw [hadd]; exact hev.self_of_nhds.1, (L1.trans L2).trans (LinearEquiv.smulOfNeZero ℂ V (Complex.exp s) (Complex.exp_ne_zero s)), ?_⟩
  filter_upwards [ht.eventually hev, hL1, ((continuous_subtype_val.tendsto _).comp ht).eventually hL2] with q h1 h2 h3
  rw [hadd, h1.2]
  have h4 : w b (act t q).1 = L2 (w b1 (act t q).1) := h3
  rw [h4, h2]; rfl

section Build

include hU hT hS in
/-- the properties of the flow follow from the group law and the local formula at time 0 -/
theorem flow_props {act : ℂ → S → S} (h0 : ∀ p, act 0 p = p) (hadd : ∀ s t p, act (s + t) p = act s (act t p))
    (hloc : ∀ (p : S) (a : ι), p.1 ∈ U a → ∀ᶠ z in 𝓝 ((0 : ℂ), p), (act z.1 z.2).1 ∈ U a ∧ w a (act z.1 z.2).1 = Complex.exp z.1 • w a z.2.1) :
    IsFlow U (fun a z => w a z) S act ∧
      ∀ s a b (p : S), p.1 ∈ U a → (act s p).1 ∈ U b → ∃ L : V ≃ₗ[ℂ] V, ∀ᶠ q in 𝓝 p, w b (act s q).1 = L (w a q.1) := by
  have c0 : ∀ p : S, Tendsto (fun z : ℂ × S => act z.1 z.2) (𝓝 ((0 : ℂ), p)) (𝓝 p) := by
    intro p
    obtain ⟨a, ha⟩ := (hS p.1).1 p.2
    rw [tendsto_subtype_rng]
    have h1 : Continuous fun z : ℂ × S => (w a).symm (Complex.exp z.1 • w a z.2.1) :=
      (w a).symm.continuous.comp ((Complex.continuous_exp.comp continuous_fst).smul ((w a).continuous.comp (continuous_subtype_val.comp continuous_snd)))
    have h2 := h1.tendsto ((0 : ℂ), p)
    simp only [Complex.exp_zero, one_smul, Homeomorph.symm_apply_apply] at h2
    exact h2.congr' ((hloc p a ha).mono fun z hz => by rw [← hz.2, Homeomorph.symm_apply_apply])
  have horb : ∀ (p : S) (s : ℂ), Tendsto (fun s' => act s' p) (𝓝 s) (𝓝 (act s p)) := by
    intro p s
    have h1 : Tendsto (fun s' : ℂ => (s' - s, act s p)) (𝓝 s) (𝓝 ((0 : ℂ), act s p)) := by
      have : Continuous fun s' : ℂ => (s' - s, act s p) := by fun_prop
      have h2 := this.tendsto s
      rwa [sub_self] at h2
    refine ((c0 (act s p)).comp h1).congr fun s' => ?_
    show act (s' - s) (act s p) = act s' p
    rw [← hadd, sub_add_cancel]
  have hlin : ∀ (p : S) (a : ι), p.1 ∈ U a → ∀ s, LinAt U w act a p s := by
    intro p a ha
    have hcl : IsClosed {s | LinAt U w act a p s} := by
      rw [isClosed_iff_frequently]
      intro s hs
      obtain ⟨b, hb⟩ := (hS (act s p).1).1 (act s p).2
      have h1 := hloc (act s p) b hb
      rw [nhds_prod_eq] at h1
      obtain ⟨pa, hpa, pb, hpb, h2⟩ := Filter.eventually_prod_iff.1 h1
      have e1 : ∀ᶠ s1 in 𝓝 s, pa (s - s1) := by
        have : Continuous fun s1 : ℂ => s - s1 := by fun_prop
        have h3 := this.tendsto s
        rw [sub_self] at h3
        exact h3.eventually hpa
      have e2 : ∀ᶠ s1 in 𝓝 s, ∀ᶠ y in 𝓝 (act s1 p), pb y := (horb p s).eventually (eventually_eventually_nhds.2 hpb)
      have e3 : ∀ᶠ s1 in 𝓝 s, (act s1 p).1 ∈ U b := (horb p s).eventually ((continuous_subtype_val.tendsto _).eventually ((hU b).mem_nhds hb))
      obtain ⟨s1, hs1, h4, h5, h6⟩ := (hs.and_eventually (e1.and (e2.and e3))).exists
      have h7 := lin_step hT hadd (s := s - s1) hs1 h6 (h5.mono fun y hy => h2 h4 hy)
      rwa [sub_add_cancel] at h7
    have hop : IsOpen {s | LinAt U w act a p s} := by
      rw [isOpen_iff_mem_nhds]
      intro s hs
      obtain ⟨b, hb⟩ := (hS (act s p).1).1 (act s p).2
      have h1 := hloc (act s p) b hb
      rw [nhds_prod_eq] at h1
      have h2 := h1.curry
      have h3 : Tendsto (fun s' : ℂ => s' - s) (𝓝 s) (𝓝 0) := by
        have : Continuous fun s' : ℂ => s' - s := by fun_prop
        have h4 := this.tendsto s
        rwa [sub_self] at h4
      filter_upwards [h3.eventually h2] with s' h5
      have h7 := lin_step hT hadd (s := s' - s) hs hb h5
      rwa [sub_add_cancel] at h7
    have h := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, a, by rw [h0]; exact ha, LinearEquiv.refl ℂ V, Eventually.of_forall fun q => by rw [h0]; rfl⟩
    exact fun s => Set.eq_univ_iff_forall.1 h s
  refine ⟨⟨h0, hadd, continuous_iff_continuousAt.2 fun ⟨s, p⟩ => ?_, fun a s p ha => ?_⟩, fun s a b p ha hb => ?_⟩
  · obtain ⟨a, ha⟩ := (hS p.1).1 p.2
    have h1 : Tendsto (fun z : ℂ × S => (z.1 - s, act s z.2)) (𝓝 (s, p)) (𝓝 ((0 : ℂ), act s p)) := by
      rw [nhds_prod_eq (x := (0 : ℂ))]
      refine Tendsto.prodMk ?_ ((lin_tend (hlin p a ha s)).comp continuousAt_snd)
      have : Continuous fun z : ℂ × S => z.1 - s := by fun_prop
      have h4 := this.tendsto (s, p)
      simpa using h4
    refine ((c0 (act s p)).comp h1).congr fun z => ?_
    show act (z.1 - s) (act s z.2) = act z.1 z.2
    rw [← hadd, sub_add_cancel]
  · have h1 := hloc (act s p) a ha
    have h2 : Tendsto (fun s' : ℂ => (s' - s, act s p)) (𝓝 s) (𝓝 ((0 : ℂ), act s p)) := by
      have : Continuous fun s' : ℂ => (s' - s, act s p) := by fun_prop
      have h2 := this.tendsto s
      rwa [sub_self] at h2
    have h3 : (fun s' => w a (act s' p).1) =ᶠ[𝓝 s] fun s' => Complex.exp (s' - s) • w a (act s p).1 := by
      filter_upwards [h2.eventually h1] with s' hs'
      have h4 := hs'.2
      rwa [← hadd, sub_add_cancel] at h4
    have h5 : HasDerivAt (fun s' : ℂ => Complex.exp (s' - s) • w a (act s p).1) (w a (act s p).1) s := by
      have h6 := (((hasDerivAt_id s).sub_const s).cexp).smul_const (w a (act s p).1)
      simpa using h6
    exact h5.congr_of_eventuallyEq h3
  · obtain ⟨b1, hb1, L1, hL1⟩ := hlin p a ha s
    obtain ⟨L2, hL2⟩ := hT b b1 _ hb hb1
    refine ⟨L1.trans L2, ?_⟩
    filter_upwards [hL1, ((continuous_subtype_val.tendsto _).comp (lin_tend (hlin p a ha s))).eventually hL2] with q h2 h3
    have h4 : w b (act s q).1 = L2 (w b1 (act s q).1) := h3
    rw [h4, h2]; rfl

variable (R : ℝ → Z → Z) (hR : ∀ r a z, w a (R r z) = Complex.exp (r : ℂ) • w a z) (hRU : ∀ r a z, z ∈ U a → R r z ∈ U a)

include hU hT hS hR hRU in
/-- existence of the flow from quarter turns and the real scaling -/
theorem flow_exists {A : ℝ} (hA : 0 < A) (J : Equiv.Perm S) (hQ : ∀ p : S, ∃ c : ℝ → Z, c 0 = p ∧ c A = J p ∧ Loc U w Complex.I (Set.Icc 0 A) c) :
    ∃ act : ℂ → S → S, IsFlow U (fun a z => w a z) S act ∧
      (∀ s a b (p : S), p.1 ∈ U a → (act s p).1 ∈ U b → ∃ L : V ≃ₗ[ℂ] V, ∀ᶠ q in 𝓝 p, w b (act s q).1 = L (w a q.1)) ∧
      (∀ p, act (A * Complex.I) p = J p) ∧
      (∀ (p : S) (c : ℝ → Z), c 0 = p → Loc U w Complex.I (Set.Icc 0 A) c → ∀ θ ∈ Set.Icc 0 A, (act (θ * Complex.I) p).1 = c θ) := by
  choose γ g0 gA gL using loc_glue hT hA J hQ
  have gS : ∀ p t, γ p t ∈ S := fun p t => (hS _).2 (by obtain ⟨a, ha, -⟩ := gL p t (Set.mem_univ _); exact ⟨a, ha⟩)
  have RS : ∀ r z, z ∈ S → R r z ∈ S := fun r z hz => by
    obtain ⟨a, ha⟩ := (hS z).1 hz
    exact (hS _).2 ⟨a, hRU r a z ha⟩
  have R0 : ∀ z ∈ S, R 0 z = z := fun z hz => by
    obtain ⟨a, ha⟩ := (hS z).1 hz
    exact (w a).injective (by rw [hR]; simp)
  have Radd : ∀ r r', ∀ z ∈ S, R r (R r' z) = R (r + r') z := fun r r' z hz => by
    obtain ⟨a, ha⟩ := (hS z).1 hz
    exact (w a).injective (by rw [hR, hR, hR, smul_smul, ← Complex.exp_add]; push_cast; rfl)
  have RL : ∀ r c, Loc U w Complex.I Set.univ c → Loc U w Complex.I Set.univ fun t => R r (c t) := fun r c hc t ht => by
    obtain ⟨a, ha, h⟩ := hc t ht
    exact ⟨a, hRU r a _ ha, h.mono fun s hs => by rw [hR, hR, hs, smul_comm]⟩
  let act : ℂ → S → S := fun s p => ⟨R s.re (γ p s.im), RS _ _ (gS _ _)⟩
  have act_im : ∀ (θ : ℝ) p, (act (θ * Complex.I) p).1 = γ p θ := fun θ p => by
    show R _ (γ p _) = _
    have h1 : ((θ : ℂ) * Complex.I).re = 0 := by simp
    have h2 : ((θ : ℂ) * Complex.I).im = θ := by simp
    rw [h1, h2, R0 _ (gS _ _)]
  have γR : ∀ (p : S) (r u v : ℝ) (h : R r (γ p u) ∈ S), γ ⟨R r (γ p u), h⟩ v = R r (γ p (v + u)) := fun p r u v h =>
    loc_uniq hT isPreconnected_univ (gL _) (RL r _ (loc_shift (gL p) u)) (Set.mem_univ 0) (by rw [g0, zero_add]) v (Set.mem_univ v)
  have a0 : ∀ p, act 0 p = p := fun p => Subtype.ext (by
    show R (0 : ℂ).re (γ p (0 : ℂ).im) = p.1
    rw [Complex.zero_re, Complex.zero_im, g0, R0 _ p.2])
  have aadd : ∀ s t p, act (s + t) p = act s (act t p) := fun s t p => Subtype.ext (by
    show R (s + t).re (γ p (s + t).im) = R s.re (γ ⟨R t.re (γ p t.im), _⟩ s.im)
    rw [γR, Radd _ _ _ (gS _ _), Complex.add_re, Complex.add_im])
  have aloc : ∀ (p : S) (a : ι), p.1 ∈ U a → ∀ᶠ z in 𝓝 ((0 : ℂ), p), (act z.1 z.2).1 ∈ U a ∧ w a (act z.1 z.2).1 = Complex.exp z.1 • w a z.2.1 := by
    intro p a ha
    have hF : Continuous fun z : ℂ × S => (w a).symm (Complex.exp z.1 • w a z.2.1) :=
      (w a).symm.continuous.comp ((Complex.continuous_exp.comp continuous_fst).smul ((w a).continuous.comp (continuous_subtype_val.comp continuous_snd)))
    have h1 := hF.tendsto ((0 : ℂ), p)
    simp only [Complex.exp_zero, one_smul, Homeomorph.symm_apply_apply] at h1
    have h2 := h1.eventually ((hU a).mem_nhds ha)
    rw [nhds_prod_eq] at h2 ⊢
    obtain ⟨pa, hpa, pb, hpb, h3⟩ := Filter.eventually_prod_iff.1 h2
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hpa
    refine Filter.eventually_prod_iff.2 ⟨fun s => s ∈ Metric.ball (0 : ℂ) ε, Metric.ball_mem_nhds 0 hε, pb, hpb, fun {s} hs {q} hq => ?_⟩
    have hs' : |s.im| < ε := lt_of_le_of_lt (Complex.abs_im_le_norm s) (by simpa using hs)
    let c : ℝ → Z := fun θ => (w a).symm (Complex.exp (Complex.I * (θ : ℂ)) • w a q.1)
    have hcU : ∀ θ ∈ Set.Ioo (-ε) ε, c θ ∈ U a := fun θ hθ => h3 (hb (Complex.I * θ) (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact abs_lt.2 hθ)) hq
    have hcw : ∀ θ, w a (c θ) = Complex.exp (Complex.I * (θ : ℂ)) • w a q.1 := fun θ => (w a).apply_symm_apply _
    have hcL : Loc U w Complex.I (Set.Ioo (-ε) ε) c := fun t ht => ⟨a, hcU t ht, Eventually.of_forall fun s => by
      rw [hcw, hcw, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring⟩
    have h4 := loc_uniq hT isPreconnected_Ioo (loc_mono (gL q) (Set.subset_univ _)) hcL (t0 := 0) ⟨by linarith, hε⟩ ((w a).injective (by rw [g0, hcw]; simp)) s.im (abs_lt.1 hs')
    refine ⟨hRU _ _ _ (by rw [h4]; exact hcU _ (abs_lt.1 hs')), ?_⟩
    show w a (R s.re (γ q s.im)) = _
    rw [hR, h4, hcw, smul_smul, ← Complex.exp_add]
    congr 2
    rw [mul_comm]; exact Complex.re_add_im s
  obtain ⟨p1, p2⟩ := flow_props hU hT hS a0 aadd aloc
  refine ⟨act, p1, p2, fun p => Subtype.ext ?_, fun p c hc0 hc θ hθ => ?_⟩
  · rw [act_im, gA]
  · rw [act_im]
    exact loc_uniq hT isPreconnected_Icc (loc_mono (gL p) (Set.subset_univ _)) hc (t0 := 0) ⟨le_rfl, hA.le⟩ (by rw [g0, hc0]) θ hθ

include hU hT hS in
/-- a curve with derivative `lam • w` in each chart is the orbit curve; so the flow is unique -/
theorem flow_curve {act : ℂ → S → S} (h : IsFlow U (fun a z => w a z) S act) {lam : ℂ} {c : ℝ → S} (hc : Continuous c)
    (hd : ∀ t a, (c t).1 ∈ U a → HasDerivAt (fun s => w a (c s).1) (lam • w a (c t).1) t) (t : ℝ) : c t = act (lam * t) (c 0) := by
  have h1 : Loc U w lam Set.univ fun t => (c t).1 := loc_of_deriv hU (continuous_subtype_val.comp hc) (fun t => (hS _).1 (c t).2) hd
  have h3 : Continuous fun t : ℝ => (lam * (t : ℂ), c 0) := by fun_prop
  have h2 : Loc U w lam Set.univ fun t : ℝ => (act (lam * t) (c 0)).1 := by
    refine loc_of_deriv hU (continuous_subtype_val.comp (h.cont.comp h3)) (fun t => (hS _).1 (act _ _).2) fun t a ha => ?_
    have h4 := h.deriv a (lam * t) (c 0) ha
    have h5 : HasDerivAt (fun t : ℝ => lam * (t : ℂ)) lam t := by
      have := ((hasDerivAt_id t).ofReal_comp).const_mul lam
      simpa using this
    exact h4.scomp t h5
  exact Subtype.ext (loc_uniq hT isPreconnected_univ h1 h2 (Set.mem_univ 0) (by simp [h.zero]) t (Set.mem_univ t))

include hU hT hS in
theorem flow_unique {act act' : ℂ → S → S} (h : IsFlow U (fun a z => w a z) S act) (h' : IsFlow U (fun a z => w a z) S act') : act = act' := by
  funext s p
  have h3 : Continuous fun t : ℝ => (s * (t : ℂ), p) := by fun_prop
  have h1 := flow_curve hU hT hS h' (lam := s) (c := fun t : ℝ => act (s * t) p) (h.cont.comp h3) (fun t a ha => by
    have h4 := h.deriv a (s * t) p ha
    have h5 : HasDerivAt (fun t : ℝ => s * (t : ℂ)) s t := by
      have := ((hasDerivAt_id t).ofReal_comp).const_mul s
      simpa using this
    exact h4.scomp t h5) 1
  simpa [h.zero] using h1

end Build

end Flow

end CLHALF

namespace CLHALF

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

open Topology

section Defs2

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- `(x, y)` is in `F(A, supp y)`: `supp y ⊆ A`, and `q_A(x)_a > 0` for all `a ∈ A - supp y`. -/
def Fp (χ : Bicolouring cs) {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) : Prop :=
  z.2.1 ∈ TTD χ a ∧ ∀ i, z.2.1 (lab ha i) = 0 → 0 < q χ a z.1.1 i

end Defs2

section Cx

variable {B : Type} [Fintype B] [DecidableEq B]

theorem cx_mul (G : Matrix B B ℝ) (u v : B → ℝ) : (G.map ((↑) : ℝ → ℂ)).mulVec (cx u v) = cx (G.mulVec u) (G.mulVec v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, cx, Matrix.map_apply, mul_add, Finset.sum_add_distrib]
  push_cast
  rw [Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem map_mulc (G K : Matrix B B ℝ) : (G * K).map ((↑) : ℝ → ℂ) = G.map (↑) * K.map (↑) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  push_cast; rfl

theorem map_onec : (1 : Matrix B B ℝ).map ((↑) : ℝ → ℂ) = 1 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem mulc_inj {G K : Matrix B B ℝ} (h : K * G = 1) {u v : B → ℂ} (e : (G.map ((↑) : ℝ → ℂ)).mulVec u = (G.map (↑)).mulVec v) : u = v := by
  have h1 := congrArg ((K.map ((↑) : ℝ → ℂ)).mulVec) e
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mulc, h, map_onec, Matrix.one_mulVec, Matrix.one_mulVec] at h1

theorem cx_inj {u v u' v' : B → ℝ} (h : cx u v = cx u' v') : u = u' ∧ v = v' := by
  constructor <;> funext i
  · have := congrArg Complex.re (congrFun h i); simpa [cx] using this
  · have := congrArg Complex.im (congrFun h i); simpa [cx] using this

end Cx

section Op

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

theorem gammaC_op : gammaC (QGFan.op χ) = gammaC χ := by
  ext s
  rw [F16.CpfApi.mem_gammaC_iff, F16.CpfApi.mem_gammaC_iff]
  refine and_congr_right fun hs => ?_
  refine forall₂_congr fun a ha => forall₂_congr fun b hb => forall_congr' fun _ => ?_
  exact F49.OptColind.compat_swap cs χ (QGFan.op χ) (fun _ => rfl) a (hs ha) b (hs hb)

theorem lists_op {a : B → B →₀ ℝ} : Lists (QGFan.op χ) a ↔ Lists χ a := by
  unfold FANCHAR.Lists F74.IsCluster; rw [gammaC_op]

theorem TT_op : TT (QGFan.op χ) = TT χ := by
  ext φ
  refine and_congr_right fun _ => ?_
  refine forall₂_congr fun b b' => forall₃_congr fun _ _ _ => ?_
  exact F49.OptColind.compat_swap cs χ (QGFan.op χ) (fun _ => rfl) b.1 b.2 b'.1 b'.2

include hM in
theorem lev_opp {v : B →₀ ℝ} (hv : v ∈ aPos cs) : levIdx χ v ≤ χ.order + 1 ∧ levIdx (QGFan.op χ) v = χ.order + 1 - levIdx χ v := by
  obtain ⟨h1, h2⟩ := HXT41.levIdx_spec cs hM χ hv
  exact ⟨h1, HXT41.levIdx_eq cs hM (QGFan.op χ) (by rw [QGFan.op_order]; omega) (QGFan.lev_op hM _ v h1 h2)⟩

include hM in
theorem num_op {v w : B →₀ ℝ} (hv : v ∈ aPos cs) (hw : w ∈ aPos cs) : num (QGFan.op χ) v w = num χ w v := by
  obtain ⟨h1, h2⟩ := lev_opp cs χ hM hv
  obtain ⟨h3, h4⟩ := lev_opp cs χ hM hw
  unfold num
  rw [QGFan.op_order, h2, h4]
  have e1 : ((χ.order + 1 - levIdx χ v : ℕ) : ℤ) = χ.order + 1 - levIdx χ v := by rw [Nat.cast_sub h1]; push_cast; ring
  have e2 : ((χ.order + 1 - levIdx χ w : ℕ) : ℤ) = χ.order + 1 - levIdx χ w := by rw [Nat.cast_sub h3]; push_cast; ring
  rw [e1, e2]
  have a1 : ((χ.order : ℤ) + 1 - levIdx χ v < χ.order + 1 - levIdx χ w - χ.order) ↔ (levIdx χ w : ℤ) < levIdx χ v - χ.order := by constructor <;> intro h <;> linarith
  have a2 : ((χ.order : ℤ) + 1 - levIdx χ v ≤ χ.order + 1 - levIdx χ w + 1) ↔ (levIdx χ w : ℤ) ≤ levIdx χ v + 1 := by constructor <;> intro h <;> linarith
  simp only [a1, a2]

theorem lft_op (m : ℤ) (v : B →₀ ℝ) : lft (QGFan.op χ) m v = lft χ (-m) v := by
  unfold lft
  rw [QGFan.op_prod, QGFan.op_prod]
  simp only [Bool.not_true, Bool.not_false]
  have h : χ.prod false * χ.prod true = (χ.prod true * χ.prod false)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (QGFan.prod_sq (χ := χ) false), inv_eq_of_mul_eq_one_right (QGFan.prod_sq (χ := χ) true)]
  have h2 : (-1 : ℝ) ^ (-m) = (-1) ^ m := by rw [zpow_neg, ← inv_zpow, inv_neg_one]
  rw [h, inv_zpow', h2]

include hM in
/-- LEMMA 3: the matrix `Ḡ(C, A)` of the opposite colouring is the inverse of `G(A, C)`. -/
theorem Gm_op {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) : Gm cs χ a c * Gm cs (QGFan.op χ) c a = 1 := by
  obtain ⟨⟨G, hG, -⟩, -⟩ := (FANCHAR.unitProof_FANCHAR B W M cs hM χ).1 a c ha hc
  obtain ⟨⟨K, hK, -⟩, -⟩ := (FANCHAR.unitProof_FANCHAR B W M cs hM (QGFan.op χ)).1 c a ((lists_op cs χ).2 hc) ((lists_op cs χ).2 ha)
  have hG' : IsWindow χ a c G := hG
  have hK' : IsWindow (QGFan.op χ) c a K := hK
  have hB : FANTWO.IsBack χ a c K := fun i => by
    refine (hK' i).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [num_op cs χ hM (mem_ap cs χ hc j) (mem_ap cs χ ha i), lft_op]
  have h := FANTWO.GK cs χ hM ha hc hG' hB
  have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix h
  have h2 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (FANTWO.Gz χ a c G) = G := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, FANTWO.Gz, Matrix.of_apply, LaurentPolynomial.eval₂_C_mul_T]; simp
  have h3 : (LaurentPolynomial.eval₂ (RingHom.id ℝ) (1 : ℝˣ)).mapMatrix (FANTWO.Kz' χ a c K) = K := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, FANTWO.Kz', Matrix.of_apply, LaurentPolynomial.eval₂_C_mul_T]; simp
  rw [map_mul, map_one, h2, h3] at h1
  have e1 : Gm cs χ a c = G := by ext i j; exact (col_win cs χ hM ha hc hG' i j).symm
  have e2 : Gm cs (QGFan.op χ) c a = K := by ext i j; exact (col_win cs (QGFan.op χ) hM ((lists_op cs χ).2 hc) ((lists_op cs χ).2 ha) hK' i j).symm
  rw [e1, e2, h1]

include hM in
theorem Gm_op' {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) : Gm cs (QGFan.op χ) c a * Gm cs χ a c = 1 := mul_eq_one_comm.1 (Gm_op cs χ hM ha hc)

include hM in
theorem row_ne {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) (i : B) (h : ∀ j, Gm cs χ a c i j = 0) : False := by
  have h1 := congrFun (congrFun (Gm_op cs χ hM ha hc) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_zero fun j _ => by rw [h j, zero_mul]] at h1
  exact zero_ne_one h1

include hM in
theorem Gm_self {c : B → B →₀ ℝ} (hc : Lists χ c) : Gm cs χ c c = 1 := by
  ext i j
  show col cs χ c (c j) i = _
  rw [col_self cs χ hM hc, Matrix.one_apply]

theorem lab_inj {c : B → B →₀ ℝ} (hc : Lists χ c) : Function.Injective (lab hc) := fun i j h => hc.1 (congrArg Subtype.val h)

theorem q_TTD {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, d j = b.1) (χ' : Bicolouring cs) (a : B → B →₀ ℝ) :
    q χ' a φ = (Gm cs χ' a d).mulVec fun j => φ (lab hd j) := by
  funext i
  show ∑ b, GG cs χ' a i b * φ b = ∑ j, col cs χ' a (d j) i * φ (lab hd j)
  refine (Fintype.sum_of_injective (lab hd) (lab_inj cs χ hd) _ _ (fun b hb => ?_) fun j => rfl).symm
  by_cases h0 : φ b = 0
  · rw [h0, mul_zero]
  · obtain ⟨j, hj⟩ := hφ b h0
    exact absurd ⟨j, Subtype.ext hj⟩ hb

include hM in
theorem q_own {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : Lbl cs → ℝ} (hφ : φ ∈ TTD χ d) : q χ d φ = fun j => φ (lab hd j) := by
  rw [q_TTD cs χ hd hφ.2 χ d, Gm_self cs χ hM hd, Matrix.one_mulVec]

include hM in
/-- the point of the cone of `d` with given coordinates -/
theorem pt_cone {d : B → B →₀ ℝ} (hd : Lists χ d) {y : B → ℝ} (hy : ∀ j, 0 ≤ y j) : ∃ φ : TT χ, φ.1 ∈ TTD χ d ∧ q χ d φ.1 = y := by
  refine ⟨⟨_, (toT_mem cs χ hd hy).1⟩, toT_mem cs χ hd hy, ?_⟩
  rw [q_own cs χ hM hd (toT_mem cs χ hd hy)]
  funext j
  exact vec_apply hd.1 y j

include hM in
theorem cone_of_nonneg {d : B → B →₀ ℝ} (hd : Lists χ d) {φ : TT χ} (h : ∀ i, 0 ≤ q χ d φ.1 i) : φ.1 ∈ TTD χ d := by
  obtain ⟨ψ, h1, h2⟩ := pt_cone cs χ hM hd h
  rwa [q_inj cs χ hM hd h2] at h1

theorem single_TT (b : Lbl cs) : (Pi.single b 1 : Lbl cs → ℝ) ∈ TT χ := by
  refine ⟨fun b' => ?_, fun b1 b2 h1 h2 hne => ?_⟩
  · by_cases h : b' = b
    · subst h; rw [Pi.single_eq_same]; exact zero_le_one
    · rw [Pi.single_eq_of_ne h]
  · have e1 : b1 = b := by by_contra h; exact h1 (Pi.single_eq_of_ne h _)
    have e2 : b2 = b := by by_contra h; exact h2 (Pi.single_eq_of_ne h _)
    exact absurd (e1.trans e2.symm) hne

theorem q_single (a : B → B →₀ ℝ) (b : Lbl cs) (i : B) : q χ a (Pi.single b 1) i = col cs χ a b.1 i := by
  show ∑ b', GG cs χ a i b' * (Pi.single b 1 : Lbl cs → ℝ) b' = _
  rw [Finset.sum_eq_single b (fun b' _ h => by rw [Pi.single_eq_of_ne h, mul_zero]) fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]
  rfl

include hM in
theorem col_perm {a : B → B →₀ ℝ} (ha : Lists χ a) (e : B ≃ B) (y : B →₀ ℝ) (i : B) : col cs χ (a ∘ e) y i = col cs χ a y (e i) := by
  have h := Q_perm cs χ hM ha e (Finsupp.single y 1) i
  unfold Q at h
  rwa [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul] at h

include hM in
theorem q_perm {a : B → B →₀ ℝ} (ha : Lists χ a) (e : B ≃ B) (φ : Lbl cs → ℝ) (i : B) : q χ (a ∘ e) φ i = q χ a φ (e i) :=
  Finset.sum_congr rfl fun b _ => by
    show col cs χ (a ∘ e) b.1 i * φ b = col cs χ a b.1 (e i) * φ b
    rw [col_perm cs χ hM ha]

include hM in
theorem Gm_zero {τ : Finset (B →₀ ℝ)} {a c : B → B →₀ ℝ} (ha : Lists χ a) (hat : Has a τ) {k : B} (hk : a k ∉ τ) {j : B} (hj : c j ∈ τ) : Gm cs χ a c k j = 0 := by
  obtain ⟨m, hm⟩ := hat _ hj
  show col cs χ a (c j) k = 0
  rw [← hm, col_self cs χ hM ha, ite_eq_right]
  rintro rfl
  exact hk (hm ▸ hj)

include hM in
/-- LEMMA 2: the comparison of two charts at the clusters `A`, `C` that contain the labels `τ`. -/
theorem lem2 {τ : Finset (B →₀ ℝ)} {a c : B → B →₀ ℝ} (ha : Lists χ a) (hc : Lists χ c) (hat : Has a τ) (hct : Has c τ) {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ)
    (h : ∀ i, c i ∉ τ → 0 ≤ q χ c φ i) : q χ a φ = (Gm cs χ a c).mulVec (q χ c φ) := by
  refine star_ind cs χ hM (τ := τ) (fun a => q χ a φ = (Gm cs χ a c).mulVec (q χ c φ)) (fun a e ha h => ?_) (fun a a' k hf hk hk' hat hat' h1 => ?_) hc hct ?_ ha hat
  · funext i
    rw [q_perm cs χ hM ha, h]
    exact Finset.sum_congr rfl fun j _ => by
      show col cs χ a (c j) (e i) * _ = col cs χ (a ∘ e) (c j) i * _
      rw [col_perm cs χ hM ha]
  · have ha := hf.1
    have e0 : ∀ i, q χ a φ i = ∑ j, Gm cs χ a c i j * q χ c φ j := fun i => congrFun h1 i
    obtain ⟨m1, m2⟩ := mutq cs χ hM hf hφ
    have m3 := fun j => mutq cs χ hM hf (single_TT cs χ (lab hc j))
    have hs : ∀ (a : B → B →₀ ℝ) i j, qC (GG cs χ a) (Pi.single (lab hc j) 1) i = Gm cs χ a c i j := fun a i j => q_single cs χ a (lab hc j) i
    simp only [hs] at m3
    have key : ∃ r : B → ℝ, ∀ e, e ≠ k → q χ a' φ e = q χ a φ e + r e * q χ a φ k ∧ ∀ j, Gm cs χ a' c e j = Gm cs χ a c e j + r e * Gm cs χ a c k j := by
      rcases row_one cs χ hM ha hc k with h2 | h2
      · refine ⟨mu cs χ a' a k, fun e he => ⟨(m2 e he).1 ?_, fun j => ((m3 j).2 e he).1 (h2 j)⟩⟩
        show 0 ≤ q χ a φ k
        rw [e0]
        refine Finset.sum_nonneg fun j _ => ?_
        by_cases hj : c j ∈ τ
        · rw [Gm_zero cs χ hM ha hat hk hj, zero_mul]
        · exact mul_nonneg (h2 j) (h j hj)
      · refine ⟨mu cs χ a a' k, fun e he => ⟨(m2 e he).2 ?_, fun j => ((m3 j).2 e he).2 (h2 j)⟩⟩
        show q χ a φ k ≤ 0
        rw [e0]
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hj : c j ∈ τ
        · rw [Gm_zero cs χ hM ha hat hk hj, zero_mul]
        · exact mul_nonpos_of_nonpos_of_nonneg (h2 j) (h j hj)
    obtain ⟨r, hr⟩ := key
    funext e
    show q χ a' φ e = ∑ j, Gm cs χ a' c e j * q χ c φ j
    by_cases he : e = k
    · subst he
      have m1' : q χ a' φ e = -q χ a φ e := m1
      rw [m1', e0, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [(m3 j).1, neg_mul]
    · rw [(hr e he).1, e0, e0, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [(hr e he).2 j]; ring
  · rw [Gm_self cs χ hM hc, Matrix.one_mulVec]

theorem q_cont (χ' : Bicolouring cs) (c : B → B →₀ ℝ) : Continuous fun φ : TT χ => q χ' c φ.1 :=
  (qL cs (GG cs χ' c)).continuous_of_finiteDimensional.comp continuous_subtype_val

theorem Ut_open (α : Idx χ) : IsOpen (Ut χ α) := by
  have h : Ut χ α = (⋂ i ∈ α.2, {z | 0 < z.2.1 (lab α.1.2 i)}) ∩ ⋂ i ∈ (Finset.univ \ α.2), {z | 0 < q χ α.1.1 z.1.1 i} := by
    ext z; simp [Ut]
  rw [h]
  refine (isOpen_biInter_finset fun i _ => ?_).inter (isOpen_biInter_finset fun i _ => ?_)
  · exact isOpen_lt continuous_const ((cont_at cs χ _).comp continuous_snd)
  · exact isOpen_lt continuous_const ((continuous_apply i).comp ((q_cont cs χ χ _).comp continuous_fst))

theorem has_of {α : Idx χ} {z : TT χ × TT χ} (hz : z ∈ Ut χ α) {d : B → B →₀ ℝ} (hy : z.2.1 ∈ TTD χ d) : Has d (α.2.image α.1.1) := fun y hy' => by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy'
  exact hy.2 (lab α.1.2 i) (hz.1 i hi).ne'

include hM in
theorem chart_re {α : Idx χ} {z : TT χ × TT χ} (hz : z ∈ Ut χ α) {d : B → B →₀ ℝ} (hd : Lists χ d) (hy : z.2.1 ∈ TTD χ d) :
    q χ d z.1.1 = (Gm cs χ d α.1.1).mulVec (q χ α.1.1 z.1.1) := by
  refine lem2 cs χ hM hd α.1.2 (has_of cs χ hz hy) (fun y hy' => ?_) z.1.2 fun i hi => (hz.2 i fun h => hi (Finset.mem_image_of_mem _ h)).le
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy'
  exact ⟨i, rfl⟩

include hM in
theorem chart_im {c : B → B →₀ ℝ} (hc : Lists χ c) {φ : TT χ} {d : B → B →₀ ℝ} (hd : Lists χ d) (hy : φ.1 ∈ TTD χ d) :
    q χ d φ.1 = (Gm cs χ d c).mulVec (q (QGFan.op χ) c φ.1) := by
  rw [q_TTD cs χ hd hy.2 (QGFan.op χ) c, Matrix.mulVec_mulVec, Gm_op cs χ hM hd hc, Matrix.one_mulVec, q_own cs χ hM hd hy]

include hM in
/-- the chart `w_C` is the chart of the source: if `y` is in the cone of `D`, then `q_D(x) + i q_D(y) = G(D, C) w_C(x, y)` -/
theorem chart_eq {α : Idx χ} {z : TT χ × TT χ} (hz : z ∈ Ut χ α) {d : B → B →₀ ℝ} (hd : Lists χ d) (hy : z.2.1 ∈ TTD χ d) :
    cx (q χ d z.1.1) (q χ d z.2.1) = ((Gm cs χ d α.1.1).map (↑)).mulVec (wm χ α z) := by
  rw [wm, cx_mul, ← chart_re cs χ hM hz hd hy, ← chart_im cs χ hM α.1.2 hd hy]

/-- the chart that belongs to `(x, y) ∈ F(A, supp y)` -/
noncomputable def ix {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) : Idx χ := (⟨a, ha⟩, Finset.univ.filter fun i => 0 < z.2.1 (lab ha i))

theorem ix_mem {a : B → B →₀ ℝ} (ha : Lists χ a) {z : TT χ × TT χ} (h : Fp χ ha z) : z ∈ Ut χ (ix cs χ ha z) := by
  refine ⟨fun i hi => (Finset.mem_filter.1 hi).2, fun i hi => h.2 i ?_⟩
  by_contra h0
  exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, lt_of_le_of_ne (z.2.2.1 _) (Ne.symm h0)⟩)

/-- the support of `y` as a set of roots -/
noncomputable def supp (φ : Lbl cs → ℝ) : Finset (B →₀ ℝ) := (Finset.univ.filter fun b => φ b ≠ 0).image Subtype.val

theorem mem_supp {φ : Lbl cs → ℝ} {y : B →₀ ℝ} : y ∈ supp cs φ ↔ ∃ b : Lbl cs, φ b ≠ 0 ∧ b.1 = y := by simp [supp]

theorem has_supp {φ : Lbl cs → ℝ} {d : B → B →₀ ℝ} (h : ∀ b : Lbl cs, φ b ≠ 0 → ∃ j, d j = b.1) : Has d (supp cs φ) := fun y hy => by
  obtain ⟨b, hb, rfl⟩ := (mem_supp cs).1 hy
  exact h b hb

theorem not_supp {φ : Lbl cs → ℝ} {d : B → B →₀ ℝ} (hd : Lists χ d) {i : B} : d i ∉ supp cs φ ↔ φ (lab hd i) = 0 := by
  rw [mem_supp]; push Not
  constructor
  · intro h; by_contra h0; exact h _ h0 rfl
  · intro h b hb he
    exact hb (by rw [← h]; congr 1; exact Subtype.ext he)

include hM in
/-- PROPOSITION A (i): each point of a set `U(C, B)` is in some `F(A, supp y)`. -/
theorem face {α : Idx χ} {z : TT χ × TT χ} (hz : z ∈ Ut χ α) : ∃ (a : B → B →₀ ℝ) (ha : Lists χ a), Fp χ ha z := by
  obtain ⟨d, hd, hy⟩ := TT_list cs χ z.2.2
  obtain ⟨d', hd', hx⟩ := TT_list cs χ z.1.2
  obtain ⟨a, ha, hat, h1⟩ := adapted cs χ hM (τ := supp cs z.2.1) (trop_ofF cs χ hd' hx) hd (has_supp cs hy.2)
  have hya : z.2.1 ∈ TTD χ a := (TTD_iff cs χ ha).2 ⟨z.2.2.1, fun b hb => hat b.1 ((mem_supp cs).2 ⟨b, hb, rfl⟩)⟩
  refine ⟨a, ha, hya, fun i hi => ?_⟩
  have h2 : 0 ≤ q χ a z.1.1 i := by
    have := h1 i ((not_supp cs χ ha).2 hi)
    rwa [Q_ofF] at this
  refine lt_of_le_of_ne h2 fun h0 => row_ne cs χ hM ha α.1.2 i ?_
  rw [chart_re cs χ hM hz ha hya] at h0
  have h3 : (0 : ℝ) = ∑ j, Gm cs χ a α.1.1 i j * q χ α.1.1 z.1.1 j := h0
  have h4 : ∀ j, j ∈ α.2 → Gm cs χ a α.1.1 i j = 0 := fun j hj =>
    Gm_zero cs χ hM ha hat ((not_supp cs χ ha).2 hi) ((mem_supp cs).2 ⟨lab α.1.2 j, (hz.1 j hj).ne', rfl⟩)
  have h5 : ∀ j, Gm cs χ a α.1.1 i j * q χ α.1.1 z.1.1 j = 0 := by
    rcases row_one cs χ hM ha α.1.2 i with h | h
    · intro j
      refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).1 h3.symm j (Finset.mem_univ j)
      by_cases hj : j ∈ α.2
      · rw [h4 j hj, zero_mul]
      · exact mul_nonneg (h j) (hz.2 j hj).le
    · intro j
      refine (Finset.sum_eq_zero_iff_of_nonpos fun j _ => ?_).1 h3.symm j (Finset.mem_univ j)
      by_cases hj : j ∈ α.2
      · rw [h4 j hj, zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (h j) (hz.2 j hj).le
  intro j
  by_cases hj : j ∈ α.2
  · exact h4 j hj
  · exact (mul_eq_zero.1 (h5 j)).resolve_right (hz.2 j hj).ne'

include hM in
/-- the cocycle rule at a point: `G(D, C) = G(D, A) G(A, C)` if `(x, y) ∈ F(A, supp y) ∩ U(C, B)` and `supp y ⊆ D` -/
theorem cocycle {α : Idx χ} {z : TT χ × TT χ} (hz : z ∈ Ut χ α) {a : B → B →₀ ℝ} (ha : Lists χ a) (h : Fp χ ha z) {d : B → B →₀ ℝ} (hd : Lists χ d)
    (hdy : Has d (supp cs z.2.1)) : Gm cs χ d α.1.1 = Gm cs χ d a * Gm cs χ a α.1.1 := by
  ext i j
  have h1 := lem2 cs χ hM (τ := supp cs z.2.1) hd ha hdy (has_supp cs h.1.2) (single_TT cs χ (lab α.1.2 j)) fun i hi => by
    rw [q_single]
    have hi0 := (not_supp cs χ ha).1 hi
    have h2 := h.2 i hi0
    rw [chart_re cs χ hM hz ha h.1] at h2
    have h3 : (0 : ℝ) < ∑ j, Gm cs χ a α.1.1 i j * q χ α.1.1 z.1.1 j := h2
    rcases row_one cs χ hM ha α.1.2 i with h4 | h4
    · exact h4 j
    · exfalso
      refine absurd h3 (not_lt.2 (Finset.sum_nonpos fun j _ => ?_))
      by_cases hj : j ∈ α.2
      · rw [Gm_zero cs χ hM ha (has_supp cs h.1.2) hi ((mem_supp cs).2 ⟨lab α.1.2 j, (hz.1 j hj).ne', rfl⟩), zero_mul]
      · exact mul_nonpos_of_nonpos_of_nonneg (h4 j) (hz.2 j hj).le
  have h5 := congrFun h1 i
  rw [q_single] at h5
  rw [Matrix.mul_apply]
  refine h5.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [q_single]; rfl

include hM in
/-- PROPOSITION A (iii): if `F(A, supp y)` meets `U(C, B)` in a point, then `w_A = G(A, C) w_C` on `U(A, supp y) ∩ U(C, B)`. -/
theorem trans_face {α : Idx χ} {z : TT χ × TT χ} (hz : z ∈ Ut χ α) {a : B → B →₀ ℝ} (ha : Lists χ a) (h : Fp χ ha z) {z' : TT χ × TT χ} (h1 : z' ∈ Ut χ α)
    (h2 : z' ∈ Ut χ (ix cs χ ha z)) : wm χ (ix cs χ ha z) z' = ((Gm cs χ a α.1.1).map (↑)).mulVec (wm χ α z') := by
  obtain ⟨d, hd, hy⟩ := TT_list cs χ z'.2.2
  have hdy : Has d (supp cs z.2.1) := fun y hy' => by
    obtain ⟨b, hb, rfl⟩ := (mem_supp cs).1 hy'
    obtain ⟨i, hi⟩ := h.1.2 b hb
    have hi' : lab ha i = b := Subtype.ext hi
    have h3 : i ∈ (ix cs χ ha z).2 := Finset.mem_filter.2 ⟨Finset.mem_univ i, by rw [hi']; exact lt_of_le_of_ne (z.2.2.1 _) (Ne.symm hb)⟩
    have h4 := h2.1 i h3
    have h5 : lab (ix cs χ ha z).1.2 i = b := hi'
    rw [h5] at h4
    exact hy.2 b h4.ne'
  have e1 := chart_eq cs χ hM h1 hd hy
  have e2 := chart_eq cs χ hM h2 hd hy
  rw [cocycle cs χ hM hz ha h hd hdy, map_mulc, ← Matrix.mulVec_mulVec] at e1
  exact mulc_inj (Gm_op' cs χ hM hd ha) (e2.symm.trans e1)

/-- a real invertible matrix as a complex linear equivalence -/
noncomputable def mEq {G K : Matrix B B ℝ} (h1 : G * K = 1) (h2 : K * G = 1) : (B → ℂ) ≃ₗ[ℂ] (B → ℂ) :=
  LinearEquiv.ofLinear (G.map ((↑) : ℝ → ℂ)).mulVecLin (K.map ((↑) : ℝ → ℂ)).mulVecLin
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mulc, h1, map_onec, Matrix.one_mulVec, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← map_mulc, h2, map_onec, Matrix.one_mulVec, LinearMap.id_apply])

include hM in
/-- near each common point the transition map of two charts is one invertible real matrix -/
theorem trans_real (α α' : Idx χ) (z : TT χ × TT χ) (h : z ∈ Ut χ α) (h' : z ∈ Ut χ α') :
    ∃ G K : Matrix B B ℝ, G * K = 1 ∧ K * G = 1 ∧ ∀ᶠ z' in 𝓝 z, wm χ α z' = (G.map ((↑) : ℝ → ℂ)).mulVec (wm χ α' z') := by
  obtain ⟨a, ha, hF⟩ := face cs χ hM h
  have i1 := Gm_op cs χ hM ha α.1.2
  have i2 := Gm_op' cs χ hM ha α.1.2
  have i3 := Gm_op cs χ hM ha α'.1.2
  have i4 := Gm_op' cs χ hM ha α'.1.2
  refine ⟨Gm cs (QGFan.op χ) α.1.1 a * Gm cs χ a α'.1.1, Gm cs (QGFan.op χ) α'.1.1 a * Gm cs χ a α.1.1, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Gm cs χ a α'.1.1), i3, Matrix.one_mul, i2]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Gm cs χ a α.1.1), i1, Matrix.one_mul, i4]
  · filter_upwards [(Ut_open cs χ α).mem_nhds h, (Ut_open cs χ α').mem_nhds h', (Ut_open cs χ (ix cs χ ha z)).mem_nhds (ix_mem cs χ ha hF)] with z' h1 h2 h3
    have e1 := trans_face cs χ hM h ha hF h1 h3
    have e2 := trans_face cs χ hM h' ha hF h2 h3
    refine mulc_inj i2 ?_
    rw [← e1, map_mulc, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← map_mulc, i1, map_onec, Matrix.one_mul, ← e2]

/-- `(u, v) ↦ u + i v` -/
noncomputable def cxH : (B → ℝ) × (B → ℝ) ≃ₜ (B → ℂ) where
  toFun p := cx p.1 p.2
  invFun w := (fun i => (w i).re, fun i => (w i).im)
  left_inv p := by ext i <;> simp [cx]
  right_inv w := by funext i; simp [cx, Complex.re_add_im]
  continuous_toFun := continuous_pi fun i => ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_fst)).add
    ((Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul continuous_const))
  continuous_invFun := (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i)).prodMk (continuous_pi fun i => Complex.continuous_im.comp (continuous_apply i))

/-- the chart `q_c` as a homeomorphism -/
noncomputable def hq {c : B → B →₀ ℝ} (hc : Lists χ c) : TT χ ≃ₜ (B → ℝ) := (homeo cs χ hM hc).homeomorph _

theorem hq_apply {c : B → B →₀ ℝ} (hc : Lists χ c) (φ : TT χ) : hq cs χ hM hc φ = q χ c φ.1 := rfl

/-- the chart `q̄_c` as a homeomorphism -/
noncomputable def hqb {c : B → B →₀ ℝ} (hc : Lists χ c) : TT χ ≃ₜ (B → ℝ) :=
  (Homeomorph.setCongr (TT_op cs χ).symm).trans ((homeo cs (QGFan.op χ) hM ((lists_op cs χ).2 hc)).homeomorph _)

/-- the chart `w_C` as a homeomorphism of the whole space -/
noncomputable def wH (α : Idx χ) : (TT χ × TT χ) ≃ₜ (B → ℂ) := ((hq cs χ hM α.1.2).prodCongr (hqb cs χ hM α.1.2)).trans cxH

theorem wH_apply (α : Idx χ) (z : TT χ × TT χ) : wH cs χ hM α z = wm χ α z := rfl

end Op

end CLHALF

namespace CLHALF

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

open Topology Filter

theorem one_sign_zero' {B : Type} [Fintype B] {K u v : B → ℝ} (hs : ∀ j, 0 ≤ K j) (h : ∀ j, 0 < v j ∨ v j = 0 ∧ 0 < u j) (h1 : ∑ j, K j * v j = 0)
    (h2 : ∑ j, K j * u j = 0) (j : B) : K j = 0 := by
  have hv : ∀ j, 0 ≤ v j := fun j => (h j).elim le_of_lt fun h => h.1.ge
  have e1 : ∀ j, K j * v j = 0 := fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hs j) (hv j)).1 h1 j (Finset.mem_univ j)
  have e2 : ∀ j, 0 ≤ K j * u j := fun j => by
    rcases h j with h3 | h3
    · rw [(mul_eq_zero.1 (e1 j)).resolve_right h3.ne', zero_mul]
    · exact mul_nonneg (hs j) h3.2.le
  have e3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => e2 j).1 h2 j (Finset.mem_univ j)
  rcases h j with h3 | h3
  · exact (mul_eq_zero.1 (e1 j)).resolve_right h3.ne'
  · exact (mul_eq_zero.1 e3).resolve_right h3.2.ne'

theorem one_sign_zero {B : Type} [Fintype B] {K u v : B → ℝ} (hs : (∀ j, 0 ≤ K j) ∨ ∀ j, K j ≤ 0) (h : ∀ j, 0 < v j ∨ v j = 0 ∧ 0 < u j) (h1 : ∑ j, K j * v j = 0)
    (h2 : ∑ j, K j * u j = 0) (j : B) : K j = 0 := by
  rcases hs with hs | hs
  · exact one_sign_zero' hs h h1 h2 j
  · have := one_sign_zero' (K := fun j => -K j) (fun j => neg_nonneg.2 (hs j)) h (by simp only [neg_mul, Finset.sum_neg_distrib, h1, neg_zero])
      (by simp only [neg_mul, Finset.sum_neg_distrib, h2, neg_zero]) j
    exact neg_eq_zero.1 this

theorem cx_rot {B : Type} (θ : ℝ) (u v : B → ℝ) :
    cx (Real.cos θ • u - Real.sin θ • v) (Real.sin θ • u + Real.cos θ • v) = Complex.exp (Complex.I * (θ : ℂ)) • cx u v := by
  funext i
  simp only [cx, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  linear_combination (-(Complex.sin θ * (v i : ℂ))) * Complex.I_sq

section Curve

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
/-- LEMMA 4: the chart change from `A` to `D` is the linear map `G(A, D)⁻¹` on the cone `{G(A, D) y - v : y, v ≥ 0}`. -/
theorem lem4 {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {φ : TT χ} {y v : B → ℝ} (hy : ∀ i, 0 ≤ y i) (hv : ∀ i, 0 ≤ v i)
    (h : q χ a φ.1 = (Gm cs χ a d).mulVec y - v) : (Gm cs χ a d).mulVec (q χ d φ.1) = q χ a φ.1 := by
  classical
  have : Finite {c : B → B →₀ ℝ // Lists χ c} := (lists_fin cs χ).to_subtype
  let F : {c : B → B →₀ ℝ // Lists χ c} → (B → ℝ) ≃ₜ (B → ℝ) := fun c => (hq cs χ hM ha).symm.trans (hq cs χ hM c.2)
  have hF : ∀ (c : {c : B → B →₀ ℝ // Lists χ c}) (φ : TT χ), F c (q χ a φ.1) = q χ c.1 φ.1 := fun c φ => by
    show hq cs χ hM c.2 ((hq cs χ hM ha).symm (hq cs χ hM ha φ)) = _
    rw [Homeomorph.symm_apply_apply]; rfl
  have hsur : ∀ w : B → ℝ, ∃ φ : TT χ, q χ a φ.1 = w := fun w => (hq cs χ hM ha).surjective w
  let G : (B → ℝ) ≃ₗ[ℝ] (B → ℝ) := LinearEquiv.ofLinear (Gm cs χ a d).mulVecLin (Gm cs (QGFan.op χ) d a).mulVecLin
    (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Gm_op cs χ hM ha hd, Matrix.one_mulVec, LinearMap.id_apply])
    (LinearMap.ext fun v => by simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Gm_op' cs χ hM ha hd, Matrix.one_mulVec, LinearMap.id_apply])
  have hGa : ∀ y, G y = (Gm cs χ a d).mulVec y := fun _ => rfl
  have hGy : ∀ y : B → ℝ, (∀ i, 0 ≤ y i) → ∃ ψ : TT χ, ψ.1 ∈ TTD χ d ∧ q χ d ψ.1 = y ∧ q χ a ψ.1 = G y := by
    intro y hy
    obtain ⟨ψ, h1, h2⟩ := pt_cone cs χ hM hd hy
    exact ⟨ψ, h1, h2, by rw [hGa, q_TTD cs χ hd h1.2 χ a, ← q_own cs χ hM hd h1, h2]⟩
  have key := linear_piece F ⟨a, ha⟩ ⟨d, hd⟩ ?_ ?_ G ?_ ?_ hy hv
  · rw [hGa y, ← h, hF] at key; exact key
  · intro w
    obtain ⟨φ, rfl⟩ := hsur w
    exact hF ⟨a, ha⟩ φ
  · intro c k
    obtain ⟨c', hf⟩ := flip_exists cs χ hM c.2 k
    refine ⟨⟨c', hf.2.1⟩, mu cs χ c.1 c' k, fun w hw e => ?_⟩
    obtain ⟨φ, rfl⟩ := hsur w
    rw [hF] at hw
    have h1 := mutq cs χ hM hf φ.2
    rw [hF, hF]
    split_ifs with he
    · subst he; exact h1.1
    · exact (h1.2 e he).2 hw
  · intro y hy
    obtain ⟨ψ, -, h2, h3⟩ := hGy y hy
    rw [← h3, hF, h2]
  · intro c y hy h
    obtain ⟨ψ, h1, h2, h3⟩ := hGy y fun i => (hy i).le
    have h4 : ψ.1 ∈ TTD χ c.1 := cone_of_nonneg cs χ hM c.2 fun i => by
      have := h i
      rwa [← h3, hF] at this
    have h5 : ∀ j, ∃ i, c.1 i = d j := fun j => h4.2 (lab hd j) (by
      have := congrFun (q_own cs χ hM hd h1) j
      rw [h2] at this
      rw [← this]; exact (hy j).ne')
    choose f hf using h5
    have hfi : Function.Injective f := fun i j e => hd.1 (by rw [← hf, ← hf, e])
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfi)
    have he : d = c.1 ∘ e := funext fun j => (hf j).symm
    refine ⟨e.symm, fun w i => ?_⟩
    obtain ⟨φ, rfl⟩ := hsur w
    rw [hF, hF]
    have h6 := q_perm cs χ hM c.2 e φ.1 (e.symm i)
    rw [← he, e.apply_symm_apply] at h6
    exact h6.symm

/-- the curve with the coordinates `e^(iθ)(q_A(x) + i q_A(y))` at the cluster `A` -/
noncomputable def cur {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) (θ : ℝ) : TT χ × TT χ :=
  ((hq cs χ hM ha).symm (Real.cos θ • q χ a z.1.1 - Real.sin θ • q χ a z.2.1), (hq cs χ hM ha).symm (Real.sin θ • q χ a z.1.1 + Real.cos θ • q χ a z.2.1))

theorem cur_fst {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) (θ : ℝ) : q χ a (cur cs χ hM ha z θ).1.1 = Real.cos θ • q χ a z.1.1 - Real.sin θ • q χ a z.2.1 :=
  (hq cs χ hM ha).apply_symm_apply _

theorem cur_snd {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) (θ : ℝ) : q χ a (cur cs χ hM ha z θ).2.1 = Real.sin θ • q χ a z.1.1 + Real.cos θ • q χ a z.2.1 :=
  (hq cs χ hM ha).apply_symm_apply _

theorem cur_eq {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) (θ : ℝ) :
    cx (q χ a (cur cs χ hM ha z θ).1.1) (q χ a (cur cs χ hM ha z θ).2.1) = Complex.exp (Complex.I * (θ : ℂ)) • cx (q χ a z.1.1) (q χ a z.2.1) := by
  rw [cur_fst, cur_snd, cx_rot]

theorem cur_cont {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) : Continuous (cur cs χ hM ha z) :=
  ((hq cs χ hM ha).symm.continuous.comp ((Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const))).prodMk
    ((hq cs χ hM ha).symm.continuous.comp ((Real.continuous_sin.smul continuous_const).add (Real.continuous_cos.smul continuous_const)))

theorem cur_zero {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) : cur cs χ hM ha z 0 = z := by
  refine Prod.ext (q_inj cs χ hM ha ?_) (q_inj cs χ hM ha ?_)
  · rw [cur_fst]; simp
  · rw [cur_snd]; simp

theorem cur_quarter {a : B → B →₀ ℝ} (ha : Lists χ a) (z : TT χ × TT χ) (hy : z.2.1 ∈ TTD χ a) : cur cs χ hM ha z (Real.pi / 2) = JH cs χ hM z := by
  refine Prod.ext (q_inj cs χ hM ha ?_) (q_inj cs χ hM ha ?_)
  · rw [cur_fst, JH_apply]
    funext i
    show _ = q χ a (Tf χ z.2.1) i
    rw [q_T cs χ hM ha hy.2, q_own cs χ hM ha hy]
    simp [lab]
  · rw [cur_snd, JH_apply]; simp

include hM in
/-- LEMMA 5: at a cluster `D` with `y_θ` in its cone, the coordinates are `G(A, D)⁻¹ e^(iθ) w`. -/
theorem lem5 {a d : B → B →₀ ℝ} (ha : Lists χ a) (hd : Lists χ d) {z : TT χ × TT χ} (hy : z.2.1 ∈ TTD χ a) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi / 2)
    (hyd : (cur cs χ hM ha z θ).2.1 ∈ TTD χ d) :
    ((Gm cs χ a d).map ((↑) : ℝ → ℂ)).mulVec (cx (q χ d (cur cs χ hM ha z θ).1.1) (q χ d (cur cs χ hM ha z θ).2.1)) =
      cx (q χ a (cur cs χ hM ha z θ).1.1) (q χ a (cur cs χ hM ha z θ).2.1) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have e2 : q χ a (cur cs χ hM ha z θ).2.1 = (Gm cs χ a d).mulVec (q χ d (cur cs χ hM ha z θ).2.1) := by
    rw [q_TTD cs χ hd hyd.2 χ a, q_own cs χ hM hd hyd]
  rw [cx_mul, ← e2]
  congr 1
  refine lem4 cs χ hM ha hd (y := ((Real.sin θ)⁻¹ * Real.cos θ) • q χ d (cur cs χ hM ha z θ).2.1) (v := (Real.sin θ)⁻¹ • q χ a z.2.1) (fun i => ?_) (fun i => ?_) ?_
  · rw [q_own cs χ hM hd hyd]
    exact mul_nonneg (mul_nonneg (inv_nonneg.2 hs.le) hc) (hyd.1.1 _)
  · rw [q_own cs χ hM ha hy]
    exact mul_nonneg (inv_nonneg.2 hs.le) (hy.1.1 _)
  · rw [Matrix.mulVec_smul, ← e2, cur_fst, cur_snd]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    have h2 : (Real.sin θ)⁻¹ * Real.sin θ = 1 := inv_mul_cancel₀ hs.ne'
    have h3 := Real.sin_sq_add_cos_sq θ
    linear_combination (-(Real.cos θ * q χ a z.1.1 i) + q χ a z.2.1 i * Real.sin θ) * h2 - q χ a z.2.1 i * (Real.sin θ)⁻¹ * h3

include hM in
/-- PROPOSITION B (i): the curve stays in `S` -/
theorem cur_S {a : B → B →₀ ℝ} (ha : Lists χ a) {z : TT χ × TT χ} (h : Fp χ ha z) {θ0 : ℝ} (h0 : 0 < θ0) (h1 : θ0 < Real.pi / 2) :
    ∃ (c : B → B →₀ ℝ) (hc : Lists χ c), Fp χ hc (cur cs χ hM ha z θ0) := by
  have : Finite {c : B → B →₀ ℝ // Lists χ c} := (lists_fin cs χ).to_subtype
  have h2 : ∃ c : {c : B → B →₀ ℝ // Lists χ c}, ∃ᶠ θ in 𝓝[>] θ0, (cur cs χ hM ha z θ).2.1 ∈ TTD χ c.1 := by
    by_contra hcon
    have hc' : ∀ c : {c : B → B →₀ ℝ // Lists χ c}, ∀ᶠ θ in 𝓝[>] θ0, (cur cs χ hM ha z θ).2.1 ∉ TTD χ c.1 := fun c => not_frequently.1 fun h => hcon ⟨c, h⟩
    obtain ⟨θ, hθ⟩ := (eventually_all.2 hc').exists
    obtain ⟨d, hd, hy⟩ := TT_list cs χ (cur cs χ hM ha z θ).2.2
    exact hθ ⟨d, hd⟩ hy
  obtain ⟨⟨c, hc⟩, hfr⟩ := h2
  have hcl : IsClosed {θ | (cur cs χ hM ha z θ).2.1 ∈ TTD χ c} := (TTD_closed cs χ hc).preimage (continuous_subtype_val.comp (continuous_snd.comp (cur_cont cs χ hM ha z)))
  have hy0 : (cur cs χ hM ha z θ0).2.1 ∈ TTD χ c := isClosed_iff_frequently.1 hcl θ0 (hfr.filter_mono nhdsWithin_le_nhds)
  have hlt : ∀ᶠ θ in 𝓝[>] θ0, θ < Real.pi / 2 := (gt_mem_nhds h1 : ∀ᶠ θ in 𝓝 θ0, θ < Real.pi / 2).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := (hfr.and_eventually (hlt.and self_mem_nhdsWithin)).exists
  have hθ2' : θ0 < θ := hθ2
  have L0 := lem5 cs χ hM ha hc h.1 h0 h1.le hy0
  have L1 := lem5 cs χ hM ha hc h.1 (h0.trans hθ2') hθ1.le hθ
  have E : cx (q χ c (cur cs χ hM ha z θ).1.1) (q χ c (cur cs χ hM ha z θ).2.1) =
      Complex.exp (Complex.I * ((θ - θ0 : ℝ) : ℂ)) • cx (q χ c (cur cs χ hM ha z θ0).1.1) (q χ c (cur cs χ hM ha z θ0).2.1) := by
    refine mulc_inj (Gm_op' cs χ hM ha hc) ?_
    rw [Matrix.mulVec_smul, L0, L1, cur_eq, cur_eq, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [← cx_rot] at E
  have E2 := (cx_inj E).2
  refine ⟨c, hc, hy0, fun i hi => ?_⟩
  have hr0 : q χ c (cur cs χ hM ha z θ0).2.1 i = 0 := by rw [q_own cs χ hM hc hy0]; exact hi
  have hge : 0 ≤ q χ c (cur cs χ hM ha z θ0).1.1 i := by
    have e3 := congrFun E2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr0, mul_zero, add_zero] at e3
    have e4 : 0 ≤ q χ c (cur cs χ hM ha z θ).2.1 i := by rw [q_own cs χ hM hc hθ]; exact hθ.1.1 _
    rw [e3] at e4
    exact nonneg_of_mul_nonneg_right e4 (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  refine lt_of_le_of_ne hge fun hz => ?_
  rw [cx_mul, cur_fst, cur_snd] at L0
  obtain ⟨g1, g2⟩ := cx_inj L0
  set p0 := q χ c (cur cs χ hM ha z θ0).1.1
  set r0 := q χ c (cur cs χ hM ha z θ0).2.1
  have hsc := Real.sin_sq_add_cos_sq θ0
  have hu : q χ a z.1.1 = (Gm cs χ a c).mulVec (Real.cos θ0 • p0 + Real.sin θ0 • r0) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, g1, g2]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (-(q χ a z.1.1 j)) * hsc
  have hv : q χ a z.2.1 = (Gm cs χ a c).mulVec (Real.cos θ0 • r0 - Real.sin θ0 • p0) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, g1, g2]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (-(q χ a z.2.1 j)) * hsc
  have ku : (Gm cs (QGFan.op χ) c a).mulVec (q χ a z.1.1) i = 0 := by
    rw [hu, Matrix.mulVec_mulVec, Gm_op' cs χ hM ha hc, Matrix.one_mulVec]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hr0, ← hz]; ring
  have kv : (Gm cs (QGFan.op χ) c a).mulVec (q χ a z.2.1) i = 0 := by
    rw [hv, Matrix.mulVec_mulVec, Gm_op' cs χ hM ha hc, Matrix.one_mulVec]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hr0, ← hz]; ring
  refine row_ne cs (QGFan.op χ) hM ((lists_op cs χ).2 hc) ((lists_op cs χ).2 ha) i fun j => ?_
  refine one_sign_zero (K := fun j => Gm cs (QGFan.op χ) c a i j) (u := q χ a z.1.1) (v := q χ a z.2.1) (row_one cs (QGFan.op χ) hM ((lists_op cs χ).2 hc) ((lists_op cs χ).2 ha) i) (fun j => ?_) kv ku j
  rw [q_own cs χ hM ha h.1]
  rcases (h.1.1.1 (lab ha j)).eq_or_lt with h3 | h3
  · exact Or.inr ⟨h3.symm, h.2 j h3.symm⟩
  · exact Or.inl h3

include hM in
/-- the points of `S` -/
theorem CS_iff (z : TT χ × TT χ) : z ∈ CS χ ↔ ∃ α : Idx χ, z ∈ Ut χ α := by
  constructor
  · rintro ⟨c, hc, h⟩
    have h1 : ∀ i, 0 < q χ c z.2.1 i ∨ q χ c z.2.1 i = 0 ∧ 0 < q χ c z.1.1 i := fun i => (mem_Hhalf _ _).1 (h i)
    have h2 : z.2.1 ∈ TTD χ c := cone_of_nonneg cs χ hM hc fun i => (h1 i).elim le_of_lt fun h => h.1.ge
    refine ⟨ix cs χ hc z, ix_mem cs χ hc ⟨h2, fun i hi => ?_⟩⟩
    have h3 := h1 i
    rw [q_own cs χ hM hc h2] at h3
    exact (h3.resolve_left (by show ¬0 < z.2.1 (lab hc i); rw [hi]; exact lt_irrefl _)).2
  · rintro ⟨α, h⟩
    obtain ⟨a, ha, hF⟩ := face cs χ hM h
    refine ⟨a, ha, fun i => (mem_Hhalf _ _).2 ?_⟩
    rw [q_own cs χ hM ha hF.1]
    rcases (hF.1.1.1 (lab ha i)).eq_or_lt with h3 | h3
    · exact Or.inr ⟨h3.symm, hF.2 i h3.symm⟩
    · exact Or.inl h3

include hM in
/-- PROPOSITION B (ii): the curve is an integral curve of `i E` on `[0, π/2]` -/
theorem cur_loc (hJ : ∀ z ∈ CS χ, JH cs χ hM z ∈ CS χ) {a : B → B →₀ ℝ} (ha : Lists χ a) {z : TT χ × TT χ} (h : Fp χ ha z) :
    Loc (Ut χ) (wH cs χ hM) Complex.I (Set.Icc 0 (Real.pi / 2)) (cur cs χ hM ha z) := by
  have hfin : Finite {c : B → B →₀ ℝ // Lists χ c} := (lists_fin cs χ).to_subtype
  have hz : z ∈ CS χ := (CS_iff cs χ hM z).2 ⟨_, ix_mem cs χ ha h⟩
  intro θ0 hθ0
  have hS : ∃ (c : B → B →₀ ℝ) (hc : Lists χ c), Fp χ hc (cur cs χ hM ha z θ0) := by
    rcases hθ0.1.eq_or_lt with h0 | h0
    · rw [← h0, cur_zero]; exact ⟨a, ha, h⟩
    rcases hθ0.2.eq_or_lt with h1 | h1
    · rw [h1, cur_quarter cs χ hM ha z h.1]
      obtain ⟨α, hα⟩ := (CS_iff cs χ hM _).1 (hJ z hz)
      exact face cs χ hM hα
    · exact cur_S cs χ hM ha h h0 h1
  obtain ⟨c, hc, hF⟩ := hS
  set α := ix cs χ hc (cur cs χ hM ha z θ0) with hα
  have hm : cur cs χ hM ha z θ0 ∈ Ut χ α := ix_mem cs χ hc hF
  refine ⟨α, hm, ?_⟩
  have hU : ∀ᶠ θ in 𝓝[Set.Icc 0 (Real.pi / 2)] θ0, cur cs χ hM ha z θ ∈ Ut χ α :=
    ((cur_cont cs χ hM ha z).continuousAt.eventually ((Ut_open cs χ α).mem_nhds hm)).filter_mono nhdsWithin_le_nhds
  let E : {c : B → B →₀ ℝ // Lists χ c} → Set ℝ := fun d => {θ | ((Gm cs χ a d.1 * Gm cs χ d.1 c).map ((↑) : ℝ → ℂ)).mulVec (wm χ α (cur cs χ hM ha z θ)) =
    Complex.exp (Complex.I * (θ : ℂ)) • cx (q χ a z.1.1) (q χ a z.2.1)}
  have hEcl : ∀ d, IsClosed (E d) := fun d => by
    refine isClosed_eq ?_ ?_
    · exact ((Gm cs χ a d.1 * Gm cs χ d.1 c).map ((↑) : ℝ → ℂ)).mulVecLin.continuous_of_finiteDimensional.comp ((wH cs χ hM α).continuous.comp (cur_cont cs χ hM ha z))
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul continuous_const
  have hEm : ∀ (d : {c : B → B →₀ ℝ // Lists χ c}) θ, 0 < θ → θ ≤ Real.pi / 2 → cur cs χ hM ha z θ ∈ Ut χ α → (cur cs χ hM ha z θ).2.1 ∈ TTD χ d.1 → θ ∈ E d := by
    intro d θ h1 h2 h3 h4
    show ((Gm cs χ a d.1 * Gm cs χ d.1 c).map ((↑) : ℝ → ℂ)).mulVec (wm χ α (cur cs χ hM ha z θ)) = _
    rw [map_mulc, ← Matrix.mulVec_mulVec]
    have e1 := chart_eq cs χ hM h3 d.2 h4
    have e2 := lem5 cs χ hM ha d.2 h.1 h1 h2 h4
    rw [cur_eq, e1] at e2
    exact e2
  have hd : ∀ᶠ θ in 𝓝[Set.Icc 0 (Real.pi / 2)] θ0, ∀ d : {c : B → B →₀ ℝ // Lists χ c}, (cur cs χ hM ha z θ).2.1 ∈ TTD χ d.1 → 0 < θ → θ ∈ E d ∧ θ0 ∈ E d := by
    refine eventually_all.2 fun d => ?_
    by_cases h0 : θ0 ∈ E d
    · filter_upwards [hU, self_mem_nhdsWithin] with θ h1 h2 h3 h4
      exact ⟨hEm d θ h4 h2.2 h1 h3, h0⟩
    · have h5 : ∀ᶠ θ in 𝓝[Set.Icc 0 (Real.pi / 2)] θ0, θ ∉ E d := nhdsWithin_le_nhds ((hEcl d).isOpen_compl.mem_nhds h0)
      filter_upwards [hU, self_mem_nhdsWithin, h5] with θ h1 h2 h5 h3 h4
      exact absurd (hEm d θ h4 h2.2 h1 h3) h5
  have h0 : ∀ᶠ θ in 𝓝[Set.Icc 0 (Real.pi / 2)] θ0, θ = θ0 ∨ 0 < θ := by
    rcases hθ0.1.eq_or_lt with h0 | h0
    · filter_upwards [self_mem_nhdsWithin] with θ h2
      rcases h2.1.eq_or_lt with h3 | h3
      · exact Or.inl (h3.symm.trans h0)
      · exact Or.inr h3
    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h0)] with θ h2
      exact Or.inr h2
  filter_upwards [hd, h0] with θ h1 h2
  show wm χ α (cur cs χ hM ha z θ) = Complex.exp (Complex.I * ((θ - θ0 : ℝ) : ℂ)) • wm χ α (cur cs χ hM ha z θ0)
  rcases h2 with rfl | h2
  · simp
  · obtain ⟨d, hd, hy⟩ := TT_list cs χ (cur cs χ hM ha z θ).2.2
    obtain ⟨e1, e2⟩ := h1 ⟨d, hd⟩ hy h2
    have e1' : ((Gm cs χ a d * Gm cs χ d c).map ((↑) : ℝ → ℂ)).mulVec (wm χ α (cur cs χ hM ha z θ)) = Complex.exp (Complex.I * (θ : ℂ)) • cx (q χ a z.1.1) (q χ a z.2.1) := e1
    have e2' : ((Gm cs χ a d * Gm cs χ d c).map ((↑) : ℝ → ℂ)).mulVec (wm χ α (cur cs χ hM ha z θ0)) = Complex.exp (Complex.I * (θ0 : ℂ)) • cx (q χ a z.1.1) (q χ a z.2.1) := e2
    have hinv : (Gm cs (QGFan.op χ) c d * Gm cs (QGFan.op χ) d a) * (Gm cs χ a d * Gm cs χ d c) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Gm cs (QGFan.op χ) d a), Gm_op' cs χ hM ha hd, Matrix.one_mul, Gm_op' cs χ hM hd hc]
    refine mulc_inj hinv ?_
    rw [Matrix.mulVec_smul, e1', e2', smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring

/-- `(x, y) ↦ (e^r x, e^r y)` -/
noncomputable def sc (r : ℝ) (φ : TT χ) : TT χ := ⟨fun b => Real.exp r * φ.1 b, fun b => mul_nonneg (Real.exp_pos r).le (φ.2.1 b),
  fun b b' h h' hne => φ.2.2 b b' (fun e => h (by simp only [e, mul_zero])) (fun e => h' (by simp only [e, mul_zero])) hne⟩

theorem q_sc (χ' : Bicolouring cs) (c : B → B →₀ ℝ) (r : ℝ) (φ : TT χ) : q χ' c (sc cs χ r φ).1 = Real.exp r • q χ' c φ.1 :=
  (qL cs (GG cs χ' c)).map_smul (Real.exp r) φ.1

theorem wm_sc (r : ℝ) (α : Idx χ) (z : TT χ × TT χ) : wm χ α (sc cs χ r z.1, sc cs χ r z.2) = Complex.exp (r : ℂ) • wm χ α z := by
  unfold wm
  rw [q_sc, q_sc, ← Complex.ofReal_exp]
  funext i
  simp only [cx, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

theorem Ut_sc (r : ℝ) (α : Idx χ) (z : TT χ × TT χ) (h : z ∈ Ut χ α) : (sc cs χ r z.1, sc cs χ r z.2) ∈ Ut χ α := by
  refine ⟨fun i hi => mul_pos (Real.exp_pos r) (h.1 i hi), fun i hi => ?_⟩
  show 0 < q χ α.1.1 (sc cs χ r z.1).1 i
  rw [q_sc]
  exact mul_pos (Real.exp_pos r) (h.2 i hi)

include hM in
theorem trans_eq (α α' : Idx χ) (z : TT χ × TT χ) (h : z ∈ Ut χ α) (h' : z ∈ Ut χ α') :
    ∃ L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ), ∀ᶠ z' in 𝓝 z, wH cs χ hM α z' = L (wH cs χ hM α' z') := by
  obtain ⟨G, K, h1, h2, h3⟩ := trans_real cs χ hM α α' z h h'
  exact ⟨mEq h1 h2, h3⟩

/-- the half shift as a permutation of `S` -/
noncomputable def JS (hJ : ∀ z, z ∈ CS χ ↔ JH cs χ hM z ∈ CS χ) : Equiv.Perm (CS χ) := (JH cs χ hM).toEquiv.subtypeEquiv hJ

include hM in
/-- the flow of the Euler field on `S` exists, and the time `π i/2` map is the half shift -/
theorem flow_main (hJ : ∀ z, z ∈ CS χ ↔ JH cs χ hM z ∈ CS χ) : ∃ act : ℂ → CS χ → CS χ, IsFlow (Ut χ) (wm χ) (CS χ) act ∧
    (∀ s α α' (p : CS χ), p.1 ∈ Ut χ α → (act s p).1 ∈ Ut χ α' → ∃ L : (B → ℂ) ≃ₗ[ℂ] (B → ℂ), ∀ᶠ p' in 𝓝 p, wm χ α' (act s p').1 = L (wm χ α p'.1)) ∧
    (∀ p, (act (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) p).1 = JH cs χ hM p.1) ∧
    ∀ (p : CS χ) (a : B → B →₀ ℝ) (ha : Lists χ a), Fp χ ha p.1 → ∀ θ ∈ Set.Icc 0 (Real.pi / 2), (act ((θ : ℂ) * Complex.I) p).1 = cur cs χ hM ha p.1 θ := by
  have hQ : ∀ p : CS χ, ∃ c : ℝ → TT χ × TT χ, c 0 = p ∧ c (Real.pi / 2) = JS cs χ hM hJ p ∧ Loc (Ut χ) (wH cs χ hM) Complex.I (Set.Icc 0 (Real.pi / 2)) c := by
    intro p
    obtain ⟨α, hα⟩ := (CS_iff cs χ hM _).1 p.2
    obtain ⟨a, ha, hF⟩ := face cs χ hM hα
    exact ⟨cur cs χ hM ha p.1, cur_zero cs χ hM ha p.1, cur_quarter cs χ hM ha p.1 hF.1, cur_loc cs χ hM (fun z hz => (hJ z).1 hz) ha hF⟩
  obtain ⟨act, h1, h2, h3, h4⟩ := flow_exists (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) (fun r z => (sc cs χ r z.1, sc cs χ r z.2)) (fun r α z => wm_sc cs χ r α z)
    (fun r α z h => Ut_sc cs χ r α z h) (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2) (JS cs χ hM hJ) hQ
  refine ⟨act, h1, h2, fun p => ?_, fun p a ha hF θ hθ => h4 p _ (cur_zero cs χ hM ha p.1) (cur_loc cs χ hM (fun z hz => (hJ z).1 hz) ha hF) θ hθ⟩
  have := congrArg Subtype.val (h3 p)
  exact this

end Curve

end CLHALF

namespace CLHALF

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

open Topology Filter

section Zed

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem act_rot (g : W) (θ : ℝ) (v : (B →₀ ℝ) × (B →₀ ℝ)) : CLSTAB.act cs g (ROTCM.rotL B θ v) = ROTCM.rotL B θ (CLSTAB.act cs g v) := by
  unfold CLSTAB.act
  rw [ROTCM.rotL_apply, ROTCM.rotL_apply, LinearMap.prodMap_apply, LinearMap.prodMap_apply]
  simp only [map_sub, map_add, map_smul]

theorem smul_zc (g : W) (θ : ℝ) (e : VC cs) : g • zc cs θ e = zc cs θ (g • e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  unfold zc
  rw [LinearEquiv.symm_apply_apply, smul_toVC, smul_toVC, LinearEquiv.symm_apply_apply, act_rot]

theorem zc_inj {θ : ℝ} {e e' : VC cs} (h : zc cs θ e = zc cs θ e') : e = e' := by
  have h1 := congrArg (zc cs (-θ)) h
  rwa [← zc_add, ← zc_add, neg_add_cancel, zc_zero, zc_zero] at h1

theorem reg_zc (θ : ℝ) (e : VC cs) : zc cs θ e ∈ Reg cs ↔ e ∈ Reg cs := by
  constructor
  · intro h t ht he
    exact h t ht (by rw [smul_zc, he])
  · intro h t ht he
    exact h t ht (zc_inj cs (by rw [← smul_zc, he]))

include hM in
theorem S_iff (x y : TT χ) : (q χ O x.1, q χ O y.1) ∈ CLCHART.S (v0 χ) ↔ (x, y) ∈ CS χ := by
  obtain ⟨d, hd, h1⟩ := TT_list cs χ x.2
  obtain ⟨d', hd', h2⟩ := TT_list cs χ y.2
  have h := CLCHART.mem_S cs χ hM (trop_ofF cs χ hd h1) (trop_ofF cs χ hd' h2)
  simp only [Q_ofF] at h
  refine h.trans (exists_congr fun c => and_congr_right fun _ => forall_congr' fun i => ?_)
  exact (mem_Hhalf _ _).symm

variable {k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {ω : B → B →₀ ℝ} (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k)

variable {p : VC cs → (B → ℝ) × (B → ℝ)} (hp : IsForget cs χ k p)

noncomputable def PP (p : VC cs → (B → ℝ) × (B → ℝ)) (e : VC cs) : TT χ × TT χ := ((hq cs χ hM (lists_O cs χ)).symm (p e).1, (hq cs χ hM (lists_O cs χ)).symm (p e).2)

theorem PP_eq (p : VC cs → (B → ℝ) × (B → ℝ)) (e : VC cs) : p e = (q χ O (PP cs χ hM p e).1.1, q χ O (PP cs χ hM p e).2.1) :=
  Prod.ext ((hq cs χ hM (lists_O cs χ)).apply_symm_apply _).symm ((hq cs χ hM (lists_O cs χ)).apply_symm_apply _).symm

include hω hk hp in
theorem PP_surj (z : TT χ × TT χ) : ∃ e, PP cs χ hM p e = z := by
  obtain ⟨e, he⟩ := (main_top cs χ hM hω hk hp).2.2 (q χ O z.1.1, q χ O z.2.1)
  rw [PP_eq cs χ hM p e] at he
  exact ⟨e, Prod.ext (q_inj cs χ hM (lists_O cs χ) (congrArg Prod.fst he)) (q_inj cs χ hM (lists_O cs χ) (congrArg Prod.snd he))⟩

include hω hk hp in
theorem PP_reg (e : VC cs) : PP cs χ hM p e ∈ CS χ ↔ e ∈ Reg cs := by
  rw [← (preimage_S cs χ hM hω hk hp e).1, PP_eq cs χ hM p e]
  exact (S_iff cs χ hM _ _).symm

local notation "θ₀" => (Real.pi / ((χ.order : ℝ) + 2))

include hω hk hp in
theorem PP_half (e : VC cs) : PP cs χ hM p (zc cs (-θ₀) e) = JH cs χ hM (PP cs χ hM p e) := half_shift cs χ hM hω hk hp (PP_eq cs χ hM p) e

include hM in
theorem ex_forget : ∃ (ω : B → B →₀ ℝ) (k : (B →₀ ℝ) → ZMod (2 * (χ.order + 2))) (p : VC cs → (B → ℝ) × (B → ℝ)), IsFundamentalWeights M ω ∧ IsDecoration cs χ k ∧ IsForget cs χ k p := by
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hM χ
  obtain ⟨p, hp, -⟩ := forget_unique cs χ hM hω hk
  exact ⟨ω, k, p, hω, hk, hp⟩

/-- STATEMENT (3), first part: `J(S) = S` -/
theorem J_S (z : TT χ × TT χ) : z ∈ CS χ ↔ JH cs χ hM z ∈ CS χ := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  obtain ⟨e, rfl⟩ := PP_surj cs χ hM hω hk hp z
  rw [← PP_half cs χ hM hω hk hp, PP_reg cs χ hM hω hk hp, PP_reg cs χ hM hω hk hp, reg_zc]

theorem J_pow (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (hp : IsForget cs χ k p) (n : ℕ) (e : VC cs) :
    PP cs χ hM p (zc cs (-(n * θ₀)) e) = ((JH cs χ hM).toEquiv ^ n : Equiv.Perm (TT χ × TT χ)) (PP cs χ hM p e) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, neg_zero, zc_zero, pow_zero]; rfl
  | succ n ih =>
    have h1 : -(((n + 1 : ℕ) : ℝ) * θ₀) = -θ₀ + -(n * θ₀) := by push_cast; ring
    rw [h1, zc_add, PP_half cs χ hM hω hk hp, ih, pow_succ']; rfl

theorem PP_fibre (hω : IsFundamentalWeights M ω) (hk : IsDecoration cs χ k) (hp : IsForget cs χ k p) (u v : VC cs) : PP cs χ hM p u = PP cs χ hM p v ↔ ∃ g : W, g • v = u := by
  rw [← fibres cs χ hM hω hk hp u v]
  constructor
  · intro h; rw [PP_eq cs χ hM p u, PP_eq cs χ hM p v, h]
  · intro h; unfold PP; rw [h]

/-- the rotation as a linear map -/
noncomputable def zcL (θ : ℝ) : VC cs →ₗ[ℝ] VC cs := (toVC cs).toLinearMap ∘ₗ ROTCM.rotL B θ ∘ₗ (toVC cs).symm.toLinearMap

include hM in
/-- `J^n = 1` if and only if `ζ^(-n)` is in `W` -/
theorem J_pow_one (n : ℕ) : ((JH cs χ hM).toEquiv ^ n : Equiv.Perm (TT χ × TT χ)) = 1 ↔ ∃ g : W, ∀ e : VC cs, g • e = zc cs (-(n * θ₀)) e := by
  obtain ⟨ω, k, p, hω, hk, hp⟩ := ex_forget cs χ hM
  constructor
  · intro h
    have h1 : ∀ e : VC cs, ∃ g : W, g • e = zc cs (-(n * θ₀)) e := fun e => by
      rw [← PP_fibre cs χ hM hω hk hp, J_pow cs χ hM hω hk hp, h]; rfl
    have h2 : ⋃ g : W, ((LinearMap.eqLocus (rho cs g) (zcL cs (-(n * θ₀))) : Submodule ℝ (VC cs)) : Set (VC cs)) = Set.univ := by
      refine Set.eq_univ_of_forall fun e => ?_
      obtain ⟨g, hg⟩ := h1 e
      exact Set.mem_iUnion.2 ⟨g, hg⟩
    obtain ⟨g, hg⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h2
    refine ⟨g, fun e => ?_⟩
    have h3 : e ∈ LinearMap.eqLocus (rho cs g) (zcL cs (-(n * θ₀))) := by rw [hg]; exact Submodule.mem_top
    exact h3
  · rintro ⟨g, hg⟩
    refine Equiv.ext fun z => ?_
    obtain ⟨e, rfl⟩ := PP_surj cs χ hM hω hk hp z
    rw [← J_pow cs χ hM hω hk hp, ← hg]
    exact (PP_fibre cs χ hM hω hk hp _ _).2 ⟨g, rfl⟩

include hM in
theorem zc_real {n : ℕ} {g : W} (hg : ∀ e : VC cs, g • e = zc cs (-(n * θ₀)) e) : (χ.order + 2) ∣ n := by
  obtain ⟨i⟩ := hM.1
  have h1 := hg (toVC cs (simpleRoot i, 0))
  unfold zc at h1
  rw [smul_toVC, LinearEquiv.symm_apply_apply] at h1
  have h2 := congrArg Prod.snd ((toVC cs).injective h1)
  unfold CLSTAB.act at h2
  rw [LinearMap.prodMap_apply, ROTCM.rotL_apply] at h2
  simp only [map_zero, smul_zero, add_zero] at h2
  have h3 := DFunLike.congr_fun h2 i
  simp [simpleRoot] at h3
  have hh : (0 : ℝ) < (χ.order : ℝ) + 2 := by positivity
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h3
  have h4 : (m : ℝ) * ((χ.order : ℝ) + 2) = n := by
    have h5 : (m : ℝ) * ((χ.order : ℝ) + 2) * Real.pi = n * Real.pi := by
      rw [mul_right_comm, hm]; field_simp
    exact mul_right_cancel₀ Real.pi_ne_zero h5
  have h6 : (m : ℤ) * ((χ.order + 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast h4
  exact Int.natCast_dvd_natCast.1 ⟨m, by rw [← h6, mul_comm]⟩

theorem zc_neg (v : (B →₀ ℝ) × (B →₀ ℝ)) {φ : ℝ} (hc : Real.cos φ = -1) (hs : Real.sin φ = 0) : zc cs φ (toVC cs v) = toVC cs (-v) := by
  unfold zc
  rw [LinearEquiv.symm_apply_apply, ROTCM.rotL_apply, hc, hs]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

include hM in
theorem J_h : ((JH cs χ hM).toEquiv ^ (χ.order + 2) : Equiv.Perm (TT χ × TT χ)) = 1 ↔ ∃ g : W, ∀ v : B →₀ ℝ, σ g v = -v := by
  rw [J_pow_one cs χ hM]
  have hh : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  have e1 : -(((χ.order + 2 : ℕ) : ℝ) * θ₀) = -Real.pi := by push_cast; field_simp
  rw [e1]
  have hz : ∀ v, zc cs (-Real.pi) (toVC cs v) = toVC cs (-v) := fun v => zc_neg cs v (by rw [Real.cos_neg, Real.cos_pi]) (by rw [Real.sin_neg, Real.sin_pi, neg_zero])
  refine exists_congr fun g => ⟨fun h v => ?_, fun h e => ?_⟩
  · have h1 := h (toVC cs (v, 0))
    rw [smul_toVC, hz] at h1
    exact congrArg Prod.fst ((toVC cs).injective h1)
  · obtain ⟨v, rfl⟩ := (toVC cs).surjective e
    rw [smul_toVC, hz]
    congr 1
    exact Prod.ext (h v.1) (h v.2)

include hM in
theorem J_2h : ((JH cs χ hM).toEquiv ^ (2 * (χ.order + 2)) : Equiv.Perm (TT χ × TT χ)) = 1 := by
  rw [J_pow_one cs χ hM]
  have hh : ((χ.order : ℝ) + 2) ≠ 0 := by positivity
  have e1 : -(((2 * (χ.order + 2) : ℕ) : ℝ) * θ₀) = -Real.pi + -Real.pi := by push_cast; field_simp; ring
  have hz : ∀ v, zc cs (-Real.pi) (toVC cs v) = toVC cs (-v) := fun v => zc_neg cs v (by rw [Real.cos_neg, Real.cos_pi]) (by rw [Real.sin_neg, Real.sin_pi, neg_zero])
  refine ⟨1, fun e => ?_⟩
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  rw [e1, zc_add, hz, hz, neg_neg, one_smul]

open Classical in
/-- STATEMENT (3), second part: the order of `J` is `h + 2` if `-1 ∈ W`, and `2(h + 2)` if not -/
theorem J_order : orderOf ((JH cs χ hM).toEquiv : Equiv.Perm (TT χ × TT χ)) = if ∃ g : W, ∀ v : B →₀ ℝ, σ g v = -v then χ.order + 2 else 2 * (χ.order + 2) := by
  have h1 : (χ.order + 2) ∣ orderOf ((JH cs χ hM).toEquiv : Equiv.Perm (TT χ × TT χ)) := by
    obtain ⟨g, hg⟩ := (J_pow_one cs χ hM _).1 (pow_orderOf_eq_one ((JH cs χ hM).toEquiv : Equiv.Perm (TT χ × TT χ)))
    exact zc_real cs χ hM hg
  split_ifs with h
  · exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((J_h cs χ hM).2 h)) h1
  · have h2 := orderOf_dvd_of_pow_eq_one (J_2h cs χ hM)
    obtain ⟨m, hm⟩ := h1
    have hpos : 0 < χ.order + 2 := by omega
    rw [hm, mul_comm 2] at h2
    have h3 : m ∣ 2 := Nat.dvd_of_mul_dvd_mul_left hpos h2
    rcases (Nat.dvd_prime Nat.prime_two).1 h3 with h4 | h4
    · exfalso
      refine h ((J_h cs χ hM).1 ?_)
      have h5 := pow_orderOf_eq_one ((JH cs χ hM).toEquiv : Equiv.Perm (TT χ × TT χ))
      rwa [hm, h4, mul_one] at h5
    · rw [hm, h4, mul_comm]

end Zed

end CLHALF

namespace CLHALF

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

section TT

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

local notation "σ" => F16.CoxeterSystem.geometricRepresentation cs

theorem form_coord (k : B) (v : B →₀ ℝ) : F16.CoxeterMatrix.geometricForm M (simpleRoot k) v = ∑ l, v l * -Real.cos (Real.pi / M k l) := by
  conv_lhs => rw [← Finsupp.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold simpleRoot
  rw [F16.Glue.geometricForm_single_single, one_mul]

/-- the sign of a colour in `v₀` -/
theorem prod_coord {b : Bool} {k : B} (hk : χ.colour k = b) (v : B →₀ ℝ) : σ (χ.prod b) v k = -v k + (if b = false then 1 else -1) * ∑ l, v0 χ k l * v l := by
  rw [F49.BaseApi.prod_apply16, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · rw [Finsupp.smul_apply]
    have h1 : (simpleRoot k : B →₀ ℝ) k = 1 := by simp [simpleRoot]
    rw [h1, form_coord, smul_eq_mul, mul_one]
    have h2 : ∀ l, v l * -Real.cos (Real.pi / M k l) = (if l = k then v l else 0) - (if b = false then 1 else -1) * (v0 χ k l * v l) / 2 := by
      intro l
      by_cases hl : l = k
      · subst hl
        have h3 : v0 χ l l = 0 := by unfold v0; cases χ.colour l <;> simp
        rw [if_pos rfl, h3, M.diagonal]
        simp
      · rw [if_neg hl]
        by_cases hc : χ.colour k = χ.colour l
        · have h3 : v0 χ k l = 0 := by unfold v0; rw [← hc]; cases χ.colour k <;> simp
          rw [h3, F16.Glue.coxeterMatrix_eq_two_of_colour_eq χ (Ne.symm hl) hc]
          simp
        · have h3 : v0 χ k l = (if b = false then 1 else -1) * (2 * Real.cos (Real.pi / M k l)) := by
            unfold v0; rw [← hk]
            cases h4 : χ.colour k <;> cases h5 : χ.colour l <;> simp [h4, h5] at hc ⊢
          rw [h3]
          split_ifs <;> ring
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  · intro l _ hl
    rw [Finsupp.smul_apply]
    have : (simpleRoot l : B →₀ ℝ) k = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne (Ne.symm hl)
    rw [this, smul_zero]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩) h

theorem prod_other {b : Bool} {k : B} (hk : χ.colour k ≠ b) (v : B →₀ ℝ) : σ (χ.prod b) v k = v k := by
  rw [F49.BaseApi.prod_apply16, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero, sub_zero]
  intro l hl
  rw [Finsupp.smul_apply]
  have : (simpleRoot l : B →₀ ℝ) k = 0 := by
    unfold simpleRoot
    exact Finsupp.single_eq_of_ne fun h => hk (h ▸ (Finset.mem_filter.1 hl).2)
  rw [this, smul_zero]

theorem prod_self {b : Bool} {k : B} (hk : χ.colour k = b) : σ (χ.prod b) (simpleRoot k) = -simpleRoot k := by
  ext m
  rw [Finsupp.neg_apply]
  by_cases hm : χ.colour m = b
  · rw [prod_coord cs χ hm, Finset.sum_eq_zero, mul_zero, add_zero]
    intro l _
    by_cases hl : l = k
    · subst hl
      have : v0 χ m l = 0 := by unfold v0; rw [hm, ← hk]; cases χ.colour l <;> simp
      rw [this, zero_mul]
    · have : (simpleRoot k : B →₀ ℝ) l = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne hl
      rw [this, mul_zero]
  · rw [prod_other cs χ hm]
    have : (simpleRoot k : B →₀ ℝ) m = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne fun e => hm (e ▸ hk)
    rw [this, neg_zero]

theorem coord_nn {y : B →₀ ℝ} (hy : y ∈ aPos cs) (k : B) : 0 ≤ y k ∨ y = -simpleRoot k := by
  rcases (F16.CpfApi.mem_aPos cs y).1 hy with h | ⟨i, rfl⟩
  · exact Or.inl (h.2 k)
  · by_cases h : i = k
    · subst h; exact Or.inr rfl
    · left
      have : (simpleRoot i : B →₀ ℝ) k = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne (Ne.symm h)
      rw [Finsupp.neg_apply, this, neg_zero]

include hM in
theorem lev_white {i : B} (hi : χ.colour i = false) : levIdx χ (-simpleRoot i) = 0 := HXT41.levIdx_eq cs hM χ (Nat.zero_le _) ⟨-simpleRoot i, ⟨i, hi, rfl⟩, rfl⟩

include hM in
theorem lev_black {i : B} (hi : χ.colour i = true) : levIdx χ (-simpleRoot i) = χ.order + 1 :=
  HXT41.levIdx_eq cs hM χ le_rfl (by rw [(F44.top_levels cs χ (F72.Rot.levelsL1_of cs hM χ)).2]; exact ⟨i, hi, rfl⟩)

theorem v0_white {i j : B} (hi : χ.colour i = false) (hj : χ.colour j ≠ true) : v0 χ i j = 0 := by
  unfold v0; rw [if_neg (fun h => hj h.2), if_neg (fun h => by rw [hi] at h; exact absurd h.1 (by decide))]

theorem v0_black {i j : B} (hi : χ.colour i = true) (hj : χ.colour j ≠ false) : v0 χ i j = 0 := by
  unfold v0; rw [if_neg (fun h => by rw [hi] at h; exact absurd h.1 (by decide)), if_neg (fun h => hj h.2)]

include hM in
/-- the coordinates of one label at the first cluster, by its simple coordinates and by those of the shifted label -/
theorem col_O {y : B →₀ ℝ} (hy : y ∈ aPos cs) (i : B) :
    (χ.colour i = true → col cs χ O y i = -y i ∧ col cs χ O y i = Rphi χ y i + ∑ l, v0 χ i l * max 0 (Rphi χ y l)) ∧
    (χ.colour i = false → col cs χ O y i = -y i + ∑ l, v0 χ i l * max 0 (y l) ∧ col cs χ O y i = Rphi χ y i) := by
  have hs := col_spec cs χ hM (lists_O cs χ) y
  set g := col cs χ O y with hg
  obtain ⟨hle, hR⟩ := FANDET.lev_R cs χ hM hy
  have hsum : ∀ (f : B → ℝ) (k : B), (∑ l, f l • (simpleRoot l : B →₀ ℝ)) k = f k := fun f k => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single k]
    · simp [simpleRoot]
    · intro l _ hl
      rw [Finsupp.smul_apply]
      have : (simpleRoot l : B →₀ ℝ) k = 0 := by unfold simpleRoot; exact Finsupp.single_eq_of_ne (Ne.symm hl)
      rw [this, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rcases hR with ⟨hlt, hlR, hRy⟩ | ⟨hge, -, hRy⟩
  ·
    have hw : ∀ l, σ (χ.prod false) (F79.winLift χ (levIdx χ y + 1) (O (B := B) l)) = (if χ.colour l = false then (1 : ℝ) else -1) • simpleRoot l := by
      intro l
      unfold F79.winLift O
      cases hl : χ.colour l
      · rw [lev_white cs χ hM hl, if_pos (Nat.zero_le _), if_pos rfl, one_smul, map_neg, prod_self cs χ hl, neg_neg]
      · rw [lev_black cs χ hM hl, if_neg (by omega), if_neg (by decide)]
        have h1 : (χ.prod true * χ.prod false)⁻¹ = χ.prod false * χ.prod true := by
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (QGFan.prod_sq (χ := χ) false), inv_eq_of_mul_eq_one_right (QGFan.prod_sq (χ := χ) true)]
        rw [h1]
        simp only [map_neg, neg_neg]
        rw [← F16.Glue.geometricRepresentation_mul_apply, ← mul_assoc, QGFan.prod_sq, one_mul, prod_self cs χ hl, neg_one_smul]
    have hc0 : ∀ k, σ (χ.prod false) y k = if χ.colour k = false then g k else -g k := fun k => by
      have h1 := congrArg (σ (χ.prod false)) hs
      rw [map_sum] at h1
      simp only [map_smul, hw, smul_smul] at h1
      rw [h1, hsum]
      split_ifs <;> ring
    have hRk : ∀ k, Rphi χ y k = σ (χ.prod true) (σ (χ.prod false) y) k := fun k => by rw [hRy, F16.Glue.geometricRepresentation_mul_apply]
    constructor
    · intro hi
      have h1 := hc0 i
      rw [if_neg (by rw [hi]; decide), prod_other cs χ (by rw [hi]; decide)] at h1
      refine ⟨by linarith, ?_⟩
      have h2 := hRk i
      rw [prod_coord cs χ hi, hc0 i, if_neg (by rw [hi]; decide), if_neg (by decide)] at h2
      have h3 : ∑ l, v0 χ i l * max 0 (Rphi χ y l) = ∑ l, v0 χ i l * σ (χ.prod false) y l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hl : χ.colour l = false
        · have h4 : Rphi χ y l = σ (χ.prod false) y l := by rw [hRk, prod_other cs χ (by rw [hl]; decide)]
          rw [← h4, max_eq_right]
          refine (coord_nn cs ((F47.Shared.rphi_bijOn cs χ).mapsTo hy) l).resolve_right fun h5 => ?_
          rw [h5, lev_white cs χ hM hl] at hlR
          omega
        · rw [v0_black cs χ hi hl, zero_mul, zero_mul]
      rw [h3, h2]; ring
    · intro hi
      have h1 := hc0 i
      rw [if_pos hi] at h1
      have h2 := hRk i
      rw [prod_other cs χ (by rw [hi]; decide), h1] at h2
      refine ⟨?_, h2.symm⟩
      rw [prod_coord cs χ hi, if_pos rfl, one_mul] at h1
      rw [← h1]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : χ.colour l = true
      · rw [max_eq_right]
        refine (coord_nn cs hy l).resolve_right fun h5 => ?_
        rw [h5, lev_black cs χ hM hl] at hlt
        omega
      · rw [v0_white cs χ hi hl, zero_mul, zero_mul]
  ·
    have hw : ∀ l, F79.winLift χ (levIdx χ y + 1) (O (B := B) l) = -simpleRoot l := by
      intro l
      unfold F79.winLift O
      rw [if_pos]
      cases hl : χ.colour l
      · rw [lev_white cs χ hM hl]; exact Nat.zero_le _
      · rw [lev_black cs χ hM hl]; omega
    have hg' : ∀ k, g k = -y k := fun k => by
      have h1 := DFunLike.congr_fun hs k
      simp only [hw, smul_neg, Finset.sum_neg_distrib] at h1
      rw [Finsupp.neg_apply, hsum] at h1
      linarith
    have hRk : ∀ k, Rphi χ y k = -y k := fun k => by rw [hRy, Finsupp.neg_apply]
    have hsg : ∀ k, (χ.colour k = true → y k ≤ 0) ∧ (χ.colour k = false → 0 ≤ y k) := by
      have ht := F44.top_levels cs χ (F72.Rot.levelsL1_of cs hM χ)
      have hm := (HXT41.levIdx_spec cs hM χ hy).2
      rcases Nat.lt_or_ge χ.order (levIdx χ y) with h | h
      · have h1 : levIdx χ y = χ.order + 1 := by omega
        rw [h1, ht.2] at hm
        obtain ⟨j, hj, he⟩ := hm
        intro k
        have h2 : y k ≤ 0 := by
          rw [he, Finsupp.neg_apply, neg_nonpos]; unfold simpleRoot
          rw [Finsupp.single_apply]; split_ifs <;> norm_num
        refine ⟨fun _ => h2, fun hk => ?_⟩
        rw [he, Finsupp.neg_apply]
        have : (simpleRoot j : B →₀ ℝ) k = 0 := by
          unfold simpleRoot; exact Finsupp.single_eq_of_ne fun e => by rw [e, hj] at hk; exact absurd hk (by decide)
        rw [this, neg_zero]
      · have h1 : levIdx χ y = χ.order := by omega
        rw [h1, ht.1] at hm
        obtain ⟨j, hj, he⟩ := hm
        intro k
        have h2 : 0 ≤ y k := by
          rw [he]; unfold simpleRoot
          rw [Finsupp.single_apply]; split_ifs <;> norm_num
        refine ⟨fun hk => ?_, fun _ => h2⟩
        have : (simpleRoot j : B →₀ ℝ) k = 0 := by
          unfold simpleRoot; exact Finsupp.single_eq_of_ne fun e => by rw [e, hj] at hk; exact absurd hk (by decide)
        rw [he, this]
    constructor
    · intro hi
      refine ⟨hg' i, ?_⟩
      rw [hg' i, hRk, Finset.sum_eq_zero, add_zero]
      intro l _
      by_cases hl : χ.colour l = false
      · rw [hRk, max_eq_left (neg_nonpos.2 ((hsg l).2 hl)), mul_zero]
      · rw [v0_black cs χ hi hl, zero_mul]
    · intro hi
      refine ⟨?_, by rw [hg' i, hRk]⟩
      rw [hg' i, Finset.sum_eq_zero, add_zero]
      intro l _
      by_cases hl : χ.colour l = true
      · rw [max_eq_left ((hsg l).1 hl), mul_zero]
      · rw [v0_white cs χ hi hl, zero_mul]

/-- a maximum of a sum with terms of one sign -/
theorem max_sum {ι : Type} [Fintype ι] {φ a : ι → ℝ} (h0 : ∀ b, 0 ≤ φ b) (h : (∀ b, φ b ≠ 0 → 0 ≤ a b) ∨ ∀ b, φ b ≠ 0 → a b ≤ 0) :
    ∑ b, max 0 (a b) * φ b = max 0 (∑ b, a b * φ b) := by
  rcases h with h | h
  · rw [max_eq_right]
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : φ b = 0
      · rw [hb, mul_zero, mul_zero]
      · rw [max_eq_right (h b hb)]
    · refine Finset.sum_nonneg fun b _ => ?_
      by_cases hb : φ b = 0
      · rw [hb, mul_zero]
      · exact mul_nonneg (h b hb) (h0 b)
  · rw [max_eq_left]
    · refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : φ b = 0
      · rw [hb, mul_zero]
      · rw [max_eq_left (h b hb), zero_mul]
    · refine Finset.sum_nonpos fun b _ => ?_
      by_cases hb : φ b = 0
      · rw [hb, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (h b hb) (h0 b)

include hM in
/-- the shift in the chart of the first cluster is the map `T̂` -/
theorem q_That {φ : Lbl cs → ℝ} (hφ : φ ∈ TT χ) : q χ O (Tf χ φ) = That χ (q χ O φ) := by
  have hT : Tf χ φ ∈ TT χ := (Tf_iff cs χ hM φ).2 hφ
  obtain ⟨d, hd, h1⟩ := TT_list cs χ hφ
  obtain ⟨d', hd', h2⟩ := TT_list cs χ hT
  let s : B → ℝ := fun k => ∑ b : Lbl cs, b.1 k * φ b
  have hq : ∀ (ψ : Lbl cs → ℝ) i, q χ O ψ i = ∑ b : Lbl cs, col cs χ O b.1 i * ψ b := fun ψ i => rfl
  have hs' : ∀ k, ∑ b : Lbl cs, Rphi χ b.1 k * φ (up χ b) = s k := fun k =>
    (up_bij cs χ).sum_comp fun b : Lbl cs => b.1 k * φ b
  have swap : ∀ (i : B) (f : Lbl cs → B → ℝ) (ψ : Lbl cs → ℝ), ∑ b, (∑ l, v0 χ i l * max 0 (f b l)) * ψ b = ∑ l, v0 χ i l * ∑ b, max 0 (f b l) * ψ b := fun i f ψ => by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => by ring
  have uB : ∀ i, χ.colour i = true → q χ O φ i = -s i := fun i hi => by
    rw [hq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [((col_O cs χ hM b.2 i).1 hi).1, neg_mul]
  have sgB : ∀ l, χ.colour l = true → ∑ b : Lbl cs, max 0 (b.1 l) * φ b = max 0 (s l) := fun l hl => by
    refine max_sum hφ.1 ?_
    rcases row_supp cs χ hM (lists_O cs χ) hd h1 l with h | h
    · right; intro b hb
      have h3 : 0 ≤ col cs χ O b.1 l := h b hb
      rw [((col_O cs χ hM b.2 l).1 hl).1] at h3; linarith
    · left; intro b hb
      have h3 : col cs χ O b.1 l ≤ 0 := h b hb
      rw [((col_O cs χ hM b.2 l).1 hl).1] at h3; linarith
  have uW : ∀ i, χ.colour i = false → q χ O φ i = -s i + ∑ l, v0 χ i l * max 0 (s l) := fun i hi => by
    have e1 : q χ O φ i = ∑ b : Lbl cs, (-(b.1 i * φ b) + (∑ l, v0 χ i l * max 0 (b.1 l)) * φ b) := by
      rw [hq]
      exact Finset.sum_congr rfl fun b _ => by rw [((col_O cs χ hM b.2 i).2 hi).1]; ring
    rw [e1, Finset.sum_add_distrib, Finset.sum_neg_distrib, swap]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : χ.colour l = true
    · rw [sgB l hl]
    · rw [v0_white cs χ hi hl, zero_mul, zero_mul]
  have tW : ∀ i, χ.colour i = false → q χ O (Tf χ φ) i = s i := fun i hi => by
    rw [hq, ← hs' i]
    exact Finset.sum_congr rfl fun b _ => by rw [((col_O cs χ hM b.2 i).2 hi).2]; rfl
  have sgW : ∀ l, χ.colour l = false → ∑ b : Lbl cs, max 0 (Rphi χ b.1 l) * φ (up χ b) = max 0 (s l) := fun l hl => by
    rw [← hs' l]
    refine max_sum (φ := fun b : Lbl cs => φ (up χ b)) (a := fun b : Lbl cs => Rphi χ b.1 l) (fun b => hφ.1 _) ?_
    refine (row_supp cs χ hM (lists_O cs χ) hd' h2 l).imp (fun h b hb => ?_) fun h b hb => ?_
    · have h3 : 0 ≤ col cs χ O b.1 l := h b hb
      rwa [((col_O cs χ hM b.2 l).2 hl).2] at h3
    · have h3 : col cs χ O b.1 l ≤ 0 := h b hb
      rwa [((col_O cs χ hM b.2 l).2 hl).2] at h3
  have tB : ∀ i, χ.colour i = true → q χ O (Tf χ φ) i = s i + ∑ l, v0 χ i l * max 0 (s l) := fun i hi => by
    have e1 : q χ O (Tf χ φ) i = ∑ b : Lbl cs, (Rphi χ b.1 i * φ (up χ b) + (∑ l, v0 χ i l * max 0 (Rphi χ b.1 l)) * φ (up χ b)) := by
      rw [hq]
      exact Finset.sum_congr rfl fun b _ => by
        rw [((col_O cs χ hM b.2 i).1 hi).2]
        show _ * φ (up χ b) = _
        ring
    rw [e1, Finset.sum_add_distrib, hs', swap i (fun b l => Rphi χ b.1 l) (fun b => φ (up χ b))]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : χ.colour l = false
    · rw [sgW l hl]
    · rw [v0_black cs χ hi hl, zero_mul, zero_mul]
  have hW : ∀ i, χ.colour i = false → ThatW χ (q χ O φ) i = s i := fun i hi => by
    unfold ThatW
    have h3 : ∑ j, v0 χ i j * max 0 (-q χ O φ j) = ∑ j, v0 χ i j * max 0 (s j) := Finset.sum_congr rfl fun j _ => by
      by_cases hj : χ.colour j = true
      · rw [uB j hj, neg_neg]
      · rw [v0_white cs χ hi hj, zero_mul, zero_mul]
    rw [h3, uW i hi]; ring
  funext i
  unfold That
  split_ifs with hi
  · rw [tW i hi, hW i hi]
  · have hi' : χ.colour i = true := by simpa using hi
    rw [tB i hi', uB i hi', neg_neg]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : χ.colour j = false
    · rw [hW j hj]
    · rw [v0_black cs χ hi' hj, zero_mul, zero_mul]

end TT

end CLHALF

namespace CLHALF

open F1 F16 F74 CLJUMP CLSTAB CLCHART VIII10A

open HXT41 (levIdx)

open FANCHAR (Lists lft time num IsWindow mem_ap)

open Topology Filter

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hM : IsIrreducible M)

include hM in
theorem Fp_of_H {a : B → B →₀ ℝ} (ha : Lists χ a) {z : TT χ × TT χ} (h : ∀ i, ((q χ a z.1.1 i : ℂ) + (q χ a z.2.1 i : ℂ) * Complex.I) ∈ Hhalf) : Fp χ ha z := by
  have h1 : ∀ i, 0 < q χ a z.2.1 i ∨ q χ a z.2.1 i = 0 ∧ 0 < q χ a z.1.1 i := fun i => (mem_Hhalf _ _).1 (h i)
  have h2 : z.2.1 ∈ TTD χ a := cone_of_nonneg cs χ hM ha fun i => (h1 i).elim le_of_lt fun h => h.1.ge
  refine ⟨h2, fun i hi => ?_⟩
  have h3 := h1 i
  rw [q_own cs χ hM ha h2] at h3
  exact (h3.resolve_left (by show ¬0 < z.2.1 (lab ha i); rw [hi]; exact lt_irrefl _)).2

theorem cj_zc (θ : ℝ) (e : VC cs) : cj cs (zc cs θ e) = zc cs (-θ) (cj cs e) := by
  obtain ⟨v, rfl⟩ := (toVC cs).surjective e
  unfold cj zc
  simp only [LinearEquiv.symm_apply_apply, ROTCM.rotL_apply, Real.cos_neg, Real.sin_neg]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [smul_neg, neg_smul, neg_neg]
  · simp only [smul_neg, neg_smul, neg_add]

theorem PP_uniq {p : VC cs → (B → ℝ) × (B → ℝ)} {P : VC cs → TT χ × TT χ} (h : ∀ e, p e = (q χ O (P e).1.1, q χ O (P e).2.1)) (e : VC cs) : P e = PP cs χ hM p e := by
  have h1 := (h e).symm.trans (PP_eq cs χ hM p e)
  exact Prod.ext (q_inj cs χ hM (lists_O cs χ) (congrArg Prod.fst h1)) (q_inj cs χ hM (lists_O cs χ) (congrArg Prod.snd h1))

include hM in
theorem CS_nonempty : (CS χ).Nonempty := by
  obtain ⟨φ, -, h1⟩ := pt_cone cs χ hM (lists_O cs χ) (y := fun _ => 1) fun _ => zero_le_one
  obtain ⟨ψ, -, h2⟩ := pt_cone cs χ hM (lists_O cs χ) (y := fun _ => 0) fun _ => le_rfl
  refine ⟨(φ, ψ), (CS_iff cs χ hM _).2 ⟨(⟨O, lists_O cs χ⟩, ∅), fun i hi => absurd hi (Finset.notMem_empty i), fun i _ => ?_⟩⟩
  show 0 < q χ O φ.1 i
  rw [h1]; exact zero_lt_one

end Final

theorem unitProof_CLHALF : UNIT_CLHALF := by
  intro B W _ _ M _ _ cs hM χ
  have hJ := J_S cs χ hM
  obtain ⟨act, hF, hL, hJ2, hC⟩ := flow_main cs χ hM hJ
  have e2 : ((Real.pi : ℂ) / 2 * Complex.I) = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  have hc : ∀ z : CS χ, (act ((Real.pi : ℂ) / 2 * Complex.I) z).1 = JH cs χ hM z.1 := fun z => by rw [e2]; exact hJ2 z
  refine ⟨TH cs χ hM, JH cs χ hM, fun φ b => rfl, fun x y => rfl, CS_nonempty cs χ hM, fun c hc => ⟨(isG_GG cs χ hM hc).2 rfl, fun G hG => (isG_GG cs χ hM hc).1 hG, (isG_GG cs (QGFan.op χ) hM ((lists_op cs χ).2 hc)).2 rfl⟩, fun φ => q_That cs χ hM φ.2, ?_, ⟨hJ, fun n => ?_, fun h => ?_, fun h => ?_⟩, fun c hc => ⟨?_, ?_⟩, fun a d ha hd => ⟨?_, ?_⟩,
    ⟨fun x y => (S_iff cs χ hM x y).symm, ?_, fun α => ⟨Ut_open cs χ α, (wH cs χ hM α).isHomeomorph⟩, fun α z hz d hd hy => chart_eq cs χ hM hz hd hy, fun α α' z h h' => ?_⟩, act, hF, ?_, hL, ?_, hc, ?_, ?_⟩
  · intro ω hω k hk p hp
    refine ⟨fun e => ?_, ⟨PP cs χ hM p, PP_eq cs χ hM p⟩, fun P hP e => half_shift cs χ hM hω hk hp hP e⟩
    rw [PP_eq cs χ hM p (zc cs _ e), PP_half cs χ hM hω hk hp, PP_eq cs χ hM p e]
    exact Prod.ext (q_That cs χ hM (PP cs χ hM p e).2.2) rfl
  · rw [J_pow_one cs χ hM]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, fun e => ?_⟩
      rw [inv_smul_eq_iff, hg, ← zc_add, neg_add_cancel, zc_zero]
    · rintro ⟨g, hg⟩
      refine ⟨g⁻¹, fun e => ?_⟩
      rw [inv_smul_eq_iff, hg, ← zc_add, add_neg_cancel, zc_zero]
  · rw [J_order cs χ hM, if_pos h]
  · rw [J_order cs χ hM, if_neg h]
  · intro b j hb i
    exact col_pre cs χ hM hc b.2 (congrArg Subtype.val hb) i
  · intro φ hφ i
    exact q_T cs χ hM hc hφ.2 i
  · exact IsUnit.of_mul_eq_one _ (Gm_op cs χ hM ha hd)
  · intro φ y v hy hv h
    exact lem4 cs χ hM ha hd hy hv h
  · ext z; rw [Set.mem_iUnion]; exact CS_iff cs χ hM z
  · obtain ⟨N, K, h1, -, h3⟩ := trans_real cs χ hM α α' z h h'
    exact ⟨N, IsUnit.of_mul_eq_one _ h1, h3⟩
  · intro act' h'
    exact flow_unique (w := wH cs χ hM) (Ut_open cs χ) (trans_eq cs χ hM) (CS_iff cs χ hM) h' hF
  · intro z a ha h θ hθ
    rw [hC z a ha (Fp_of_H cs χ hM ha h) θ hθ, cur_eq, mul_comm Complex.I]
  · intro z
    have e3 : ((Real.pi : ℂ) * Complex.I) = (Real.pi : ℂ) / 2 * Complex.I + (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [e3, hF.add, hc, hc]; rfl
  · intro ω hω k hk p hp P hP
    have hh := half_shift cs χ hM hω hk hp hP
    refine ⟨fun e => ?_, fun e h => ?_, fun e h => ?_⟩
    · rw [PP_uniq cs χ hM hP]; exact PP_reg cs χ hM hω hk hp e
    · rw [hh, hc]
    · rw [cj_zc, hh, hc]

end CLHALF
