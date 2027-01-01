/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step44.Bridge

@[expose] public section

/-!
# Values of `R` and `S`, reflections, and the vertices of `CPF(W)`

HAND PROOF. The file writes out definitions. `R α_i = -α_i` for `i` white, `R(-α_i) = α_i` for `i`
black, and `R a = c a` for the other roots. `S(-α_i) = -α_i` for `i` white, `S(±α_i) = ∓α_i` for `i`
black, and `S a = c_b a` for the other roots. `S R` fixes `-α_i` for `i` black and is `c_w` on the
other almost positive roots, as `S R = τ_-` there. The reflection `t_a` of a root `a` is `v ↦ v - 2
B(a, v) a`; it is an involution, and for `a = -α_i` it is `s_i`.

A vertex of `CPF(W)` is a pair `(a, y)` with an almost positive root `a` and `y` in the orbit `W
x_a`. So the group `W` acts on the vertices, and for each vertex there is an element `u` with `u x_a
= y`; one is chosen.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F44

namespace Vert

open F1 F16 F18

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- `i ↦ α_i` is injective. -/
theorem simpleRoot_injective : Function.Injective (simpleRoot : B → B →₀ ℝ) := by
  intro i j h
  exact Finsupp.single_left_injective one_ne_zero h

/-- `α_i ≠ -α_j` (coefficient at `i`). -/
theorem simpleRoot_ne_neg (i j : B) : simpleRoot i ≠ -simpleRoot j := by
  intro h
  have h1 := congrArg (fun v : B →₀ ℝ => v i) h
  have h2 : (simpleRoot i) i = 1 := F16.Glue.simpleRoot_apply_self i
  have h3 : 0 ≤ (simpleRoot j) i := by
    classical
    unfold simpleRoot
    rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  simp only [Finsupp.coe_neg, Pi.neg_apply] at h1
  linarith

/-- `α_i ∈ Φ_{≥-1}`. -/
theorem simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    simpleRoot i ∈ aPos cs := by
  rw [Bridge.mem_aPos]
  refine Or.inl ⟨⟨1, i, F16.Glue.geometricRepresentation_one_apply cs _⟩, fun j => ?_⟩
  classical
  unfold simpleRoot
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

/-- `-α_i ∈ Φ_{≥-1}`. -/
theorem neg_simpleRoot_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) (i : B) :
    -simpleRoot i ∈ aPos cs := by
  exact (Bridge.mem_aPos cs _).2 (Or.inr ⟨i, rfl⟩)

/-- An almost positive root is a root. -/
theorem mem_roots_of_mem_aPos [Fintype B] [Finite W] (cs : CoxeterSystem M W) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) : a ∈ roots cs := by
  rcases (Bridge.mem_aPos cs a).1 ha with h | ⟨i, rfl⟩
  · exact h.1
  · exact ⟨cs.simple i, i, F16.Glue.geometricRepresentation_simple_simpleRoot cs i⟩

/-- `R α_i = -α_i` for `i` white. -/
theorem rphi_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B} (hi : χ.colour i = false) :
    Rphi χ (simpleRoot i) = -simpleRoot i := by
  unfold Rphi
  exact ite_eq_left ⟨i, hi, rfl⟩

/-- `R (-α_i) = α_i` for `i` black. -/
theorem rphi_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B} (hi : χ.colour i = true) :
    Rphi χ (-simpleRoot i) = simpleRoot i := by
  have h1 : ¬∃ j, χ.colour j = false ∧ -simpleRoot i = simpleRoot j :=
    fun ⟨j, _, hj⟩ => simpleRoot_ne_neg j i hj.symm
  have h2 : ∃ j, χ.colour j = true ∧ -simpleRoot i = -simpleRoot j := ⟨i, hi, rfl⟩
  unfold Rphi
  rw [ite_eq_right h1, ite_eq_left h2, neg_neg]

/-- `R a = c a` off `Π_w ∪ -Π_b`. -/
theorem rphi_other [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (h1 : ¬∃ i, χ.colour i = false ∧ a = simpleRoot i) (h2 : ¬∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    Rphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true * χ.prod false) a := by
  unfold Rphi
  rw [ite_eq_right h1, ite_eq_right h2]

/-- `S (-α_i) = -α_i` for `i` white. -/
theorem sphi_white [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B} (hi : χ.colour i = false) :
    Sphi χ (-simpleRoot i) = -simpleRoot i := by
  unfold Sphi
  exact ite_eq_left ⟨i, hi, rfl⟩

/-- `S α_i = -α_i` for `i` black. -/
theorem sphi_black_pos [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) : Sphi χ (simpleRoot i) = -simpleRoot i := by
  have h1 : ¬∃ j, χ.colour j = false ∧ simpleRoot i = -simpleRoot j :=
    fun ⟨j, _, hj⟩ => simpleRoot_ne_neg i j hj
  have h2 : ∃ j, χ.colour j = true ∧ (simpleRoot i = simpleRoot j ∨ simpleRoot i = -simpleRoot j) :=
    ⟨i, hi, Or.inl rfl⟩
  unfold Sphi
  rw [ite_eq_right h1, ite_eq_left h2]

/-- `S (-α_i) = α_i` for `i` black. -/
theorem sphi_black_neg [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) : Sphi χ (-simpleRoot i) = simpleRoot i := by
  have h1 : ¬∃ j, χ.colour j = false ∧ -simpleRoot i = -simpleRoot j := by
    rintro ⟨j, hj, hij⟩
    have hij' : i = j := simpleRoot_injective (neg_injective hij)
    rw [← hij', hi] at hj
    exact Bool.noConfusion hj
  have h2 : ∃ j, χ.colour j = true ∧ (-simpleRoot i = simpleRoot j ∨ -simpleRoot i = -simpleRoot j) :=
    ⟨i, hi, Or.inr rfl⟩
  unfold Sphi
  rw [ite_eq_right h1, ite_eq_left h2, neg_neg]

/-- `S a = c_b a` off `-Π_w ∪ ±Π_b`. -/
theorem sphi_other [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a : B →₀ ℝ}
    (h1 : ¬∃ i, χ.colour i = false ∧ a = -simpleRoot i)
    (h2 : ¬∃ i, χ.colour i = true ∧ (a = simpleRoot i ∨ a = -simpleRoot i)) :
    Sphi χ a = F16.CoxeterSystem.geometricRepresentation cs (χ.prod true) a := by
  unfold Sphi
  rw [ite_eq_right h1, ite_eq_right h2]

/-- `S R (-α_i) = -α_i` for `i` black. -/
theorem srphi_neg_black [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {i : B}
    (hi : χ.colour i = true) : Sphi χ (Rphi χ (-simpleRoot i)) = -simpleRoot i := by
  rw [rphi_black χ hi, sphi_black_pos χ hi]

theorem srphi_other [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) (h : ¬∃ i, χ.colour i = true ∧ a = -simpleRoot i) :
    Sphi χ (Rphi χ a) = F16.CoxeterSystem.geometricRepresentation cs (χ.prod false) a := by
  have hn : ¬∃ i, (Bridge.to32 χ).colour i ≠ false ∧ a = -F32.simpleRoot i := by
    rintro ⟨i, hi, hai⟩
    exact h ⟨i, by simpa [Bridge.to32] using hi, hai⟩
  rw [Bridge.srphi_eq_tau cs χ ha]
  unfold F32.tauC
  rw [ite_eq_right hn]
  rfl

/-- `σ(t_a) v = v - 2 B(a, v) a` for a root `a`. -/
theorem rootRefl_apply (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) (v : B →₀ ℝ) :
    F16.CoxeterSystem.geometricRepresentation cs (rootRefl cs a) v =
      v - (2 * F16.CoxeterMatrix.geometricForm M a v) • a := by
  obtain ⟨w, i, rfl⟩ := ha
  have hex : ∃ t : W,
      IsRootReflection cs (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) t :=
    ⟨w * cs.simple i * w⁻¹, w, i, rfl, rfl⟩
  obtain ⟨w', j, hw', ht⟩ := Classical.epsilon_spec hex
  have ht' : rootRefl cs (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) =
      w' * cs.simple j * w'⁻¹ := ht
  rw [ht', F16.Glue.geometricRepresentation_conj_apply, hw']

/-- `t_a t_a = 1` for a root `a`. -/
theorem rootRefl_mul_self (cs : CoxeterSystem M W) {a : B →₀ ℝ} (ha : a ∈ roots cs) :
    rootRefl cs a * rootRefl cs a = 1 := by
  obtain ⟨w, i, rfl⟩ := ha
  have hex : ∃ t : W,
      IsRootReflection cs (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) t :=
    ⟨w * cs.simple i * w⁻¹, w, i, rfl, rfl⟩
  obtain ⟨w', j, -, ht⟩ := Classical.epsilon_spec hex
  have ht' : rootRefl cs (F16.CoxeterSystem.geometricRepresentation cs w (simpleRoot i)) =
      w' * cs.simple j * w'⁻¹ := ht
  rw [ht']
  simp [mul_assoc, cs.simple_mul_simple_cancel_left]

/-- `t_{-α_i} = s_i`. -/
theorem rootRefl_neg_simpleRoot (cs : CoxeterSystem M W) (i : B) : rootRefl cs (-simpleRoot i) = cs.simple i := by
  have hneg : F16.CoxeterSystem.geometricRepresentation cs (cs.simple i) (simpleRoot i) = -simpleRoot i :=
    F16.Glue.geometricRepresentation_simple_simpleRoot cs i
  have hex : ∃ t : W, IsRootReflection cs (-simpleRoot i) t :=
    ⟨cs.simple i * cs.simple i * (cs.simple i)⁻¹, cs.simple i, i, hneg, rfl⟩
  obtain ⟨w', j, hw', ht⟩ := Classical.epsilon_spec hex
  have ht' : rootRefl cs (-simpleRoot i) = w' * cs.simple j * w'⁻¹ := ht
  rw [ht', F16.Glue.conj_eq_of_root_eq cs (hw'.trans hneg.symm)]
  exact mul_inv_cancel_right _ _

/-- The vertices of `CPF`: `(a, y)` with `a ∈ Φ_{≥-1}` and `y ∈ W x_a`. -/
theorem mem_verts_cpf [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (v : CPFVtx B) :
    v ∈ verts (cpf cs χ) ↔
      v.root ∈ aPos cs ∧ ∃ u : W, v.pt = F16.CoxeterSystem.geometricRepresentation cs u (xv χ v.root) := by
  rw [← Bridge.singleton_mem_cpf cs χ v]
  unfold verts
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Finset.mem_biUnion.2 ⟨{v}, h, Finset.mem_singleton_self v⟩, h⟩

/-- `(a, σ(u) x_a)` is a vertex for `a ∈ Φ_{≥-1}`. -/
theorem mk_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {a : B →₀ ℝ}
    (ha : a ∈ aPos cs) (u : W) :
    (⟨a, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a)⟩ : CPFVtx B) ∈ verts (cpf cs χ) := by
  exact (mem_verts_cpf cs χ _).2 ⟨ha, u, rfl⟩

/-- The chosen `u` does its job whenever some `u` does. -/
theorem chooseU_spec [Fintype B] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {a y : B →₀ ℝ}
    (h : ∃ u : W, F16.CoxeterSystem.geometricRepresentation cs u (xv χ a) = y) :
    F16.CoxeterSystem.geometricRepresentation cs (chooseU χ a y) (xv χ a) = y := by
  exact Classical.epsilon_spec h

/-- On a vertex, `σ(chooseU) x_{root} = pt`. -/
theorem chooseU_vert [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) {v : CPFVtx B}
    (hv : v ∈ verts (cpf cs χ)) :
    F16.CoxeterSystem.geometricRepresentation cs (chooseU χ v.root v.pt) (xv χ v.root) = v.pt := by
  obtain ⟨_, u, hu⟩ := (mem_verts_cpf cs χ v).1 hv
  exact chooseU_spec χ ⟨u, hu.symm⟩

/-- `W` maps vertices to vertices. -/
theorem act_mem_verts [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (u : W)
    {v : CPFVtx B} (hv : v ∈ verts (cpf cs χ)) : act cs u v ∈ verts (cpf cs χ) := by
  obtain ⟨ha, u', hu'⟩ := (mem_verts_cpf cs χ v).1 hv
  refine (mem_verts_cpf cs χ _).2 ⟨ha, u * u', ?_⟩
  show F16.CoxeterSystem.geometricRepresentation cs u v.pt =
    F16.CoxeterSystem.geometricRepresentation cs (u * u') (xv χ v.root)
  rw [hu', F16.Glue.geometricRepresentation_mul_apply]

/-- `{a} ∈ Γ` for `a ∈ Φ_{≥-1}`. -/
theorem singleton_mem_gammaC [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    {a : B →₀ ℝ} (ha : a ∈ aPos cs) : ({a} : Finset (B →₀ ℝ)) ∈ gammaC χ := by
  rw [Bridge.mem_gammaC_iff]
  refine ⟨Finset.singleton_subset_iff.2 ha, fun x hx y hy hxy => ?_⟩
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

end Vert

end F44
