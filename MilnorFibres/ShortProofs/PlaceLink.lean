/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MilnorFibres.ShortProofs.RankTwoComplex
public import MilnorFibres.ShortProofs.EvenLevelsTheorem
public import MilnorFibres.ShortProofs.TypeATwo

@[expose] public section

/-!
# Example 1.3: the graph with 24 vertices and 72 edges is the complex of Theorem 1.2

PRINTED TEXT (Example 1.3). "Let $W=\mathfrak S_3$ and $m=2$. Then $n=2$, $h=3$ and $D=8$. The complex $\CPF^{(2)}(W)$ is a graph with $24$ vertices and $72$ edges. [...] By Theorem 1.2 the graph is a deformation retract of the surface for a particular good form $P$."

The module `RankTwoComplex` counts the vertices and the edges of the complex that Section 2.2 of the paper defines by places, written out for `S_3` and `m = 2`. The theorems on the retraction, on the quotient and on the homotopy type (`EvenLevels.even_levels`, `RankTwoEven.even_picture`, `RankTwoForm.form_and_types`) are on the
complex `MILROT.Kx χ 2`, which is defined for all `W`. This file shows that the two complexes are the same.

HAND PROOF. Let `a`, `b` be the nodes of the colours 0 and 1, and let `θ` be the linear map from `V` to the vectors `v ∈ ℝ³` with `v_0 + v_1 + v_2 = 0` that takes the simple roots to `(1,-1,0)` and `(0,1,-1)`. The two simple reflections go to the transpositions `(0 1)` and `(1 2)`, so there is a homomorphism `e : W → S_3` with
`θ(g v) = e(g) θ(v)`. It is onto, because each permutation is a product of the two transpositions. As the roots have length 1 in one model and length `√2` in the other, `θ(d_x)` is the vector `d` of the place, `3 θ(l_x)` is the vector `l`, and `θ(u)·θ(v) = 2⟨u, v⟩`. A place `(t, i)` is given by its time `t`.
By the description of the complex by places (`FUSSPL.unitProof_FUSSPL`) its vertices are the classes `V x y`, `y ∈ W l_x`, and two of them are equal if and only if the places differ by a power of the shift and the vectors are equal (`m` is even). So `[t; y] ↦ V (t, i) (θ⁻¹(y/3))` is a bijection `φ` of the vertices.
A set of vertices is a face if and only if it is the set of the `V x (g l_x)`, `x ∈ C`, for one `g` and a set `C` of places in the window `[0, 7]` with `⟨d_x, l_y⟩ = 0` for `t_x < t_y`. The labels of `C` are then pairwise compatible, so they are in a cluster, and the face is in the image of a facet. Conversely each subset of the image of a facet has this form.
So the faces are the subsets of the images of the facets. As each facet has two elements, the edges are the images of the facets.

FIDELITY. `cs` is any Coxeter system with two nodes `a`, `b` and `m_ab = 3`, `χ` any two-colouring. `MILROT.VT χ 2` and `MILROT.Kx χ 2` are the vertices and the faces (with the empty face) of the complex in all theorems of this folder; `vv v` is the vertex as an element of `FussVtx B`. `Vertex`, `Facets 0`, `mk` are the vertices, the facets and the classes `[x; y]` of
`RankTwoComplex`. The bijection also respects the action of `W` (through a surjective homomorphism `e` to `S_3`, which is an isomorphism, because both groups have 6 elements; `R3EVEN.fuAct cs w` is the action of `w`) and the rotation (`R3EVEN.fuR χ 2` is the action of the generator, `[x; y] ↦ [x[1]; -y]`). In the clause on the rotation the vector is written `act (e u) (l (t + 3))`; it is `-y` for `y = act (e u) (l t)`, because `l (t + 3) = -l t` (`RankTwoComplex.br_one`).
`complex_counts` gives the printed numbers for `MILROT.Kx χ 2` itself. Its last clause is Theorem 1.2 for this complex: `EvenLevels.Properties` holds the strong deformation retraction of `P = 1`, `P = ⟨q, q⟩`, onto the part where `q` is real, and the homeomorphism of that part with the realization of the complex.

AI reader verdicts:
- `MilnorFibres.PlaceLink.place_link`: WEAKER than Example 1.3, because it has no printed clause of the example. As a link of the two definitions of the complex it is SAME: vertices, facets and the action of W agree. The rotation in Lean is the inverse of the printed R.
- `MilnorFibres.PlaceLink.complex_counts`: WEAKER than the whole of Example 1.3; the clauses that it names are there without loss. Missing: the product of 8 linear forms; the genus 21 and the 8 punctures; the wedge of 49 circles; the explicit q and P; the quotient graph with 3 vertices, 9 edges and 8 discs. The missing parts are in the modules RankTwoForm, GenusOfSurface (with a cited hypothesis), RankTwoQuotient, RankTwoGraph, RankTwoDiscs and RankTwoEven.
The reader is a separate AI reader. It read the Lean statement and its definitions without the printed text and without the proof, and its reading was then compared with the printed text.
-/
set_option autoImplicit false
noncomputable section
namespace MilnorFibres.PlaceLink
open F1 F16 FUSSPL P1OF
open FUSS (FussVtx)
open RankTwoComplex (Vec act dot l d lab Label Compat IsCluster Vertex Pair mk Facets facet omega3 alpha gam c verS labS)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

/-! ### the group -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

theorem words : ∀ u : S3, u = 1 ∨ u = Equiv.swap 0 1 ∨ u = Equiv.swap 1 2 ∨ u = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ u = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ u = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {a b : B}

theorem hom_ex (cs : CoxeterSystem M W) (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (h3 : M a b = 3) :
    ∃ e : W →* S3, e (cs.simple a) = Equiv.swap 0 1 ∧ e (cs.simple b) = Equiv.swap 1 2 ∧ Function.Surjective e := by
  let f : B → S3 := fun i => if i = a then Equiv.swap 0 1 else Equiv.swap 1 2
  have fa : f a = Equiv.swap 0 1 := if_pos rfl
  have fb : f b = Equiv.swap 1 2 := if_neg hab.symm
  have hf : M.IsLiftable f := fun i j => by
    rcases hB i with rfl | rfl <;> rcases hB j with rfl | rfl
    · rw [M.diagonal, fa]; decide
    · rw [h3, fa, fb]; decide
    · rw [M.symmetric, h3, fa, fb]; decide
    · rw [M.diagonal, fb]; decide
  have ea : cs.lift ⟨f, hf⟩ (cs.simple a) = Equiv.swap 0 1 := by rw [cs.lift_apply_simple]; exact fa
  have eb : cs.lift ⟨f, hf⟩ (cs.simple b) = Equiv.swap 1 2 := by rw [cs.lift_apply_simple]; exact fb
  refine ⟨cs.lift ⟨f, hf⟩, ea, eb, fun u => ?_⟩
  rcases words u with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨_, ea⟩
  · exact ⟨_, eb⟩
  · exact ⟨cs.simple a * cs.simple b, by rw [map_mul, ea, eb]⟩
  · exact ⟨cs.simple b * cs.simple a, by rw [map_mul, ea, eb]⟩
  · exact ⟨cs.simple a * cs.simple b * cs.simple a, by rw [map_mul, map_mul, ea, eb]⟩

/-! ### the vectors -/
/-- the linear map with `α_a ↦ (1,-1,0)`, `α_b ↦ (0,1,-1)` -/
def th (a b : B) (v : B →₀ ℝ) : Fin 3 → ℝ := ![v a, v b - v a, -v b]

theorem th_inj (hB : ∀ i, i = a ∨ i = b) {u v : B →₀ ℝ} (h : th a b u = th a b v) : u = v := by
  have h0 : u a = v a := congrFun h 0
  have h2 : -u b = -v b := congrFun h 2
  ext i; rcases hB i with rfl | rfl
  · exact h0
  · linarith

theorem sum2 (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (f : B → ℝ) : ∑ i, f i = f a + f b := TypeATwo.sum_ab hB hab f

theorem form2 (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) (h3 : M a b = 3) (u v : B →₀ ℝ) :
    2 * F16.CoxeterMatrix.geometricForm M u v = ∑ i, th a b u i * th a b v i := by
  have e1 := TypeATwo.form_ab h3
  have e2 : F16.CoxeterMatrix.geometricForm M (simpleRoot b) (simpleRoot a) = -(1 / 2) := TypeATwo.form_ab ((M.symmetric b a).trans h3)
  have k : ∀ j, F16.CoxeterMatrix.geometricForm M u (simpleRoot j) = F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot a) * u a + F16.CoxeterMatrix.geometricForm M (simpleRoot j) (simpleRoot b) * u b := fun j => by
    rw [F16.Glue.geometricForm_comm, CLFOLDOPP.form_sum, sum2 hB hab]
  rw [CLFOLDOPP.form_sum, sum2 hB hab, k, k, e1, e2, TypeATwo.form_self, TypeATwo.form_self, Fin.sum_univ_three]
  simp [th]; ring

/-- the node of the time `t` -/
def nd (a b : B) (t : ℤ) : B := if t % 2 = 0 then a else b
theorem nd_two (t k : ℤ) : nd a b (t + k * 2) = nd a b t := by unfold nd; rw [show (t + k * 2) % 2 = t % 2 by omega]

section Ex
variable (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) (ca : χ.colour a = false) (cb : χ.colour b = true)

theorem ab_ne (h3 : M a b = 3) : a ≠ b := by rintro rfl; rw [M.diagonal] at h3; omega

include hB ca cb in
theorem pl_iff (x : ℤ × B) : IsPl χ x ↔ x.2 = nd a b x.1 := by
  have hab : a ≠ b := fun h => by rw [h, cb] at ca; exact Bool.noConfusion ca
  unfold IsPl nd
  rcases hB x.2 with h | h <;> rw [h]
  · rw [ca]; split_ifs with h1 <;> simp [h1, hab]
  · rw [cb]; split_ifs with h1 <;> simp [h1, hab.symm]; omega

include hB ca cb in
theorem prod_f : χ.prod false = cs.simple a := by
  have e : (Finset.univ.filter fun i => χ.colour i = false) = {a} := by
    ext i; rcases hB i with rfl | rfl
    · simp [ca]
    · have : i ≠ a := fun h => by rw [h, ca] at cb; exact Bool.noConfusion cb
      simp [cb, this]
  unfold Bicolouring.prod
  simp only [e]
  exact Finset.noncommProd_singleton _ _
include hB ca cb in
theorem prod_t : χ.prod true = cs.simple b := by
  have e : (Finset.univ.filter fun i => χ.colour i = true) = {b} := by
    ext i; rcases hB i with rfl | rfl
    · have : i ≠ b := fun h => by rw [h, cb] at ca; exact Bool.noConfusion ca
      simp [ca, this]
    · simp [cb]
  unfold Bicolouring.prod
  simp only [e]
  exact Finset.noncommProd_singleton _ _

variable (e : W →* S3) (ea : e (cs.simple a) = Equiv.swap 0 1) (eb : e (cs.simple b) = Equiv.swap 1 2)

include hB h3 ea eb in
/-- `θ` commutes with the group -/
theorem th_act (g : W) : ∀ (v : B →₀ ℝ) (i : Fin 3), th a b (F16.CoxeterSystem.geometricRepresentation cs g v) i = th a b v ((e g)⁻¹ i) := by
  have hab := ab_ne h3
  have key : ∀ j (v : B →₀ ℝ) (i : Fin 3), th a b (F16.CoxeterSystem.geometricRepresentation cs (cs.simple j) v) i = th a b v ((e (cs.simple j))⁻¹ i) := by
    have hs : ∀ {a b : B}, (∀ i, i = a ∨ i = b) → a ≠ b → M a b = 3 → ∀ v : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs (cs.simple a) v a = -v a + v b ∧ F16.CoxeterSystem.geometricRepresentation cs (cs.simple a) v b = v b := fun {a b} hB hab h3 v => by
      obtain ⟨h1, h2⟩ := TypeATwo.gC_a hB hab cs h3 (CLFOLDOPP.cv v)
      rw [LINEZ.gC_cv] at h1 h2
      exact ⟨by have : ((F16.CoxeterSystem.geometricRepresentation cs (cs.simple a) v a : ℝ) : ℂ) = ((-v a + v b : ℝ) : ℂ) := by push_cast; exact h1
                exact Complex.ofReal_injective this, Complex.ofReal_injective h2⟩
    intro j v i
    rcases hB j with rfl | rfl
    · obtain ⟨h1, h2⟩ := hs hB hab h3 v
      rw [ea]; unfold th; rw [h1, h2]
      fin_cases i
      · show -v j + v b = v b - v j; ring
      · show v b - (-v j + v b) = v j; ring
      · rfl
    · obtain ⟨h1, h2⟩ := hs (fun i => (hB i).symm) hab.symm ((M.symmetric _ _).trans h3) v
      rw [eb]; unfold th; rw [h1, h2]
      fin_cases i
      · rfl
      · show -v j + v a - v a = -v j; ring
      · show -(-v j + v a) = v j - v a; ring
  induction g using cs.simple_induction_left with
  | one => intro v i; rw [map_one, map_one]; rfl
  | mul_simple_left w j ih =>
    intro v i
    rw [F16.Glue.geometricRepresentation_mul_apply, key, ih, map_mul, mul_inv_rev]; rfl

include hB ca cb ea eb in
theorem e_F (t : ℤ) : e (Fw χ t) = RankTwoComplex.F t := by
  unfold Fw RankTwoComplex.F
  rw [prod_f cs χ hB ca cb, prod_t cs χ hB ca cb, map_mul, map_zpow, map_mul, ea, eb]
  have h0 : RankTwoComplex.c 0 = Equiv.swap 0 1 := rfl
  have h1 : RankTwoComplex.c 1 = Equiv.swap 1 2 := rfl
  unfold RankTwoComplex.gam
  rw [h0, h1]
  split_ifs
  · rw [map_one]
  · rw [ea]

include cs in
theorem fund2 (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) (k : B) : TWM.fundW M k k = 2 / 3 ∧ ∀ j, j ≠ k → TWM.fundW M k j = 1 / 3 := by
  have hs : ∀ {a b : B}, (∀ i, i = a ∨ i = b) → a ≠ b → M a b = 3 → TWM.fundW M a a = 2 / 3 ∧ TWM.fundW M a b = 1 / 3 := fun {a b} hB hab h3 => by
    have h1 : ∀ j, 2 * F16.CoxeterMatrix.geometricForm M (simpleRoot j) (TWM.fundW M a) = if j = a then 1 else 0 := fun j => by
      have h := HXE1Aux.weight_pair cs a (simpleRoot j)
      unfold E1.formP at h
      rw [F16.Glue.geometricForm_comm]
      refine h.trans ?_
      simp [simpleRoot, Finsupp.single_apply]
    have h4 := h1 a; have h5 := h1 b
    rw [CLFOLDOPP.form_sum, sum2 hB hab] at h4 h5
    rw [if_pos rfl, TypeATwo.form_self, TypeATwo.form_ab h3] at h4
    rw [if_neg hab.symm, TypeATwo.form_self, TypeATwo.form_ab ((M.symmetric b a).trans h3)] at h5
    constructor <;> linarith
  have hab := ab_ne h3
  rcases hB k with rfl | rfl
  · obtain ⟨x, y⟩ := hs hB hab h3
    exact ⟨x, fun j hj => by rw [(hB j).resolve_left hj, y]⟩
  · obtain ⟨x, y⟩ := hs (fun i => (hB i).symm) hab.symm ((M.symmetric _ _).trans h3)
    exact ⟨x, fun j hj => by rw [(hB j).resolve_right hj, y]⟩

include hB h3 ca cb ea eb in
/-- `3 θ(g l_x)` is the vector `e(g) l` of the place model -/
theorem th_l (g : W) (t : ℤ) (i : Fin 3) : 3 * th a b (F16.CoxeterSystem.geometricRepresentation cs g (lv χ (t, nd a b t))) i = (act (e g) (l t) i : ℝ) := by
  have h0 : ∀ i : Fin 3, 3 * th a b (TWM.fundW M (nd a b t)) i = (omega3 t i : ℝ) := fun i => by
    have hab := ab_ne h3
    unfold nd omega3 th
    split_ifs
    · obtain ⟨x, y⟩ := fund2 cs hB h3 a
      rw [x, y b hab.symm]; fin_cases i <;> norm_num
    · obtain ⟨x, y⟩ := fund2 cs hB h3 b
      rw [x, y a hab]; fin_cases i <;> norm_num
  rw [th_act cs hB h3 e ea eb]
  show 3 * th a b (F16.CoxeterSystem.geometricRepresentation cs (Fw χ t) (TWM.fundW M (nd a b t))) _ = _
  rw [th_act cs hB h3 e ea eb, h0, e_F cs χ hB ca cb e ea eb]; rfl

include hB h3 ca cb ea eb in
theorem th_d (t : ℤ) (i : Fin 3) : th a b (dv χ (t, nd a b t)) i = (d t i : ℝ) := by
  have h0 : ∀ i : Fin 3, th a b (simpleRoot (nd a b t)) i = (alpha t i : ℝ) := fun i => by
    have hab := ab_ne h3
    unfold nd alpha th simpleRoot
    split_ifs
    · fin_cases i <;> simp [Finsupp.single_apply, hab, hab.symm]
    · fin_cases i <;> simp [Finsupp.single_apply, hab, hab.symm]
  show th a b (F16.CoxeterSystem.geometricRepresentation cs (Fw χ t) (simpleRoot (nd a b t))) _ = _
  rw [th_act cs hB h3 e ea eb, h0, e_F cs χ hB ca cb e ea eb]; rfl

include hB h3 ca cb ea eb in
theorem form_dot (t t' : ℤ) : F16.CoxeterMatrix.geometricForm M (dv χ (t, nd a b t)) (lv χ (t', nd a b t')) = 0 ↔ dot (d t) (l t') = 0 := by
  have h1 := form2 hB (ab_ne h3) h3 (dv χ (t, nd a b t)) (lv χ (t', nd a b t'))
  have h2 : ∀ i, 3 * th a b (lv χ (t', nd a b t')) i = (l t' i : ℝ) := fun i => by
    have := th_l cs χ hB h3 ca cb e ea eb 1 t' i
    rw [F16.Glue.geometricRepresentation_one_apply, map_one] at this
    rw [this]; rfl
  have h3' : 6 * F16.CoxeterMatrix.geometricForm M (dv χ (t, nd a b t)) (lv χ (t', nd a b t')) = ((dot (d t) (l t') : ℤ) : ℝ) := by
    unfold RankTwoComplex.dot; push_cast
    rw [show (6 : ℝ) * F16.CoxeterMatrix.geometricForm M (dv χ (t, nd a b t)) (lv χ (t', nd a b t')) = 3 * (2 * F16.CoxeterMatrix.geometricForm M (dv χ (t, nd a b t)) (lv χ (t', nd a b t'))) by ring, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [th_d cs χ hB h3 ca cb e ea eb, ← h2]; ring
  constructor
  · intro h; rw [h, mul_zero] at h3'; exact_mod_cast h3'.symm
  · intro h; rw [h, Int.cast_zero] at h3'; linarith

/-- the vector `v` with `3 θ(v) = y` -/
def ps (a b : B) (y : Vec) : B →₀ ℝ := Finsupp.single a ((y 0 : ℝ) / 3) + Finsupp.single b (-(y 2 : ℝ) / 3)
theorem ps_eq (hB : ∀ i, i = a ∨ i = b) (hab : a ≠ b) {v : B →₀ ℝ} {y : Vec} (h : ∀ i, 3 * th a b v i = (y i : ℝ)) : ps a b y = v := by
  have h0 : 3 * v a = y 0 := h 0
  have h2 : 3 * -v b = y 2 := h 2
  ext i; unfold ps
  rcases hB i with rfl | rfl
  · simp [Finsupp.single_apply, hab, hab.symm]; linarith
  · simp [Finsupp.single_apply, hab, hab.symm]; linarith

include hB h3 ca cb ea eb in
theorem ps_l (g : W) (t : ℤ) : ps a b (act (e g) (l t)) = F16.CoxeterSystem.geometricRepresentation cs g (lv χ (t, nd a b t)) :=
  ps_eq hB (ab_ne h3) (th_l cs χ hB h3 ca cb e ea eb g t)
end Ex

theorem act_inj' {t : ℤ} {g g' : S3} : act g (l t) = act g' (l t) → act g (l t) = act g' (l t) := id

theorem lab_inj {t t' s : ℤ} (h1 : s ≤ t) (h2 : t ≤ s + 7) (h3 : s ≤ t') (h4 : t' ≤ s + 7) (h : lab t = lab t') : t = t' := by
  obtain ⟨k, hk⟩ := RankTwoComplex.lab_eq.1 h; omega

/-- a set of pairwise compatible labels is in a cluster -/
theorem ext_cluster {C : Set Label} (h : C.Pairwise Compat) : ∃ C', IsCluster C' ∧ C ⊆ C' := by
  haveI : Finite Label := Finite.of_equiv _ RankTwoComplex.labE.symm
  obtain ⟨C', h1, h2⟩ := (Set.toFinite {C : Set Label | C.Pairwise Compat}).exists_le_maximal h
  exact ⟨C', ⟨h2.1, fun D hD hs => Set.Subset.antisymm (h2.2 hD hs) hs⟩, h1⟩

/-- compatible labels: the number of the two lifts in the window -/
theorem compat_dot {t t' : ℤ} (h0 : 0 ≤ t) (h1 : t < t') (h2 : t' ≤ 7) (h : Compat (lab t) (lab t')) : dot (d t) (l t') = 0 := by
  obtain ⟨-, x, y, hx, hy, h3, h4, h5⟩ := RankTwoComplex.c_symm h
  obtain ⟨k, hk⟩ := RankTwoComplex.lab_eq.1 hx.symm
  obtain ⟨k', hk'⟩ := RankTwoComplex.lab_eq.1 hy.symm
  have : k = k' := by omega
  subst this
  rwa [hk, hk', RankTwoComplex.sh_dot] at h5

/-- **Example 1.3, the graph.** Hand proof and fidelity: the head of the file. -/
theorem place_link (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) :
    -- a bijection of the vertices of the place model with the vertices of the complex, and a homomorphism of `W` onto `S_3`
    ∃ (φ : Vertex ≃ MILROT.VT χ 2) (e : W →* Equiv.Perm (Fin 3)), Function.Bijective e ∧
      -- the faces of the complex are the subsets of the images of the facets
      (∀ s : Finset (MILROT.VT χ 2), s ∈ MILROT.Kx χ 2 ↔ ∃ A ∈ Facets 0, (s : Set (MILROT.VT χ 2)) ⊆ φ '' A) ∧
      -- it respects the action of the group and the rotation: `w [x; y] = [x; w y]` and `R [x; y] = [x[1]; -y]`
      (∀ (w u : W) (t : ℤ), R3EVEN.fuAct cs w (MILROT.vv (φ (mk ⟨(t, act (e u) (l t)), e u, rfl⟩))) = MILROT.vv (φ (mk ⟨(t, act (e w * e u) (l t)), e w * e u, rfl⟩))) ∧
      (∀ (u : W) (t : ℤ), R3EVEN.fuR χ 2 (MILROT.vv (φ (mk ⟨(t, act (e u) (l t)), e u, rfl⟩))) = MILROT.vv (φ (mk ⟨(t + 3, act (e u) (l (t + 3))), e u, rfl⟩))) := by
  have hab := ab_ne h3
  have hM := TypeATwo.a2_irr hB h3
  have ho := TypeATwo.a2_order cs χ hB h3
  -- the node with the colour 0 comes first
  suffices H : ∀ {a b : B}, (∀ i, i = a ∨ i = b) → M a b = 3 → χ.colour a = false → χ.colour b = true →
      ∃ (φ : Vertex ≃ MILROT.VT χ 2) (e : W →* Equiv.Perm (Fin 3)), Function.Bijective e ∧
      (∀ s : Finset (MILROT.VT χ 2), s ∈ MILROT.Kx χ 2 ↔ ∃ A ∈ Facets 0, (s : Set (MILROT.VT χ 2)) ⊆ φ '' A) ∧
      (∀ (w u : W) (t : ℤ), R3EVEN.fuAct cs w (MILROT.vv (φ (mk ⟨(t, act (e u) (l t)), e u, rfl⟩))) = MILROT.vv (φ (mk ⟨(t, act (e w * e u) (l t)), e w * e u, rfl⟩))) ∧
      (∀ (u : W) (t : ℤ), R3EVEN.fuR χ 2 (MILROT.vv (φ (mk ⟨(t, act (e u) (l t)), e u, rfl⟩))) = MILROT.vv (φ (mk ⟨(t + 3, act (e u) (l (t + 3))), e u, rfl⟩))) by
    have hc : χ.colour a ≠ χ.colour b := fun h => by
      have h1 := χ.comm a b h
      have h2 : (cs.simple a * cs.simple b) ^ 2 = 1 := by
        rw [pow_two, mul_assoc, ← mul_assoc (cs.simple b), ← h1.eq, mul_assoc (cs.simple a), cs.simple_mul_simple_self, mul_one, cs.simple_mul_simple_self]
      have h4 : M a b ∣ 2 := by rw [← F16.Glue.orderOf_simple_mul_simple cs a b]; exact orderOf_dvd_of_pow_eq_one h2
      rw [h3] at h4; omega
    cases ha : χ.colour a <;> cases hb : χ.colour b
    · exact absurd (ha.trans hb.symm) hc
    · exact H hB h3 ha hb
    · exact H (fun i => (hB i).symm) ((M.symmetric b a).trans h3) hb ha
    · exact absurd (ha.trans hb.symm) hc
  intro a b hB h3 ca cb
  have hab := ab_ne h3
  obtain ⟨e, ea, eb, es⟩ := hom_ex cs hB hab h3
  have ebij : Function.Bijective e := by
    haveI := Fintype.ofFinite W
    refine (Fintype.bijective_iff_surjective_and_card e).2 ⟨es, ?_⟩
    rw [← Nat.card_eq_fintype_card, TypeATwo.card_W hB hab cs h3]; decide
  obtain ⟨st, V, hst, Vu, -, ⟨V1, V2, V3⟩, -, V5, V6, -⟩ := unitProof_FUSSPL B W M cs hM χ 2 (by norm_num)
  have pl := pl_iff cs χ hB ca cb
  have P := fun t : ℤ => (pl (t, nd a b t)).2 rfl
  have PS := ps_l cs χ hB h3 ca cb e ea eb
  have hsh : ∀ (k t : ℤ), shk χ st 2 k (t, nd a b t) = (t + k * 8, nd a b (t + k * 8)) := fun k t => by
    unfold shk
    rw [ho, if_pos (by simp), show t + k * 8 = t + (4 * k) * 2 by ring, nd_two]
    refine Prod.ext ?_ rfl
    show t + k * (((2 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) + 2) = _; push_cast; ring
  have hsg : ∀ (k : ℤ) y, sgv (B := B) (((2 : ℕ) : ℤ) * k) y = y := fun k y => if_pos (by simp)
  -- the map of the vertices
  let f0 : Pair → FussVtx B := fun p => V (p.1.1, nd a b p.1.1) (ps a b p.1.2)
  have f0e : ∀ (t : ℤ) (g : W) (h), f0 ⟨(t, act (e g) (l t)), h⟩ = V (t, nd a b t) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ (t, nd a b t))) := fun t g h => by
    show V _ (ps a b (act (e g) (l t))) = _; rw [PS]
  have rep : ∀ p : Pair, ∃ g : W, p.1.2 = act (e g) (l p.1.1) := fun p => by
    obtain ⟨u, hu⟩ := p.2; obtain ⟨g, rfl⟩ := es u; exact ⟨g, hu⟩
  have f0i : ∀ p q : Pair, f0 p = f0 q ↔ ∃ k : ℤ, q.1.1 = p.1.1 + k * 8 ∧ q.1.2 = p.1.2 := fun p q => by
    obtain ⟨g, hg⟩ := rep p; obtain ⟨g', hg'⟩ := rep q
    have e1 : ps a b p.1.2 = _ := (congrArg (ps a b) hg).trans (PS g p.1.1)
    have e2 : ps a b q.1.2 = _ := (congrArg (ps a b) hg').trans (PS g' q.1.1)
    show V _ (ps a b p.1.2) = V _ (ps a b q.1.2) ↔ _
    rw [e1, e2, V3 _ _ (P _) (P _)]
    refine exists_congr fun k => ?_
    rw [hsh, hsg]
    refine and_congr ⟨fun h => congrArg Prod.fst h, fun h => by rw [h]⟩ ⟨fun h => ?_, fun h => by rw [← e1, ← e2, h]⟩
    rw [hg, hg']; funext i
    have h1 := th_l cs χ hB h3 ca cb e ea eb g p.1.1 i
    have h2 := th_l cs χ hB h3 ca cb e ea eb g' q.1.1 i
    rw [← h] at h1
    exact_mod_cast h2.symm.trans h1
  let f1 : Vertex → FussVtx B := Quotient.lift (s := verS) f0 fun p q h => (f0i p q).2 h
  have f1i : Function.Injective f1 := fun v v' h => by
    induction v using Quotient.inductionOn with
    | _ p => induction v' using Quotient.inductionOn with
      | _ q => exact Quotient.sound (s := verS) ((f0i p q).1 h)
  have f1m : ∀ v, f1 v ∈ verts (cpfL cs χ 2) := fun v => by
    induction v using Quotient.inductionOn with
    | _ p =>
      obtain ⟨g, hg⟩ := rep p
      show V _ (ps a b p.1.2) ∈ _
      rw [hg, PS]; exact (V1 _ (P _) g).1
  let φ : Vertex ≃ MILROT.VT χ 2 := Equiv.ofBijective (fun v => (⟨f1 v, f1m v⟩ : MILROT.VT χ 2)) ⟨fun v v' h => f1i (congrArg Subtype.val h), fun w => by
    obtain ⟨x, g, hx, -, -, h⟩ := V2 w.1 w.2
    obtain ⟨t, i⟩ := x
    obtain rfl : i = nd a b t := (pl _).1 hx
    exact ⟨mk ⟨(t, act (e g) (l t)), e g, rfl⟩, Subtype.ext ((f0e t g _).trans h.symm)⟩⟩
  have hφ : ∀ (t : ℤ) (g : W) (h), MILROT.vv (φ (mk ⟨(t, act (e g) (l t)), h⟩)) = V (t, nd a b t) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ (t, nd a b t))) := fun t g h => f0e t g h
  refine ⟨φ, e, ebij, fun s => ?_, fun w u t => ?_, fun u t => ?_⟩
  · rw [MILROT.mem_Kx, V6 0]
    constructor
    · rintro ⟨C, g, ⟨hC1, hC2⟩, hs⟩
      have hpw : ({L | ∃ x ∈ C, lab x.1 = L} : Set Label).Pairwise Compat := by
        have key : ∀ x ∈ C, ∀ y ∈ C, x.1 < y.1 → Compat (lab x.1) (lab y.1) := fun x hx y hy h => by
          obtain ⟨p1, w1, w2⟩ := hC1 x hx; obtain ⟨p2, w3, w4⟩ := hC1 y hy
          rw [ho] at w2 w4; push_cast at w2 w4
          have h0 := hC2 x hx y hy (fun h' => by rw [h'] at h; exact lt_irrefl _ h) h.le
          obtain ⟨t, i⟩ := x; obtain ⟨t', i'⟩ := y
          obtain rfl : i = nd a b t := (pl _).1 p1
          obtain rfl : i' = nd a b t' := (pl _).1 p2
          rw [form_dot cs χ hB h3 ca cb e ea eb] at h0
          refine RankTwoComplex.c_symm ⟨fun h' => h.ne' (lab_inj (s := 0) w3 (by simpa using w4) w1 (by simpa using w2) h'), t', t, rfl, rfl, by simp at h ⊢; omega, by simp at *; omega, h0⟩
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
        rcases lt_trichotomy x.1 y.1 with h | h | h
        · exact key x hx y hy h
        · exact absurd (by rw [h]) hne
        · exact RankTwoComplex.c_symm (key y hy x hx h)
      obtain ⟨Cl, hCl, hsub⟩ := ext_cluster hpw
      refine ⟨_, ⟨Cl, e g, hCl, rfl⟩, fun v hv => ?_⟩
      have h1 : MILROT.vv v ∈ C.image fun x => V x (F16.CoxeterSystem.geometricRepresentation cs g (lv χ x)) := by rw [← hs]; exact Finset.mem_image_of_mem _ hv
      obtain ⟨⟨t, i⟩, hx, hx'⟩ := Finset.mem_image.1 h1
      obtain ⟨p1, w1, w2⟩ := hC1 _ hx
      obtain rfl : i = nd a b t := (pl _).1 p1
      rw [ho] at w2
      exact ⟨mk ⟨(t, act (e g) (l t)), e g, rfl⟩, ⟨t, w1, by push_cast at w2; simp at w2 ⊢; omega, hsub ⟨_, hx, rfl⟩, rfl⟩, MILROT.vv_inj ((hφ t g _).trans hx')⟩
    · rintro ⟨_, ⟨Cl, u, hCl, rfl⟩, hs⟩
      obtain ⟨g, rfl⟩ := es u
      classical
      let C : Finset (ℤ × B) := ((Finset.Icc (0 : ℤ) 7).filter fun t => lab t ∈ Cl ∧ ∃ v ∈ s, MILROT.vv v = V (t, nd a b t) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ (t, nd a b t)))).image fun t => (t, nd a b t)
      have hC : ∀ x, x ∈ C ↔ ∃ t : ℤ, (0 ≤ t ∧ t ≤ 7) ∧ (lab t ∈ Cl ∧ ∃ v ∈ s, MILROT.vv v = V (t, nd a b t) (F16.CoxeterSystem.geometricRepresentation cs g (lv χ (t, nd a b t)))) ∧ (t, nd a b t) = x := fun x => by
        simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, and_assoc]
      refine ⟨C, g, ⟨fun x hx => ?_, fun x hx y hy hne hle => ?_⟩, ?_⟩
      · obtain ⟨t, ⟨h1, h2⟩, -, rfl⟩ := (hC x).1 hx
        refine ⟨P t, h1, ?_⟩
        rw [ho]; push_cast; simpa using h2
      · obtain ⟨t, ⟨h1, h2⟩, ⟨h5, -⟩, rfl⟩ := (hC x).1 hx
        obtain ⟨t', ⟨h1', h2'⟩, ⟨h5', -⟩, rfl⟩ := (hC y).1 hy
        have hlt : t < t' := lt_of_le_of_ne hle fun h => hne (by rw [h])
        rw [form_dot cs χ hB h3 ca cb e ea eb]
        exact compat_dot h1 hlt h2' (hCl.1 h5 h5' fun h => hlt.ne (lab_inj (s := 0) h1 (by omega) h1' (by omega) h))
      · ext w
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨_, ⟨t, h1, h2, h5, rfl⟩, rfl⟩ := hs hv
          exact ⟨(t, nd a b t), (hC _).2 ⟨t, ⟨h1, by omega⟩, ⟨h5, _, hv, hφ t g _⟩, rfl⟩, (hφ t g _).symm⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨t, -, ⟨-, v, hv, h⟩, rfl⟩ := (hC x).1 hx
          exact ⟨v, hv, h⟩
  · rw [hφ, (V5 _ (P t) u _ rfl).1 w]
    have h1 := hφ t (w * u) ⟨e (w * u), rfl⟩
    rw [F16.Glue.geometricRepresentation_mul_apply] at h1
    rw [← h1]; congr 3
    exact Subtype.ext (Prod.ext rfl (by show act (e (w * u)) (l t) = act (e w * e u) (l t); rw [map_mul]))
  · rw [hφ, (V5 _ (P t) u _ rfl).2.1, hφ]
    have hup : up χ st (t, nd a b t) = (t + 3, nd a b (t + 3)) := by
      have h1 : IsPl χ (up χ st (t, nd a b t)) := (Vu _ (P t)).1.1
      have h2 := (pl _).1 h1
      refine Prod.ext ?_ ?_
      · show t + (χ.order : ℤ) = _; rw [ho]; rfl
      · rw [h2]; show nd a b (t + (χ.order : ℤ)) = _; rw [ho]; rfl
    have h4 := (Vu _ (P t)).1.2.2
    rw [hup] at h4 ⊢
    rw [h4, map_neg]

/-- **Example 1.3, the numbers of the vertices and of the edges for the complex of Theorem 1.2.** Hand proof and fidelity: the head of the file. -/
theorem complex_counts (cs : CoxeterSystem M W) (χ : Bicolouring cs) (hB : ∀ i, i = a ∨ i = b) (h3 : M a b = 3) :
    -- `n = 2`, `h = 3`, `D = 8`
    (Fintype.card B = 2 ∧ χ.order = 3 ∧ 2 * χ.order + 2 = 8) ∧
    -- the complex is a graph with `24` vertices and `72` edges, each vertex is on an edge, and the Euler characteristic is `-48`
    (∀ s ∈ MILROT.Kx χ 2, s.card ≤ 2) ∧ Fintype.card (MILROT.VT χ 2) = 24 ∧ {s : Finset (MILROT.VT χ 2) | s ∈ MILROT.Kx χ 2 ∧ s.card = 2}.ncard = 72 ∧
    (∀ v : MILROT.VT χ 2, ∃ s ∈ MILROT.Kx χ 2, s.card = 2 ∧ v ∈ s) ∧
    (Fintype.card (MILROT.VT χ 2) : ℤ) - {s : Finset (MILROT.VT χ 2) | s ∈ MILROT.Kx χ 2 ∧ s.card = 2}.ncard = -48 ∧
    -- this complex is a deformation retract of the Milnor fibre of `⟨q, q⟩`, in the sense of Theorem 1.2
    ∃ q : B → MvPolynomial B ℂ, EvenLevels.Properties cs χ 2 q := by
  obtain ⟨φ, e, -, hK, -, -⟩ := place_link cs χ hB h3
  obtain ⟨c1, -, c2, c3, c4, -⟩ := RankTwoComplex.complex_graph
  have hc : ∀ A : Set Vertex, (φ '' A).ncard = A.ncard := fun A => Set.ncard_image_of_injective _ φ.injective
  have n1 : Fintype.card (MILROT.VT χ 2) = 24 := by rw [← Nat.card_eq_fintype_card, ← Nat.card_congr φ, c1]
  have le : ∀ s ∈ MILROT.Kx χ 2, ∃ A ∈ Facets 0, (s : Set (MILROT.VT χ 2)) ⊆ φ '' A ∧ s.card ≤ 2 := fun s hs => by
    obtain ⟨A, hA, h⟩ := (hK s).1 hs
    refine ⟨A, hA, h, ?_⟩
    have := Set.ncard_le_ncard h (Set.toFinite _)
    rwa [Set.ncard_coe_finset, hc, c3 A hA] at this
  -- an edge is the image of a facet
  have ed : ∀ s : Finset (MILROT.VT χ 2), s ∈ MILROT.Kx χ 2 ∧ s.card = 2 ↔ ∃ A ∈ Facets 0, φ '' A = (s : Set (MILROT.VT χ 2)) := fun s => by
    constructor
    · rintro ⟨hs, h2⟩
      obtain ⟨A, hA, h, -⟩ := le s hs
      exact ⟨A, hA, (Set.eq_of_subset_of_ncard_le h (by rw [hc, c3 A hA, Set.ncard_coe_finset, h2]) (Set.toFinite _)).symm⟩
    · rintro ⟨A, hA, h⟩
      refine ⟨(hK s).2 ⟨A, hA, h.symm.subset⟩, ?_⟩
      rw [← Set.ncard_coe_finset, ← h, hc, c3 A hA]
  have n2 : {s : Finset (MILROT.VT χ 2) | s ∈ MILROT.Kx χ 2 ∧ s.card = 2}.ncard = 72 := by
    have e1 : (fun s : Finset (MILROT.VT χ 2) => (s : Set (MILROT.VT χ 2))) '' {s | s ∈ MILROT.Kx χ 2 ∧ s.card = 2} = (fun A => φ '' A) '' Facets 0 := by
      ext T; constructor
      · rintro ⟨s, hs, rfl⟩; exact (ed s).1 hs
      · rintro ⟨A, hA, rfl⟩
        have h1 : ((Set.toFinite (φ '' A)).toFinset : Set (MILROT.VT χ 2)) = φ '' A := Set.Finite.coe_toFinset _
        exact ⟨_, (ed _).2 ⟨A, hA, h1.symm⟩, h1⟩
    rw [← Set.ncard_image_of_injective _ (Finset.coe_injective (α := MILROT.VT χ 2)), e1, Set.ncard_image_of_injective _ (Set.image_injective.2 φ.injective), c2]
  have ho := TypeATwo.a2_order cs χ hB h3
  refine ⟨⟨?_, ho, by rw [ho]⟩, fun s hs => (le s hs).choose_spec.2.2, n1, n2, fun v => ?_, by rw [n1, n2]; norm_num, EvenLevels.even_levels cs (TypeATwo.a2_irr hB h3) χ 2 even_two le_rfl⟩
  · rw [← Finset.card_univ, TypeATwo.univ_ab hB (ab_ne h3), Finset.card_pair (ab_ne h3)]
  · obtain ⟨A, hA, h⟩ := c4 (φ.symm v)
    have h1 : ((Set.toFinite (φ '' A)).toFinset : Set (MILROT.VT χ 2)) = φ '' A := Set.Finite.coe_toFinset _
    obtain ⟨k1, k2⟩ := (ed _).2 ⟨A, hA, h1.symm⟩
    exact ⟨_, k1, k2, by rw [Set.Finite.mem_toFinset]; exact ⟨_, h, φ.apply_symm_apply v⟩⟩

end MilnorFibres.PlaceLink
end
