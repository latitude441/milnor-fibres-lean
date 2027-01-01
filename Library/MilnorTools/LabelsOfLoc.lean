/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.CoordSelf
public import Library.MilnorTools.NormalFormGoal
public import Library.MilnorTools.ImgFlip

@[expose] public section

/-!
# Labels of the cells by the facets, from the labels at one vertex, for even level

HAND PROOF. `Q` is the flat polynomial map of even level `m`. A cell is a connected component of the set of the regular points with real value. The statement `LOC` at a vertex `v` says: the facets at `v` correspond one to one to the cells that have the ray of `v` in the closure; near the vector of `v` the image of the cell is the cone of the facet; a wall of the facet corresponds to a half turn between the two cells; the facets that are chambers go to the cones of their rays; and an edge that lies in two of the closures is common to the two facets.
(1) If `LOC` holds at each vertex, then the choice of one such map for each vertex gives the labels (`labels_of_loc`).
(2) `LOC` moves with symmetries (`loc_step`). The element `g` of `W` is one (`sy_W`). The inverse of the rotation, with the multiplication by `e^(-πi/d)`, `d` the degree of `Q`, is another (`sy_R`), because `Q` changes its sign under it. These symmetries carry the first vertices `v_i` to all vertices (`loc_all`).
(3) The chamber facets (`chf`). For `m = 2p` the facet over the farthest pair of times has the rays `e^(iα) h ω_j`, so its cone is a phase times `h` applied to the chamber. If a real multiple of an element of `W` carries the fundamental weights into the closed chamber, then it keeps the open chamber: some power of it is a positive multiple of the identity (`cham_keep`).
(4) At `v_i` a normal form gives a chart in which the coordinates are one number near 1 and one vector for each component of the diagram without the node `i`. In this chart `Q` is the product of the maps of the components. A family of cells, one for each component, lies in exactly one cell of `Q` near the point, and each cell at the point comes from exactly one family (`cell_ex`, `fam_ex`, `fam_uni`). The image cone near `ω_i` is the product of the cones of the components (`knear`), and the same is true for the star of the vertex in the fan (`star_cone`). A half turn of one component gives a half turn of the whole (`half`). So the labels of the components give the labels at `v_i` (`loc_vi`); for the chamber facets use (3) (`chm_vi`).
(5) `labels_closes` puts the parts together. The labels of the components come from the hypothesis of the induction on the rank.

FIDELITY. This is a support file. It states no printed result of the paper. The last theorem is conditional: the existence of the flat map, the theorem on the cells, the description of the star of a vertex, the normal form and the statement that each cell has a vertex are hypotheses.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

set_option linter.style.longLine false

set_option linter.deprecated false

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF)

open SOLM (IsSolm)

section Inv

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the vector of a vertex (for even `m` all pairs of the class have the same vector) -/
noncomputable def yv (v : Vx B) : B → ℝ := if h : v.Nonempty then fun j => h.some.2 j else 0

theorem yv_cl (χ : Bicolouring cs) {st : B → B} {m : ℕ} (he : Even m) (x : ℤ × B) (y : B →₀ ℝ) : yv (cl χ st m x y) = fun j => y j := by
  have h : (cl χ st m x y).Nonempty := ⟨_, cl_self χ x y⟩
  unfold yv; rw [dif_pos h]
  obtain ⟨k, hk⟩ := h.some_mem
  rw [hk]; dsimp only
  rw [sgv_even ((by exact_mod_cast he : Even (m : ℤ)).mul_right k)]

/-- `x` lists the vertices of `A` -/
def IsEn (x : B → Vx B) (A : Set (Vx B)) : Prop := Function.Injective x ∧ Set.range x = A

/-- the open cone on the vectors of `A` -/
def Cone (A : Set (Vx B)) : Set (B → ℝ) := {u | ∃ (x : B → Vx B) (c : B → ℝ), IsEn x A ∧ (∀ i, 0 < c i) ∧ u = ∑ i, c i • yv (x i)}

/-- the open face of this cone opposite to `b` -/
def Face (A : Set (Vx B)) (b : Vx B) : Set (B → ℝ) := {u | ∃ (x : B → Vx B) (c : B → ℝ), IsEn x A ∧ (∀ i, x i ≠ b → 0 < c i) ∧ (∀ i, x i = b → c i = 0) ∧ u = ∑ i, c i • yv (x i)}

/-- the open real cone on the rays `r_1(v)`, `v` in `A` -/
def RC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (A : Set (Vx B)) : Set (B → ℂ) := {z | ∃ (x : B → Vx B) (a : B → ℝ), IsEn x A ∧ (∀ i, 0 < a i) ∧ z = ∑ i, ((a i : ℝ) : ℂ) • r1 cs χ m (x i)}

theorem reenum {x x0 : B → Vx B} {A : Set (Vx B)} (h : IsEn x A) (h0 : IsEn x0 A) : ∃ σ : B ≃ B, ∀ i, x i = x0 (σ i) := by
  have h1 : ∀ i, ∃ j, x0 j = x i := fun i => by
    have : x i ∈ Set.range x0 := by rw [h0.2, ← h.2]; exact ⟨i, rfl⟩
    exact this
  choose f hf using h1
  have hinj : Function.Injective f := fun i j hij => h.1 (by rw [← hf i, ← hf j, hij])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun i => (hf i).symm⟩

theorem cone_en {x0 : B → Vx B} {A : Set (Vx B)} (h0 : IsEn x0 A) (u : B → ℝ) : u ∈ Cone A ↔ ∃ c : B → ℝ, (∀ i, 0 < c i) ∧ u = ∑ i, c i • yv (x0 i) := by
  constructor
  · rintro ⟨x, c, h, hc, rfl⟩
    obtain ⟨σ, hσ⟩ := reenum h h0
    refine ⟨fun j => c (σ.symm j), fun j => hc _, ?_⟩
    rw [← Equiv.sum_comp σ fun j => c (σ.symm j) • yv (x0 j)]; exact Finset.sum_congr rfl fun i _ => by rw [σ.symm_apply_apply, hσ i]
  · rintro ⟨c, hc, rfl⟩; exact ⟨x0, c, h0, hc, rfl⟩

theorem face_en {x0 : B → Vx B} {A : Set (Vx B)} (h0 : IsEn x0 A) (k : B) (u : B → ℝ) : u ∈ Face A (x0 k) ↔ ∃ c : B → ℝ, (∀ i, i ≠ k → 0 < c i) ∧ c k = 0 ∧ u = ∑ i, c i • yv (x0 i) := by
  constructor
  · rintro ⟨x, c, h, hc, hc', rfl⟩
    obtain ⟨σ, hσ⟩ := reenum h h0
    refine ⟨fun j => c (σ.symm j), fun j hj => hc _ (by rw [hσ, σ.apply_symm_apply]; exact fun e => hj (h0.1 e)), hc' _ (by rw [hσ, σ.apply_symm_apply]), ?_⟩
    rw [← Equiv.sum_comp σ fun j => c (σ.symm j) • yv (x0 j)]; exact Finset.sum_congr rfl fun i _ => by rw [σ.symm_apply_apply, hσ i]
  · rintro ⟨c, hc, hck, rfl⟩
    exact ⟨x0, c, h0, fun i hi => hc i fun e => hi (by rw [e]), fun i hi => by rw [h0.1 hi]; exact hck, rfl⟩

theorem rc_en {χ : Bicolouring cs} {m : ℕ} {x0 : B → Vx B} {A : Set (Vx B)} (h0 : IsEn x0 A) (z : B → ℂ) : z ∈ RC cs χ m A ↔ ∃ a : B → ℝ, (∀ i, 0 < a i) ∧ z = ∑ i, ((a i : ℝ) : ℂ) • r1 cs χ m (x0 i) := by
  constructor
  · rintro ⟨x, c, h, hc, rfl⟩
    obtain ⟨σ, hσ⟩ := reenum h h0
    refine ⟨fun j => c (σ.symm j), fun j => hc _, ?_⟩
    rw [← Equiv.sum_comp σ fun j => ((c (σ.symm j) : ℝ) : ℂ) • r1 cs χ m (x0 j)]; exact Finset.sum_congr rfl fun i _ => by rw [σ.symm_apply_apply, hσ i]
  · rintro ⟨c, hc, rfl⟩; exact ⟨x0, c, h0, hc, rfl⟩

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {C : Set (ℤ × B)} {A : Set (Vx B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {x : B → ℤ × B} {Q : (B → ℂ) → B → ℂ}

include hM hst in
theorem en_of (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) : IsEn (fun i => cl χ st m (x i) (y (x i))) A := ⟨vert_inj hM χ hst hA hx, (vert_rng hM χ hst hA hx).symm⟩

include hM hst in
theorem cone_cn (he : Even m) (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) : Cone A = Cn y x := by
  ext u
  rw [cone_en (en_of hM χ hst hA hx)]
  unfold Cn; simp only [yv_cl χ he, Set.mem_setOf_eq]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [show (∑ i, c i • fun j => (y (x i)) j) = fun j => ∑ i, c i * y (x i) j by ext j; simp [Finset.sum_apply]]

include hM hst in
theorem face_fc (he : Even m) (hA : Fct χ st m C y f A) (hx : Enu χ st m C x) (k : B) : Face A (cl χ st m (x k) (y (x k))) = Fc y x k := by
  ext u
  rw [face_en (x0 := fun i => cl χ st m (x i) (y (x i))) (en_of hM χ hst hA hx) k]
  unfold Fc; simp only [yv_cl χ he, Set.mem_setOf_eq]
  refine exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [show (∑ i, c i • fun j => (y (x i)) j) = fun j => ∑ i, c i * y (x i) j by ext j; simp [Finset.sum_apply]]

include hM hm hst in
theorem en_ex (hA : A ∈ Fcs χ st m) : ∃ x : B → Vx B, IsEn x A := by
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h.clu
  exact ⟨_, en_of hM χ hst h hx⟩

include hM hm hst in
theorem fcs_vtx (hA : A ∈ Fcs χ st m) {v : Vx B} (hv : v ∈ A) : v ∈ Vtx χ st m := by
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨a, ha, rfl⟩ := (h.vec v).1 hv
  have hLL := LL_ge hM χ hm
  rw [h.el a.1 a ((mem_Wn χ).2 ⟨ha, le_rfl, by omega⟩)]
  exact ⟨a, _, h.clu.1.pl a ha, rfl⟩

/-- **THE LABELS AT ONE VERTEX**, in invariant form -/
def LOC (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (v : Vx B) : Prop := ∃ ℓ : Set (Vx B) → Set (B → ℂ),
  (∀ A ∈ Fcs χ st m, v ∈ A → IsCell cs Q (ℓ A) ∧ r1 cs χ m v ∈ closure (ℓ A)) ∧
  (∀ Z, IsCell cs Q Z → r1 cs χ m v ∈ closure Z → ∃! A, A ∈ Fcs χ st m ∧ v ∈ A ∧ ℓ A = Z) ∧
  (∀ A ∈ Fcs χ st m, v ∈ A → ∃ ε > 0, ∀ u : B → ℝ, ‖u - yv v‖ < ε → (u ∈ Kc Q (ℓ A) ↔ u ∈ Cone A)) ∧
  (∀ A A' b b' c, WallF χ st m A A' b b' c → v ∈ A → v ≠ b → ∀ ε > 0, ∃ η ∈ Face A b, ‖η - yv v‖ < ε ∧ Half cs Q (ℓ A) (ℓ A') η (yv b)) ∧
  (∀ s A, Over χ st m A (Far χ st m s (m / 2)) → v ∈ A → ℓ A = RC cs χ m A) ∧
  ∀ A ∈ Fcs χ st m, ∀ A' ∈ Fcs χ st m, v ∈ A → v ∈ A' → ∀ k ∈ A, k ≠ v →
    (∀ ε : ℝ, 0 < ε → ∃ a : ℝ, a ∈ Set.Ioo (0 : ℝ) ε ∧ ∃ p ∈ closure (ℓ A), p ∈ closure (ℓ A') ∧ Q p = rc (yv v + a • yv k)) → k ∈ A'

/-- the chambers among the facets -/
def CHF (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop := ∀ s A, Over χ st m A (Far χ st m s (m / 2)) → ∃ (g : W) (c : ℂ), c ≠ 0 ∧ RC cs χ m A = (fun z => c • wC cs g z) '' Cham M

include hM hm hst in
/-- **from the labels at each vertex to LABELS** -/
theorem labels_of_loc (he : Even m) (h : ∀ v ∈ Vtx χ st m, LOC cs χ st m Q v) (hch : CHF cs χ st m) (hv : HASV cs χ st m Q) : ∃ lam, LABELS cs χ st m Q lam := by
  have h' : ∀ v, ∃ ℓ : Set (Vx B) → Set (B → ℂ), v ∈ Vtx χ st m → _ := fun v => by
    by_cases hv : v ∈ Vtx χ st m
    · obtain ⟨ℓ, hℓ⟩ := h v hv; exact ⟨ℓ, fun _ => hℓ⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hv⟩
  choose lam hlam using h'
  have hfcs : ∀ {C y f A}, Fct χ st m C y f A → A ∈ Fcs χ st m := fun h => (TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, h⟩⟩
  have hmem : ∀ {C y f A x}, Fct χ st m C y f A → Enu χ st m C x → ∀ i, cl χ st m (x i) (y (x i)) ∈ A := fun h hx i => (h.vec _).2 ⟨_, hx.1 i, rfl⟩
  refine ⟨lam, fun A hA v hv => (hlam v (fcs_vtx hM χ hm hst hA hv)).1 A hA hv, fun v hv => (hlam v hv).2.1, fun C y f A x hA hx i => ?_, fun C y f A x hA hx i k hik A' v' c hw ε hε => ?_, fun s A hA => ?_, fun C y f A x hA hx i k hik A' hA' hi h => ?_, hv⟩
  · have hF := hfcs hA
    have hv := hmem hA hx i
    have := (hlam _ (fcs_vtx hM χ hm hst hF hv)).2.2.1 A hF hv
    rwa [cone_cn hM χ hst he hA hx, yv_cl χ he] at this
  · have hF := hfcs hA
    have hv := hmem hA hx i
    have := (hlam _ (fcs_vtx hM χ hm hst hF hv)).2.2.2.1 A A' _ _ _ hw hv (fun e => hik (vert_inj hM χ hst hA hx e)) ε hε
    rwa [face_fc hM χ hst he hA hx, yv_cl χ he, yv_cl χ he] at this
  · have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
    obtain ⟨g, c, hc, e⟩ := hch s A hA
    exact ⟨g, c, hc, fun v hv => by rw [(hlam _ (fcs_vtx hM χ hm hst hF hv)).2.2.2.2.1 s A hA hv, e]⟩
  · have hF := hfcs hA
    have hv := hmem hA hx i
    refine (hlam _ (fcs_vtx hM χ hm hst hF hv)).2.2.2.2.2 A hF A' hA' hv hi _ (hmem hA hx k) (fun e => hik (vert_inj hM χ hst hA hx e).symm) ?_
    rw [yv_cl χ he, yv_cl χ he]; intro ε hε
    obtain ⟨a, ha, p, h1, h2, h3⟩ := h ε hε
    exact ⟨a, ha, p, h1, h2, h3⟩

end Inv

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

section Step

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ}

/-- a symmetry of the vertices (`σ`, inverse `τ`), of `V_ℂ` (`T`) and of `V` (`S`) -/
structure Sy (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (σ τ : Vx B → Vx B) (T : (B → ℂ) ≃L[ℂ] (B → ℂ)) (S : (B → ℝ) ≃L[ℝ] (B → ℝ)) : Prop where
  ts : ∀ v ∈ Vtx χ st m, τ (σ v) = v
  st' : ∀ v ∈ Vtx χ st m, σ (τ v) = v
  vs : ∀ v ∈ Vtx χ st m, σ v ∈ Vtx χ st m
  vt : ∀ v ∈ Vtx χ st m, τ v ∈ Vtx χ st m
  fs : ∀ A ∈ Fcs χ st m, σ '' A ∈ Fcs χ st m
  ft : ∀ A ∈ Fcs χ st m, τ '' A ∈ Fcs χ st m
  wl : ∀ A A' b b' c, WallF χ st m A A' b b' c → ∃ c', WallF χ st m (τ '' A) (τ '' A') (τ b) (τ b') c'
  ov : ∀ s A, Over χ st m A (Far χ st m s (m / 2)) → ∃ s', Over χ st m (τ '' A) (Far χ st m s' (m / 2))
  rr' : ∀ v ∈ Vtx χ st m, r1 cs χ m (σ v) = T (r1 cs χ m v)
  yy : ∀ v ∈ Vtx χ st m, yv (σ v) = S (yv v)
  rg : ∀ z, T z ∈ Rg cs ↔ z ∈ Rg cs
  q1 : ∀ z η (c : ℂ) y, Q z = rc η + c • rc y → Q (T z) = rc (S η) + c • rc (S y)
  q2 : ∀ z η (c : ℂ) y, Q z = rc η + c • rc y → Q (T.symm z) = rc (S.symm η) + c • rc (S.symm y)

variable {σ τ : Vx B → Vx B} {T : (B → ℂ) ≃L[ℂ] (B → ℂ)} {S : (B → ℝ) ≃L[ℝ] (B → ℝ)}

theorem real_iff (z : B → ℂ) : (∀ i, (Q z i).im = 0) ↔ ∃ v, Q z = rc v :=
  ⟨fun h => ⟨fun i => (Q z i).re, funext fun i => Complex.ext (by simp [rc]) (by simp [rc, h i])⟩, fun ⟨v, h⟩ i => by rw [h]; simp [rc]⟩

theorem rc0 (v : B → ℝ) : rc v = rc v + (0 : ℂ) • rc v := by simp

theorem Sy.xr (h : Sy cs χ st m Q σ τ T S) (z : B → ℂ) : T z ∈ Xr cs Q ↔ z ∈ Xr cs Q := by
  change (T z ∈ Rg cs ∧ ∀ i, (Q (T z) i).im = 0) ↔ (z ∈ Rg cs ∧ ∀ i, (Q z i).im = 0)
  rw [h.rg, real_iff, real_iff]
  refine and_congr_right fun _ => ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩
  · have := h.q2 _ _ _ _ (hv.trans (rc0 v))
    rw [ContinuousLinearEquiv.symm_apply_apply, ← rc0] at this; exact ⟨_, this⟩
  · have := h.q1 _ _ _ _ (hv.trans (rc0 v))
    rw [← rc0] at this; exact ⟨_, this⟩

theorem Sy.xi (h : Sy cs χ st m Q σ τ T S) : T '' Xr cs Q = Xr cs Q := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩; exact (h.xr χ w).2 hw
  · intro hz; exact ⟨T.symm z, (h.xr χ _).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz), T.apply_symm_apply z⟩

theorem Sy.cell (h : Sy cs χ st m Q σ τ T S) (Z : Set (B → ℂ)) : IsCell cs Q (T '' Z) ↔ IsCell cs Q Z := by
  constructor
  · rintro ⟨z, hz, e⟩
    refine ⟨T.symm z, (h.xr χ _).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz), ?_⟩
    have h1 := T.toHomeomorph.image_connectedComponentIn (s := Xr cs Q) (x := T.symm z) ((h.xr χ _).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz))
    simp only [ContinuousLinearEquiv.coe_toHomeomorph, h.xi, ContinuousLinearEquiv.apply_symm_apply] at h1
    exact Set.image_injective.2 T.injective (e.trans h1.symm)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨T z, (h.xr χ _).2 hz, ?_⟩
    have h1 := T.toHomeomorph.image_connectedComponentIn (s := Xr cs Q) (x := z) hz
    simp only [ContinuousLinearEquiv.coe_toHomeomorph, h.xi] at h1; exact h1

theorem clos_im (T : (B → ℂ) ≃L[ℂ] (B → ℂ)) (Z : Set (B → ℂ)) (z : B → ℂ) : T z ∈ closure (T '' Z) ↔ z ∈ closure Z := by
  have : closure (T '' Z) = T '' closure Z := (T.toHomeomorph.image_closure Z).symm
  rw [this]; exact T.injective.mem_set_image

theorem Sy.kc (h : Sy cs χ st m Q σ τ T S) (Z : Set (B → ℂ)) (u : B → ℝ) : u ∈ Kc Q (T '' Z) ↔ S.symm u ∈ Kc Q Z := by
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    have := h.q2 _ _ _ _ (e.trans (rc0 u))
    rw [ContinuousLinearEquiv.symm_apply_apply, ← rc0] at this
    exact ⟨z, hz, this⟩
  · rintro ⟨z, hz, e⟩
    have := h.q1 _ _ _ _ (e.trans (rc0 _))
    rw [ContinuousLinearEquiv.apply_symm_apply, ← rc0] at this
    exact ⟨_, ⟨z, hz, rfl⟩, this⟩

theorem Sy.half (h : Sy cs χ st m Q σ τ T S) {Z Z' : Set (B → ℂ)} {η y : B → ℝ} (H : Half cs Q Z Z' η y) : Half cs Q (T '' Z) (T '' Z') (S η) (S y) := by
  obtain ⟨a₀, L, h0, h1, h2⟩ := H
  refine ⟨a₀, fun a θ => T (L a θ), h0, T.continuous.comp_continuousOn h1, fun a ha => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 a ha
  exact ⟨⟨_, h3, rfl⟩, ⟨_, h4, rfl⟩, fun θ hθ => ⟨(h.rg _).2 (h5 θ hθ).1, h.q1 _ _ _ _ (h5 θ hθ).2⟩⟩

include hM hm hst in
theorem Sy.en (h : Sy cs χ st m Q σ τ T S) {A : Set (Vx B)} (hA : A ∈ Fcs χ st m) : ∃ x : B → Vx B, IsEn x A ∧ IsEn (fun i => τ (x i)) (τ '' A) ∧ ∀ i, x i ∈ Vtx χ st m := by
  obtain ⟨x, hx⟩ := en_ex hM χ hm hst hA
  have hv : ∀ i, x i ∈ Vtx χ st m := fun i => fcs_vtx hM χ hm hst hA (by rw [← hx.2]; exact ⟨i, rfl⟩)
  refine ⟨x, hx, ⟨fun i j hij => hx.1 ?_, by rw [← hx.2, ← Set.range_comp]; rfl⟩, hv⟩
  have := congrArg σ hij
  dsimp only at this
  rwa [h.st' _ (hv i), h.st' _ (hv j)] at this

theorem Sy.yt (h : Sy cs χ st m Q σ τ T S) {v : Vx B} (hv : v ∈ Vtx χ st m) : yv v = S (yv (τ v)) := by rw [← h.yy _ (h.vt v hv), h.st' v hv]

theorem Sy.rt (h : Sy cs χ st m Q σ τ T S) {v : Vx B} (hv : v ∈ Vtx χ st m) : r1 cs χ m v = T (r1 cs χ m (τ v)) := by rw [← h.rr' _ (h.vt v hv), h.st' v hv]

include hM hm hst in
/-- **one step** -/
theorem loc_step (h : Sy cs χ st m Q σ τ T S) {v : Vx B} (hv : v ∈ Vtx χ st m) (H : LOC cs χ st m Q v) : LOC cs χ st m Q (σ v) := by
  obtain ⟨ℓ, l1, l2, l3, l4, l5, l6⟩ := H
  have sub : ∀ {A}, A ∈ Fcs χ st m → ∀ u ∈ A, u ∈ Vtx χ st m := fun hA u hu => fcs_vtx hM χ hm hst hA hu
  have tv : ∀ {A}, A ∈ Fcs χ st m → σ v ∈ A → v ∈ τ '' A := fun hA hvA => ⟨_, hvA, h.ts v hv⟩
  have sta : ∀ {A}, A ∈ Fcs χ st m → σ '' (τ '' A) = A := fun {A} hA => by
    rw [Set.image_image]; ext u; constructor
    · rintro ⟨w, hw, rfl⟩; dsimp only; rw [h.st' w (sub hA w hw)]; exact hw
    · intro hu; exact ⟨u, hu, h.st' u (sub hA u hu)⟩
  have tsa : ∀ {A}, A ∈ Fcs χ st m → τ '' (σ '' A) = A := fun {A} hA => by
    rw [Set.image_image]; ext u; constructor
    · rintro ⟨w, hw, rfl⟩; dsimp only; rw [h.ts w (sub hA w hw)]; exact hw
    · intro hu; exact ⟨u, hu, h.ts u (sub hA u hu)⟩
  refine ⟨fun A => T '' ℓ (τ '' A), fun A hA hvA => ?_, fun Z hZ hr => ?_, fun A hA hvA => ?_, fun A A' b b' c hw hvA hb ε hε => ?_, fun s A hA hvA => ?_, fun A hA A' hA' hvA hvA' k hk hkv H => ?_⟩
  · obtain ⟨g1, g2⟩ := l1 _ (h.ft A hA) (tv hA hvA)
    exact ⟨(h.cell χ _).2 g1, by rw [h.rr' v hv]; exact (clos_im T _ _).2 g2⟩
  · have e : T '' (T.symm '' Z) = Z := by rw [Set.image_image]; simp
    have hZ0 : IsCell cs Q (T.symm '' Z) := (h.cell χ _).1 (by rw [e]; exact hZ)
    have hr0 : r1 cs χ m v ∈ closure (T.symm '' Z) := by rw [← clos_im T, e, ← h.rr' v hv]; exact hr
    obtain ⟨A, ⟨a1, a2, a3⟩, a4⟩ := l2 _ hZ0 hr0
    refine ⟨σ '' A, ⟨h.fs A a1, ⟨v, a2, rfl⟩, by dsimp only; rw [tsa a1, a3, e]⟩, ?_⟩
    rintro A' ⟨b1, b2, b3⟩
    rw [← a4 (τ '' A') ⟨h.ft A' b1, tv b1 b2, by rw [← b3]; dsimp only; rw [Set.image_image]; simp⟩, sta b1]
  · obtain ⟨ε, he, h3⟩ := l3 _ (h.ft A hA) (tv hA hvA)
    obtain ⟨x, hx, hx', hxv⟩ := h.en hM χ hm hst hA
    have hc : ContinuousAt (fun u => ‖S.symm u - yv v‖) (S (yv v)) := by fun_prop
    have hev : ∀ᶠ u in 𝓝 (S (yv v)), ‖S.symm u - yv v‖ < ε := hc.eventually (Iio_mem_nhds (by simpa using he))
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨r, hr, fun u hu => ?_⟩
    rw [h.yy v hv] at hu
    rw [h.kc χ, h3 _ (hb (by rw [dist_eq_norm]; exact hu)), cone_en hx, cone_en hx']
    refine exists_congr fun c => and_congr_right fun _ => ?_
    rw [ContinuousLinearEquiv.symm_apply_eq, map_sum]
    simp only [map_smul]
    rw [Finset.sum_congr rfl fun i _ => by rw [← h.yt χ (hxv i)]]
  · obtain ⟨c', hw'⟩ := h.wl _ _ _ _ _ hw
    have hA : A ∈ Fcs χ st m := by
      obtain ⟨C, C', b₁, b₁', c₀, y, y', f, f', hW⟩ := TUBE.wd_of hM χ hm hst hw
      exact (TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, hW.fa⟩⟩
    have hbA : b ∈ A := (TUBE.wall1 hM χ hm hst hw).1
    obtain ⟨x, hx, hx', hxv⟩ := h.en hM χ hm hst hA
    obtain ⟨k, hk⟩ : ∃ k, x k = b := by have : b ∈ Set.range x := by rw [hx.2]; exact hbA
                                        exact this
    have hc : ContinuousAt (fun u => ‖S u - S (yv v)‖) (yv v) := by fun_prop
    have hev : ∀ᶠ u in 𝓝 (yv v), ‖S u - S (yv v)‖ < ε := hc.eventually (Iio_mem_nhds (by simpa using hε))
    obtain ⟨r, hr, hb'⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨η, e1, e2, e3⟩ := l4 _ _ _ _ _ hw' (tv hA hvA) (fun e => hb (by rw [e, h.st' b (sub hA b hbA)])) r hr
    refine ⟨S η, ?_, by rw [h.yy v hv]; exact hb' (by rw [dist_eq_norm]; exact e2), ?_⟩
    · subst hk
      rw [face_en (x0 := fun i => τ (x i)) hx' k] at e1
      rw [face_en hx k]
      obtain ⟨c, c1, c2, c3⟩ := e1
      refine ⟨c, c1, c2, ?_⟩
      rw [c3, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← h.yt χ (hxv i)]
    · rw [h.yt χ (sub hA b hbA)]; exact h.half χ e3
  · obtain ⟨s', hs'⟩ := h.ov s A hA
    have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
    obtain ⟨x, hx, hx', hxv⟩ := h.en hM χ hm hst hF
    dsimp only
    rw [l5 s' _ hs' (tv hF hvA)]
    ext z
    rw [rc_en hx]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨a, a1, rfl⟩ := (rc_en hx' w).1 hw
      refine ⟨a, a1, ?_⟩
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← h.rt χ (hxv i)]
    · rintro ⟨a, a1, rfl⟩
      refine ⟨_, (rc_en hx' _).2 ⟨a, a1, rfl⟩, ?_⟩
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← h.rt χ (hxv i)]
  · have hkV := sub hA k hk
    have h7 := l6 _ (h.ft A hA) _ (h.ft A' hA') (tv hA hvA) (tv hA' hvA') (τ k) ⟨k, hk, rfl⟩ (fun e => hkv (by rw [← e, h.st' k hkV])) fun ε hε => by
      obtain ⟨a, ha, p, p1, p2, p3⟩ := H ε hε
      refine ⟨a, ha, T.symm p, (clos_im T _ _).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact p1), (clos_im T _ _).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact p2), ?_⟩
      have := h.q2 _ _ _ _ (p3.trans (rc0 _))
      rw [← rc0, map_add, map_smul, h.yy v hv, ContinuousLinearEquiv.symm_apply_apply, h.yt χ hkV, ContinuousLinearEquiv.symm_apply_apply] at this
      exact this
    obtain ⟨u, hu, e⟩ := h7
    have := congrArg σ e
    rw [h.st' u (sub hA' u hu), h.st' k hkV] at this
    rw [← this]; exact hu

end Step

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

section Two

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

theorem wC_add (g : W) (z w : B → ℂ) : wC cs g (z + w) = wC cs g z + wC cs g w := by
  unfold wC; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply, add_smul]

theorem ri_split (z : B → ℂ) : ∃ x y : B →₀ ℝ, z = cv x + Complex.I • cv y :=
  ⟨Finsupp.equivFunOnFinite.symm fun i => (z i).re, Finsupp.equivFunOnFinite.symm fun i => (z i).im, by
    funext i
    show z i = (((z i).re : ℝ) : ℂ) + Complex.I * (((z i).im : ℝ) : ℂ)
    rw [mul_comm]; exact (Complex.re_add_im (z i)).symm⟩

theorem wC_mul (g h : W) (z : B → ℂ) : wC cs (g * h) z = wC cs g (wC cs h z) := by
  obtain ⟨x, y, rfl⟩ := ri_split z
  simp only [wC_add, wC_smul, wC_cv, rho_mul]

theorem wC_one (z : B → ℂ) : wC cs 1 z = z := by
  obtain ⟨x, y, rfl⟩ := ri_split z
  simp only [wC_add, wC_smul, wC_cv, rho_one]

/-- `g` on `V_ℂ` -/
noncomputable def TW (cs : CoxeterSystem M W) (g : W) : (B → ℂ) ≃L[ℂ] (B → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := wC cs g, invFun := wC cs g⁻¹, map_add' := wC_add g, map_smul' := wC_smul g
    left_inv := fun z => by rw [← wC_mul, inv_mul_cancel, wC_one]
    right_inv := fun z => by rw [← wC_mul, mul_inv_cancel, wC_one] }

theorem TW_ap (g : W) (z : B → ℂ) : TW cs g z = wC cs g z := rfl

/-- `g` on `V`, in coordinates -/
noncomputable def SWf (cs : CoxeterSystem M W) (g : W) (u : B → ℝ) : B → ℝ := fun j => ρ cs g (Finsupp.equivFunOnFinite.symm u) j

theorem SWf_ap (g : W) (y : B →₀ ℝ) : SWf cs g (fun j => y j) = fun j => ρ cs g y j := by
  unfold SWf; rw [show (Finsupp.equivFunOnFinite.symm fun j => y j) = y from Finsupp.equivFunOnFinite.symm_apply_apply y]

noncomputable def SW (cs : CoxeterSystem M W) (g : W) : (B → ℝ) ≃L[ℝ] (B → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := SWf cs g, invFun := SWf cs g⁻¹
    map_add' := fun u v => by
      funext j; unfold SWf
      rw [show Finsupp.equivFunOnFinite.symm (u + v) = Finsupp.equivFunOnFinite.symm u + Finsupp.equivFunOnFinite.symm v by ext; simp, map_add]; rfl
    map_smul' := fun c u => by
      funext j; unfold SWf
      rw [show Finsupp.equivFunOnFinite.symm (c • u) = c • Finsupp.equivFunOnFinite.symm u by ext; simp, map_smul]; rfl
    left_inv := fun u => by
      have h : u = fun j => (Finsupp.equivFunOnFinite.symm u) j := rfl
      conv_lhs => rw [h, SWf_ap, SWf_ap, rho_inv]
      rfl
    right_inv := fun u => by
      have h : u = fun j => (Finsupp.equivFunOnFinite.symm u) j := rfl
      conv_lhs => rw [h, SWf_ap, SWf_ap, ← rho_mul, mul_inv_cancel, rho_one]
      rfl }

theorem SW_ap (g : W) (u : B → ℝ) : SW cs g u = SWf cs g u := rfl

theorem wC_rc (g : W) (u : B → ℝ) : wC cs g (rc u) = rc (SWf cs g u) := by
  have h : u = fun j => (Finsupp.equivFunOnFinite.symm u) j := rfl
  conv_lhs => rw [h, rc_cv, wC_cv]
  rfl

/-- the mirrors are kept by `W` (from the derivative of `Q`) -/
theorem rg_wC (hQ : IsQ cs χ m Q) (g : W) (z : B → ℂ) : wC cs g z ∈ Rg cs ↔ z ∈ Rg cs := by
  rw [← hQ.inv, ← hQ.inv]
  have h1 : (fun z => Q (TW cs g z)) = fun z => TW cs g (Q z) := funext fun z => hQ.equi g z
  have h2 : fderiv ℂ (fun z => Q (TW cs g z)) z = (fderiv ℂ Q (TW cs g z)).comp (TW cs g : (B → ℂ) →L[ℂ] (B → ℂ)) := (TW cs g).comp_right_fderiv (f := Q) (x := z)
  have h3 : fderiv ℂ (fun z => TW cs g (Q z)) z = (TW cs g : (B → ℂ) →L[ℂ] (B → ℂ)).comp (fderiv ℂ Q z) := (TW cs g).comp_fderiv (f := Q) (x := z)
  rw [h1, h3] at h2
  rw [← TW_ap, ← ContinuousLinearMap.isInvertible_comp_equiv (f := fderiv ℂ Q (TW cs g z)) (e := TW cs g), ← h2, ContinuousLinearMap.isInvertible_equiv_comp]

include hM hst in
theorem r1_W (g : W) {v : Vx B} (hv : v ∈ Vtx χ st m) : r1 cs χ m (Wa cs g v) = wC cs g (r1 cs χ m v) := by
  obtain ⟨x, g', hx, rfl⟩ := hv
  rw [Wa_cl, r1_cl, r1_cl, wC_smul, wC_cv]

include hM hm hst in
/-- **the symmetry `g`** -/
theorem sy_W (he : Even m) (hQ : IsQ cs χ m Q) (g : W) : Sy cs χ st m Q (Wa cs g) (Wa cs g⁻¹) (TW cs g) (SW cs g) := by
  have key : ∀ (g : W) z η (c : ℂ) y, Q z = rc η + c • rc y → Q (wC cs g z) = rc (SWf cs g η) + c • rc (SWf cs g y) := fun g z η c y h => by
    rw [hQ.equi, h, wC_add, wC_smul, wC_rc, wC_rc]
  have vtx : ∀ g : W, ∀ v ∈ Vtx χ st m, Wa cs g v ∈ Vtx χ st m := by
    rintro g _ ⟨x, g', hx, rfl⟩; exact ⟨x, g * g', hx, by rw [Wa_cl, rho_mul]⟩
  have inv : ∀ g : W, ∀ v ∈ Vtx χ st m, Wa cs g⁻¹ (Wa cs g v) = v := by
    rintro g _ ⟨x, g', hx, rfl⟩; rw [Wa_cl, Wa_cl, rho_inv]
  refine ⟨inv g, fun v hv => by simpa using inv g⁻¹ v hv, vtx g, vtx g⁻¹, fun A hA => fcs_W χ g hA, fun A hA => fcs_W χ g⁻¹ hA, ?_, ?_, fun v hv => r1_W hM χ hst g hv, ?_, fun z => rg_wC χ hQ g z, key g, key g⁻¹⟩
  · rintro A A' b b' c ⟨C, C', b₁, b₁', c₀, g', h1, rfl, rfl, rfl, rfl, h2⟩
    refine ⟨fun u => c (Wa cs g u), C, C', b₁, b₁', c₀, g⁻¹ * g', h1, fac_W χ C _ _ _, fac_W χ C' _ _ _, by rw [Wa_cl, rho_mul], by rw [Wa_cl, rho_mul], fun e he => ?_⟩
    dsimp only
    rw [Wa_cl, ← rho_mul, mul_inv_cancel_left]; exact h2 e he
  · rintro s A ⟨hC, g', s', rfl⟩
    exact ⟨s, hC, g⁻¹ * g', s', fac_W χ _ _ _ _⟩
  · rintro _ ⟨x, g', hx, rfl⟩
    rw [Wa_cl, yv_cl χ he, yv_cl χ he, SW_ap, SWf_ap]

/-- `e^(-πi/d)` -/
noncomputable def er (χ : Bicolouring cs) (m : ℕ) : ℂ := Complex.exp (((-(Real.pi / (deg χ m : ℝ)) : ℝ) : ℂ) * Complex.I)

theorem er_ne : er χ m ≠ 0 := Complex.exp_ne_zero _

theorem er_pow : er χ m ^ deg χ m = -1 := by
  unfold er
  have hd : (deg χ m : ℂ) ≠ 0 := by exact_mod_cast deg_ne χ
  rw [← Complex.exp_nat_mul, show (deg χ m : ℂ) * (((-(Real.pi / (deg χ m : ℝ)) : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) by push_cast; field_simp, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

noncomputable def TR (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : (B → ℂ) ≃L[ℂ] (B → ℂ) := (LinearEquiv.smulOfNeZero ℂ (B → ℂ) (er χ m) (er_ne χ)).toContinuousLinearEquiv

theorem TR_ap (z : B → ℂ) : TR cs χ m z = er χ m • z := rfl

theorem TR_sy (z : B → ℂ) : (TR cs χ m).symm z = (er χ m)⁻¹ • z := by
  rw [ContinuousLinearEquiv.symm_apply_eq, TR_ap, smul_smul, mul_inv_cancel₀ (er_ne χ), one_smul]

theorem rc_neg (v : B → ℝ) : rc (-v) = -rc v := by funext i; simp [rc]

include hM hm hst in
/-- **the symmetry `R⁻¹`** -/
theorem sy_R (he : Even m) (hQ : IsQ cs χ m Q) (hrot : LINKM.ROT cs χ st m) : Sy cs χ st m Q (Ri χ st) (Rm χ st) (TR cs χ m) (ContinuousLinearEquiv.neg ℝ) := by
  have key : ∀ (e : ℂ), e ^ deg χ m = -1 → ∀ z η (c : ℂ) y, Q z = rc η + c • rc y → Q (e • z) = rc (-η) + c • rc (-y) := fun e he z η c y h => by
    rw [hQ.hom, he, h, rc_neg, rc_neg, smul_neg, neg_one_smul, neg_add]
  have hrr : ∀ v ∈ Vtx χ st m, Rm χ st (Ri χ st v) = v := by
    rintro _ ⟨x, g, hx, rfl⟩; rw [Ri_cl hM χ hst, Rm_cl hM χ hst, dn_up hM χ hst, neg_neg]
  refine ⟨hrr, fun v hv => Ri_R hM χ hst hv, fun v hv => vRi hM χ hst hv, fun v hv => vR hM χ hst hv, fun A hA => fcs_Ri hM χ hm hst hA, fun A hA => fcs_R hM χ hm hst hA, ?_, ?_, ?_, ?_, ?_, key _ (er_pow χ), ?_⟩
  · intro A A' b b' c hw
    obtain ⟨q', h, -⟩ := hrot.2 A A' b b' c hw; exact ⟨q', h⟩
  · rintro s A ⟨hC, g', s', rfl⟩
    have h1 : dn χ st '' Far χ st m s (m / 2) = Far χ st m (s - χ.order) (m / 2) := by
      ext x; constructor
      · rintro ⟨x, ⟨y, hy, h2, k, rfl⟩, rfl⟩
        exact ⟨dn χ st y, dn_pl hM χ hst hy, by unfold dn; dsimp only; rcases h2 with h2 | h2 <;> [left; right] <;> rw [h2] <;> ring, k, by rw [sh_dn hM χ hst]⟩
      · rintro ⟨y, hy, h2, k, rfl⟩
        exact ⟨up χ st (shk χ st m k y), ⟨up χ st y, up_pl' hM χ hst hy, by unfold FUSSPL.up; dsimp only; rcases h2 with h2 | h2 <;> [left; right] <;> rw [h2] <;> ring, k, by rw [sh_up hM χ hst]⟩, dn_up hM χ hst _⟩
    refine ⟨s - χ.order, ?_, g', s' - χ.order, by rw [← h1]; exact fac_dn hM χ hst _ _ _⟩
    rw [← h1]
    exact cl_map χ (dn_up hM χ hst) (up_dn hM χ hst) (fun _ h => PC_dn hM χ hst h) (fun _ h => PC_up hM χ hst h) hC
  · rintro _ ⟨x, g, hx, rfl⟩
    rw [Ri_cl hM χ hst, r1_cl, r1_cl, TR_ap, smul_smul, show cv (-(ρ cs g (lv χ x))) = (-1 : ℂ) • cv (ρ cs g (lv χ x)) by funext i; simp [cv], smul_smul]
    congr 1
    unfold er
    rw [← Complex.exp_add, mul_neg_one, ← Complex.exp_add_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    obtain ⟨q, hq⟩ := id he
    have h2 : deg χ m = q * χ.order + 1 := by unfold deg; congr 2; omega
    rw [h2, hq]
    have hdC : ((q : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : q * χ.order + 1 ≠ 0)
    have hI : ((q : ℂ) * χ.order + 1) * ((q : ℂ) * χ.order + 1)⁻¹ = 1 := mul_inv_cancel₀ hdC
    unfold FUSSPL.up; dsimp only
    push_cast
    rw [show ((q : ℂ) + q) * χ.order + 2 = 2 * (q * χ.order + 1) by ring]
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (Real.pi * Complex.I) * hI
  · rintro _ ⟨x, g, hx, rfl⟩
    rw [Ri_cl hM χ hst, yv_cl χ he, yv_cl χ he]; rfl
  · intro z
    rw [TR_ap]
    unfold Rg; simp only [Set.mem_setOf_eq, map_smul, smul_eq_mul]
    refine forall_congr' fun u => imp_congr_right fun _ => ?_
    rw [ne_eq, mul_eq_zero, not_or]; exact and_iff_right (er_ne χ)
  · intro z η c y h
    rw [TR_sy]
    exact key _ (by rw [inv_pow, er_pow]; norm_num) z η c y h

include hM hm hst in
/-- **from the vertices `v_j` to all vertices** -/
theorem loc_all (he : Even m) (hQ : IsQ cs χ m Q) (hrot : LINKM.ROT cs χ st m) (h0 : ∀ j, LOC cs χ st m Q (LINKM.vt χ st m j 1)) : ∀ v ∈ Vtx χ st m, LOC cs χ st m Q v := by
  have hva : ∀ j, IsPl χ (LINKM.va χ j) := fun j => by unfold LINKM.va IsPl; cases h : χ.colour j <;> simp [h]
  have hva2 : ∀ j, (LINKM.va χ j).2 = j := fun j => by unfold LINKM.va; split_ifs <;> rfl
  have hvt : ∀ j g, LINKM.vt χ st m j g ∈ Vtx χ st m := fun j g => ⟨LINKM.va χ j, g * (Fw χ (LINKM.va χ j).1)⁻¹, hva j, by
    unfold LINKM.vt lv; rw [hva2, rho_mul, rho_inv]⟩
  have hW : ∀ j g, LOC cs χ st m Q (LINKM.vt χ st m j g) := fun j g => by
    have := loc_step hM χ hm hst (sy_W hM χ hm hst he hQ g) (hvt j 1) (h0 j)
    unfold LINKM.vt at this ⊢; rwa [Wa_cl, rho_one] at this
  have hR : ∀ k : ℕ, ∀ v ∈ Vtx χ st m, LOC cs χ st m Q ((Rm χ st)^[k] v) → LOC cs χ st m Q v := by
    intro k
    induction k with
    | zero => intro v _ h; exact h
    | succ k ih =>
      intro v hv h
      rw [Function.iterate_succ_apply] at h
      have h1 := ih _ (vR hM χ hst hv) h
      have := loc_step hM χ hm hst (sy_R hM χ hm hst he hQ hrot) (vR hM χ hst hv) h1
      rwa [Ri_R hM χ hst hv] at this
  intro v hv
  obtain ⟨n, j, g, rfl⟩ := hrot.1 v hv
  refine hR (n * (m * χ.order + 1)) _ hv ?_
  rw [← Function.iterate_add_apply, show n * (m * χ.order + 1) + n = (m * χ.order + 2) * n by ring, Function.iterate_mul]
  rw [Function.iterate_fixed (R_L hM χ hst (hvt j g))]
  exact hW j g

end Two

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

section Chm

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ} {A : Set (Vx B)}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

local notation "φ" => F16.CoxeterMatrix.geometricForm M

theorem cv_sum (a : B → ℝ) (v : B → B →₀ ℝ) : cv (∑ j, a j • v j) = ∑ j, ((a j : ℝ) : ℂ) • cv (v j) := by
  funext k; rw [Finset.sum_apply]; unfold cv; rw [Finset.sum_apply']; push_cast; exact Finset.sum_congr rfl fun j _ => by simp

include cs in
theorem om_exp (u : B →₀ ℝ) : u = ∑ j, (2 * φ (simpleRoot j) u) • ω j := by
  rw [← sub_eq_zero]
  refine nondeg (cs := cs) fun i => ?_
  rw [map_sub, map_sum]
  simp only [map_smul, gf_om (cs := cs), smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ i)]; ring

include cs in
theorem gf_sum (a : B → ℝ) (i : B) : φ (simpleRoot i) (∑ j, a j • ω j) = a i / 2 := by
  rw [map_sum]; simp only [map_smul, gf_om (cs := cs), smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]; simp; ring

/-- the open chamber, in `V` -/
def Cc (M : CoxeterMatrix B) : Set (B →₀ ℝ) := {u | ∀ j, 0 < F16.CoxeterMatrix.geometricForm M (simpleRoot j) u}

/-- the closed chamber, in `V` -/
def Cd (M : CoxeterMatrix B) : Set (B →₀ ℝ) := {u | ∀ j, 0 ≤ F16.CoxeterMatrix.geometricForm M (simpleRoot j) u}

theorem cham_cc : Cham M = cv '' Cc M := by
  ext z; constructor
  · rintro ⟨v, rfl, hv⟩
    refine ⟨Finsupp.equivFunOnFinite.symm v, fun j => ?_, rfl⟩
    have := hv j
    rwa [show rc v = cv (Finsupp.equivFunOnFinite.symm v) from rfl, CLSOL.pr_cv, Complex.ofReal_re] at this
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun j => u j, rfl, fun j => by rw [rc_cv, CLSOL.pr_cv, Complex.ofReal_re]; exact hu j⟩

theorem cv_inj {u v : B →₀ ℝ} (h : cv u = cv v) : u = v := Finsupp.ext fun i => by have := congrFun h i; simpa [cv] using this

theorem cham_clos {z : B → ℂ} (h : z ∈ closure (Cham M)) : z ∈ cv '' Cd M := by
  have h1 : IsClosed {z : B → ℂ | (∀ i, (z i).im = 0) ∧ ∀ j, 0 ≤ (pr M (simpleRoot j) z).re} := by
    rw [Set.setOf_and]
    refine IsClosed.inter ?_ ?_
    · simp only [Set.setOf_forall]; exact isClosed_iInter fun i => isClosed_eq (Complex.continuous_im.comp (continuous_apply i)) continuous_const
    · simp only [Set.setOf_forall]; exact isClosed_iInter fun j => isClosed_le continuous_const (Complex.continuous_re.comp (LinearMap.continuous_of_finiteDimensional _))
  have h2 := closure_minimal (s := Cham M) (by
    rw [cham_cc]; rintro _ ⟨u, hu, rfl⟩
    exact ⟨fun i => by simp [cv], fun j => by rw [CLSOL.pr_cv, Complex.ofReal_re]; exact (hu j).le⟩) h1 h
  have h3 : z = cv (Finsupp.equivFunOnFinite.symm fun i => (z i).re) := funext fun i => Complex.ext rfl (by rw [h2.1 i]; simp [cv])
  refine ⟨_, fun j => ?_, h3.symm⟩
  have := h2.2 j
  rwa [h3, CLSOL.pr_cv, Complex.ofReal_re] at this

include cs in
/-- **a real multiple of an element of `W` that carries the fundamental weights into the closed chamber keeps the open chamber** -/
theorem cham_keep {r : ℝ} (hr : r ≠ 0) (x : W) (h : ∀ j, r • ρ cs x (ω j) ∈ Cd M) : (fun u => r • ρ cs x u) '' Cc M = Cc M := by
  set T : (B →₀ ℝ) → B →₀ ℝ := fun u => r • ρ cs x u with hT
  have add : ∀ u v, T (u + v) = T u + T v := fun u v => by rw [hT]; dsimp only; rw [map_add, smul_add]
  have sm : ∀ (c : ℝ) u, T (c • u) = c • T u := fun c u => by rw [hT]; dsimp only; rw [map_smul, smul_comm]
  have h1 : ∀ u ∈ Cd M, T u ∈ Cd M := fun u hu k => by
    have e : T u = ∑ j, (2 * φ (simpleRoot j) u) • T (ω j) := by
      rw [hT]; dsimp only; conv_lhs => rw [om_exp (cs := cs) u]
      rw [map_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]
    rw [e, map_sum]
    exact Finset.sum_nonneg fun j _ => by rw [map_smul, smul_eq_mul]; exact mul_nonneg (mul_nonneg (by norm_num) (hu j)) (h j k)
  have hit : ∀ (n : ℕ) u, T^[n] u = r ^ n • ρ cs (x ^ n) u := by
    intro n; induction n with
    | zero => intro u; simp
    | succ n ih => intro u; rw [Function.iterate_succ_apply', ih, sm, hT]; dsimp only; rw [← rho_mul, smul_smul, pow_succ, pow_succ']
  have hn := orderOf_pos x
  set n := orderOf x with hn'
  set T' : (B →₀ ℝ) → B →₀ ℝ := fun u => r⁻¹ • ρ cs x⁻¹ u with hT'
  have t1 : ∀ u, T (T' u) = u := fun u => by rw [hT, hT']; dsimp only; rw [map_smul, smul_smul, mul_inv_cancel₀ hr, one_smul, ← rho_mul, mul_inv_cancel, rho_one]
  have t2 : ∀ u, T' (T u) = u := fun u => by rw [hT, hT']; dsimp only; rw [map_smul, smul_smul, inv_mul_cancel₀ hr, one_smul, ← rho_mul, inv_mul_cancel, rho_one]
  have itm : ∀ (n : ℕ) u, u ∈ Cd M → T^[n] u ∈ Cd M := by
    intro n; induction n with
    | zero => intro u hu; exact hu
    | succ n ih => intro u hu; rw [Function.iterate_succ_apply']; exact h1 _ (ih u hu)
  have h2 : ∀ u ∈ Cd M, T' u ∈ Cd M := fun u hu => by
    have e1 : T^[2 * n] (T' u) = r ^ (2 * n) • T' u := by rw [hit, mul_comm 2 n, pow_mul x, pow_orderOf_eq_one, one_pow, rho_one]
    have e2 : T^[2 * n] (T' u) = T^[2 * n - 1] u := by
      rw [show 2 * n = (2 * n - 1) + 1 by omega, Function.iterate_succ_apply, t1]; congr 1
    have h3 := itm (2 * n - 1) u hu
    rw [← e2, e1] at h3
    intro j
    have h4 := h3 j
    rw [map_smul, smul_eq_mul] at h4
    exact nonneg_of_mul_nonneg_right h4 (by rw [pow_mul]; positivity)
  have op : ∀ S S' : (B →₀ ℝ) → B →₀ ℝ, (∀ u v, S (u + v) = S u + S v) → (∀ (c : ℝ) u, S (c • u) = c • S u) → (∀ u, S (S' u) = u) → (∀ u ∈ Cd M, S u ∈ Cd M) → (∀ u ∈ Cd M, S' u ∈ Cd M) → ∀ u ∈ Cc M, S u ∈ Cc M := by
    intro S S' a1 a2 a3 a4 a5 u hu k
    have hω : ω k ∈ Cd M := fun j => by rw [gf_om (cs := cs)]; split_ifs <;> norm_num
    set w := S' (ω k) with hw
    have hw1 : w ∈ Cd M := a5 _ hω
    set ε : ℝ := 1 / (1 + ∑ j, φ (simpleRoot j) w / φ (simpleRoot j) u) with hε
    have hS : 0 ≤ ∑ j, φ (simpleRoot j) w / φ (simpleRoot j) u := Finset.sum_nonneg fun j _ => div_nonneg (hw1 j) (hu j).le
    have hε0 : 0 < ε := by positivity
    have h5 : u + (-ε) • w ∈ Cd M := fun j => by
      rw [map_add, map_smul, smul_eq_mul]
      have h6 : φ (simpleRoot j) w / φ (simpleRoot j) u ≤ ∑ j, φ (simpleRoot j) w / φ (simpleRoot j) u := Finset.single_le_sum (f := fun j => φ (simpleRoot j) w / φ (simpleRoot j) u) (fun j _ => div_nonneg (hw1 j) (hu j).le) (Finset.mem_univ j)
      have h7 : ε * φ (simpleRoot j) w ≤ φ (simpleRoot j) u := by
        rw [div_le_iff₀ (hu j)] at h6
        rw [hε, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        nlinarith [hu j]
      linarith
    have h8 := a4 _ h5 k
    rw [a1, a2, hw, a3, map_add, map_smul, gf_om (cs := cs), if_pos rfl, smul_eq_mul] at h8
    linarith
  ext u; constructor
  · rintro ⟨v, hv, rfl⟩; exact op T T' add sm t1 h1 h2 v hv
  · intro hu
    refine ⟨T' u, op T' T (fun u v => ?_) (fun c u => ?_) t2 h2 h1 u hu, t1 u⟩
    · rw [hT']; dsimp only; rw [map_add, smul_add]
    · rw [hT']; dsimp only; rw [map_smul, smul_comm]

include hM hm hst in
/-- the cone of the rays of a facet with the rays `c h ω_j` -/
theorem rc_ch (hA : A ∈ Fcs χ st m) {x0 : B → Vx B} (h0 : ∀ j, x0 j ∈ A) {c : ℂ} (hc : c ≠ 0) {h : W} (hr : ∀ j, r1 cs χ m (x0 j) = c • cv (ρ cs h (ω j))) :
    IsEn x0 A ∧ RC cs χ m A = (fun z => c • wC cs h z) '' Cham M := by
  have hinj : Function.Injective x0 := fun j k e => by
    have h1 : c • cv (ρ cs h (ω j)) = c • cv (ρ cs h (ω k)) := by rw [← hr, ← hr, e]
    have h2 := cv_inj (smul_right_injective _ hc h1)
    have h3 : ω j = ω k := by rw [← rho_inv (cs := cs) h (ω j), h2, rho_inv]
    have h4 := gf_om (cs := cs) j k
    rw [← h3, gf_om (cs := cs), if_pos rfl] at h4
    by_contra hne; rw [if_neg hne] at h4; norm_num at h4
  have hE : IsEn x0 A := by
    obtain ⟨x, hx⟩ := en_ex hM χ hm hst hA
    have h1 : ∀ j, ∃ k, x k = x0 j := fun j => by have : x0 j ∈ Set.range x := by rw [hx.2]; exact h0 j
                                                  exact this
    choose f hf using h1
    have hf' : Function.Injective f := fun j k e => hinj (by rw [← hf j, ← hf k, e])
    refine ⟨hinj, Set.Subset.antisymm (by rintro _ ⟨j, rfl⟩; exact h0 j) ?_⟩
    rw [← hx.2]; rintro _ ⟨k, rfl⟩
    obtain ⟨j, rfl⟩ := Finite.injective_iff_surjective.1 hf' k
    exact ⟨j, (hf j).symm⟩
  refine ⟨hE, ?_⟩
  have key : ∀ a : B → ℝ, ∑ i, ((a i : ℝ) : ℂ) • r1 cs χ m (x0 i) = c • wC cs h (cv (∑ i, a i • ω i)) := fun a => by
    rw [wC_cv, map_sum, show (∑ i, ρ cs h (a i • ω i)) = ∑ i, a i • ρ cs h (ω i) from Finset.sum_congr rfl fun i _ => map_smul _ _ _, cv_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hr, smul_comm]
  ext z
  rw [rc_en hE, cham_cc, Set.image_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, fun j => by rw [gf_sum (cs := cs)]; exact half_pos (ha j), (key a).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨fun j => 2 * φ (simpleRoot j) u, fun j => mul_pos two_pos (hu j), by rw [key, ← om_exp (cs := cs) u]⟩

/-- the phase of the time `t` -/
noncomputable def et (χ : Bicolouring cs) (m : ℕ) (t : ℤ) : ℂ := Complex.exp (((Real.pi * ((m : ℝ) * (t : ℝ)) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)

theorem et_ne (t : ℤ) : et χ m t ≠ 0 := Complex.exp_ne_zero _

theorem up_it (n : ℕ) (x : ℤ × B) : (up χ st)^[n] x = (x.1 + (n : ℤ) * χ.order, st^[n] x.2) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih]; unfold FUSSPL.up; dsimp only; rw [Function.iterate_succ_apply]; exact Prod.ext (by dsimp only; push_cast; ring) rfl

include hM hst in
theorem lv_upn (n : ℕ) (x : ℤ × B) : lv χ ((up χ st)^[n] x) = ((-1 : ℝ) ^ n) • lv χ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', lv_up hM χ hst, ih, pow_succ, mul_neg_one, neg_smul]

include hM hst in
theorem pl_upn (n : ℕ) {x : ℤ × B} (hx : IsPl χ x) : IsPl χ ((up χ st)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact up_pl' hM χ hst ih

/-- the phase after `p` rotations, `m = 2p` -/
theorem et_up {p : ℕ} (hp : m = 2 * p) (t : ℤ) : et χ m (t + 1 + (p : ℤ) * χ.order) = et χ m t * (-1) ^ p := by
  unfold et
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hdC : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
  subst hp
  push_cast
  rw [show (2 * (p : ℂ)) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]
  field_simp
  ring

include hM hm hst in
/-- **the cone of a facet with the vertices `[(t, j); h ω_j]`, `[(t + 1, j)[p]; (-1)^p h ω_j]`** -/
theorem rc_gen {p : ℕ} (hp : m = 2 * p) (hA : A ∈ Fcs χ st m) (t : ℤ) (h : W) (h1 : ∀ j, IsPl χ (t, j) → cl χ st m (t, j) (ρ cs h (ω j)) ∈ A)
    (h2 : ∀ j, IsPl χ (t + 1, j) → cl χ st m ((up χ st)^[p] (t + 1, j)) (((-1 : ℝ) ^ p) • ρ cs h (ω j)) ∈ A) :
    ∃ x0 : B → Vx B, IsEn x0 A ∧ (∀ j, r1 cs χ m (x0 j) = et χ m t • cv (ρ cs h (ω j))) ∧ RC cs χ m A = (fun z => et χ m t • wC cs h z) '' Cham M := by
  have hpl : ∀ j, ¬ IsPl χ (t, j) → IsPl χ (t + 1, j) := fun j hj => by
    unfold IsPl at hj ⊢; dsimp only at hj ⊢
    rcases Int.emod_two_eq_zero_or_one t with h' | h'
    · rw [h'] at hj; rw [show (t + 1) % 2 = 1 by omega]; cases h : χ.colour j <;> simp_all
    · rw [h'] at hj; rw [show (t + 1) % 2 = 0 by omega]; cases h : χ.colour j <;> simp_all
  have hr : ∀ j, r1 cs χ m (if IsPl χ (t, j) then cl χ st m (t, j) (ρ cs h (ω j)) else cl χ st m ((up χ st)^[p] (t + 1, j)) (((-1 : ℝ) ^ p) • ρ cs h (ω j))) = et χ m t • cv (ρ cs h (ω j)) := fun j => by
    split_ifs with hj
    · rw [r1_cl]; rfl
    · rw [r1_cl, up_it]
      change et χ m (t + 1 + (p : ℤ) * χ.order) • _ = _
      rw [et_up χ hp, cv_smul', smul_smul]
      push_cast
      rw [mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  have h3 := rc_ch hM χ hm hst hA (x0 := fun j => if IsPl χ (t, j) then cl χ st m (t, j) (ρ cs h (ω j)) else cl χ st m ((up χ st)^[p] (t + 1, j)) (((-1 : ℝ) ^ p) • ρ cs h (ω j)))
    (fun j => by split_ifs with hj; exacts [h1 j hj, h2 j (hpl j hj)]) (et_ne χ t) hr
  exact ⟨_, h3.1, hr, h3.2⟩

theorem prod_fix (b : Bool) {j : B} (hj : χ.colour j ≠ b) : ρ cs (χ.prod b) (ω j) = ω j := by
  unfold F16.Bicolouring.prod
  refine Finset.noncommProd_induction _ _ _ (fun w => ρ cs w (ω j) = ω j) (fun a b ha hb => by rw [rho_mul, hb, ha]) (rho_one (cs := cs) _) fun i hi => ?_
  have hij : i ≠ j := fun e => hj (by rw [← e]; simpa using hi)
  rw [F16.Glue.geometricRepresentation_simple_apply, gf_om (cs := cs), if_neg hij]; simp

/-- `F_(t+1) ω_j = F_t ω_j` for a place `(t + 1, j)` -/
theorem lv_next (t : ℤ) {j : B} (hj : IsPl χ (t + 1, j)) : lv χ (t + 1, j) = ρ cs (Fw χ t) (ω j) := by
  have e : Fw χ (t + 1) = Fw χ t * χ.prod (decide (t % 2 = 1)) := by
    unfold Fw
    rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
    · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, if_neg (by omega), if_pos (by omega), decide_eq_false (by omega), mul_one]
    · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega, if_pos (by omega), if_neg (by omega), decide_eq_true (by omega), mul_one, zpow_add_one, mul_assoc]
  unfold lv; dsimp only
  rw [e, rho_mul, prod_fix]
  unfold IsPl at hj; dsimp only at hj; rw [hj]
  intro h
  rcases Int.emod_two_eq_zero_or_one t with h' | h'
  · rw [h', show (t + 1) % 2 = 1 by omega] at h; simp at h
  · rw [h', show (t + 1) % 2 = 0 by omega] at h; simp at h

end Chm

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

section Chf

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ} {A : Set (Vx B)}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "ω" => TWM.fundW M

/-- the labels of the places at the times `a`, `b` -/
def TT (χ : Bicolouring cs) (st : B → B) (m : ℕ) (a b : ℤ) : Set (ℤ × B) := {x | ∃ y, IsPl χ y ∧ (y.1 = a ∨ y.1 = b) ∧ SL χ st m y x}

include hM hm hst in
theorem tt_sub {a b a' b' : ℤ} (k l : ℤ) (ha : a' = a + k * Lp χ m) (hb : b' = b + l * Lp χ m) : TT χ st m a b ⊆ TT χ st m a' b' := by
  have hs : ∀ k y x, SL χ st m y x → SL χ st m (shk χ st m k y) x := fun k y x h => SL_trans hM χ hst (SL_symm hM χ hst ⟨k, rfl⟩) h
  rintro x ⟨y, hy, h | h, hx⟩
  · exact ⟨shk χ st m k y, sh_pl' hM χ hst hy _, Or.inl (by rw [sh_fst', h, ha]), hs _ _ _ hx⟩
  · exact ⟨shk χ st m l y, sh_pl' hM χ hst hy _, Or.inr (by rw [sh_fst', h, hb]), hs _ _ _ hx⟩

include hM hm hst in
theorem tt_eq {a b a' b' : ℤ} (k l : ℤ) (ha : a' = a + k * Lp χ m) (hb : b' = b + l * Lp χ m) : TT χ st m a b = TT χ st m a' b' :=
  Set.Subset.antisymm (tt_sub hM χ hm hst k l ha hb) (tt_sub hM χ hm hst (-k) (-l) (by rw [ha]; ring) (by rw [hb]; ring))

theorem tt_comm (a b : ℤ) : TT χ st m a b = TT χ st m b a := by
  ext x; exact ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2.symm, h3⟩, fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2.symm, h3⟩⟩

theorem far_tt (s : ℤ) (p : ℕ) : Far χ st m s p = TT χ st m s (s - 1 - (p : ℤ) * χ.order) := rfl

theorem pg_tt (s : ℤ) (p : ℕ) : LINKM.Pg χ st m s p = TT χ st m s (s + 1 + (p : ℤ) * χ.order) := rfl

theorem lp_eq {p : ℕ} (hp : m = 2 * p) : Lp χ m = 2 * ((p : ℤ) * χ.order) + 2 := by unfold Lp; subst hp; push_cast; ring

include hM hm hst in
theorem far_pg {p : ℕ} (hp : m = 2 * p) (s : ℤ) : Far χ st m s p = LINKM.Pg χ st m s p := by
  rw [far_tt, pg_tt]; exact tt_eq hM χ hm hst 0 1 (by ring) (by rw [lp_eq χ hp]; ring)

include hM hm hst in
/-- the cluster `Far s p` with a place `(t, i)`: it is `Pg t p` -/
theorem far_at {p : ℕ} (hp : m = 2 * p) {s : ℤ} {x : ℤ × B} (hx : x ∈ Far χ st m s p) : Far χ st m s p = LINKM.Pg χ st m x.1 p := by
  obtain ⟨y, hy, h, k, rfl⟩ := hx
  rw [far_tt, pg_tt, sh_fst']
  rcases h with h | h
  · rw [h]; exact tt_eq hM χ hm hst k (k + 1) rfl (by rw [lp_eq χ hp]; ring)
  · rw [h, tt_comm]; exact tt_eq hM χ hm hst k k rfl (by ring)

theorem lvz (j : B) : lv χ (0, j) = ω j := by unfold lv Fw; simp

theorem lvo {j : B} (hj : IsPl χ (1, j)) : lv χ (1, j) = ω j := by
  have := lv_next χ 0 (j := j) (by simpa using hj)
  rw [show (0 : ℤ) + 1 = 1 by norm_num] at this
  rw [this]; unfold Fw; simp

theorem pg_a (t : ℤ) (p : ℕ) {j : B} (hj : IsPl χ (t, j)) : (t, j) ∈ LINKM.Pg χ st m t p := ⟨_, hj, Or.inl rfl, SL_refl χ _⟩

include hM hst in
theorem pg_b (t : ℤ) (p : ℕ) {j : B} (hj : IsPl χ (t + 1, j)) : (up χ st)^[p] (t + 1, j) ∈ LINKM.Pg χ st m t p :=
  ⟨_, pl_upn hM χ hst p hj, Or.inr (by rw [up_it]), SL_refl χ _⟩

include hM hm hst in
/-- **the chambers among the facets** -/
theorem chf_en {p : ℕ} (hp : m = 2 * p) {s : ℤ} (hA : Over χ st m A (Far χ st m s p)) :
    A ∈ Fcs χ st m ∧ ∃ (x0 : B → Vx B) (h : W), IsEn x0 A ∧ (∀ j, r1 cs χ m (x0 j) = et χ m s • cv (ρ cs h (ω j))) ∧ RC cs χ m A = (fun z => et χ m s • wC cs h z) '' Cham M := by
  have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
  refine ⟨hF, ?_⟩
  rw [far_pg hM χ hm hst hp] at hA
  obtain ⟨y, f, hf⟩ := (TUBE.over_iff hM χ hm hst).1 hA
  have hmem : ∀ a ∈ LINKM.Pg χ st m s p, s ≤ a.1 → a.1 ≤ s + Lp χ m - 1 → cl χ st m a (ρ cs (f s) (lv χ a)) ∈ A := fun a h1 h2 h3 =>
    (hf.vec _).2 ⟨a, h1, by rw [hf.el s a ((mem_Wn χ).2 ⟨h1, h2, h3⟩)]⟩
  have hL := lp_eq χ hp
  have h0 : 0 ≤ (p : ℤ) * χ.order := by positivity
  obtain ⟨x0, h1, h2, h3⟩ := rc_gen hM χ hm hst hp hF s (f s * Fw χ s) (fun j hj => by
    have := hmem _ (pg_a χ s p hj) le_rfl (by dsimp only; omega)
    unfold lv at this; dsimp only at this; rwa [← rho_mul] at this) (fun j hj => by
    have := hmem _ (pg_b hM χ hst s p hj) (by rw [up_it]; dsimp only; omega) (by rw [up_it]; dsimp only; omega)
    rwa [lv_upn hM χ hst, lv_next χ s hj, map_smul, ← rho_mul] at this)
  exact ⟨x0, _, h1, h2, h3⟩

include hM hm hst in
theorem chf (he : Even m) : CHF cs χ st m := by
  intro s A hA
  obtain ⟨-, x0, h, -, -, h3⟩ := chf_en hM χ hm hst (p := m / 2) (by obtain ⟨q, rfl⟩ := he; omega) hA
  exact ⟨h, et χ m s, et_ne χ s, h3⟩

/-- `z ↦ c g z` -/
noncomputable def CG (cs : CoxeterSystem M W) (c : ℂ) (hc : c ≠ 0) (g : W) : (B → ℂ) ≃L[ℂ] (B → ℂ) := (TW cs g).trans (LinearEquiv.smulOfNeZero ℂ (B → ℂ) c hc).toContinuousLinearEquiv

theorem CG_ap (c : ℂ) (hc : c ≠ 0) (g : W) (z : B → ℂ) : CG cs c hc g z = c • wC cs g z := rfl

include hM hm hst in
/-- **the cell of a chamber facet is the cone of its rays**: a set `c g C` with all rays of `A` in the closure is the cone of these rays -/
theorem cel_rc [Nonempty B] {p : ℕ} (hp : m = 2 * p) {s : ℤ} (hA : Over χ st m A (Far χ st m s p)) {Z : Set (B → ℂ)} {g : W} {c : ℂ} (hc : c ≠ 0) (hZ : Z = (fun z => c • wC cs g z) '' Cham M)
    (hcl : ∀ v ∈ A, r1 cs χ m v ∈ closure Z) : Z = RC cs χ m A := by
  obtain ⟨-, x0, h, h1, h2, h3⟩ := chf_en hM χ hm hst hp hA
  set e := et χ m s with he
  have hE : e ≠ 0 := et_ne χ s
  have key : ∀ j, ∃ u ∈ Cd M, (e / c) • cv (ρ cs (g⁻¹ * h) (ω j)) = cv u := fun j => by
    have h4 := hcl (x0 j) (by rw [← h1.2]; exact ⟨j, rfl⟩)
    rw [hZ, h2, show (fun z => c • wC cs g z) = CG cs c hc g from rfl, ← ContinuousLinearEquiv.apply_symm_apply (CG cs c hc g) (e • cv (ρ cs h (ω j))), clos_im] at h4
    obtain ⟨u, hu, h5⟩ := cham_clos h4
    refine ⟨u, hu, ?_⟩
    have h6 : CG cs c hc g (cv u) = e • cv (ρ cs h (ω j)) := by rw [h5, ContinuousLinearEquiv.apply_symm_apply]
    rw [CG_ap] at h6
    have h7 : wC cs g⁻¹ (c • wC cs g (cv u)) = wC cs g⁻¹ (e • cv (ρ cs h (ω j))) := by rw [h6]
    rw [wC_smul, wC_smul, ← wC_mul, inv_mul_cancel, wC_one, wC_cv, ← rho_mul] at h7
    rw [div_eq_inv_mul, mul_smul, ← h7, smul_smul, inv_mul_cancel₀ hc, one_smul]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, e / c = (r : ℂ) := by
    obtain ⟨j⟩ := ‹Nonempty B›
    obtain ⟨u, -, hu⟩ := key j
    have hne : ρ cs (g⁻¹ * h) (ω j) ≠ 0 := fun h0 => om_ne (cs := cs) j (by rw [← rho_inv (cs := cs) (g⁻¹ * h) (ω j), h0, map_zero])
    obtain ⟨k, hk⟩ : ∃ k, ρ cs (g⁻¹ * h) (ω j) k ≠ 0 := by
      by_contra h0; push_neg at h0; exact hne (Finsupp.ext h0)
    refine ⟨u k / ρ cs (g⁻¹ * h) (ω j) k, ?_⟩
    have := congrFun hu k
    simp only [Pi.smul_apply, smul_eq_mul, cv] at this
    rw [Complex.ofReal_div, eq_div_iff (by exact_mod_cast hk)]; exact this
  have hr0 : r ≠ 0 := fun h0 => div_ne_zero hE hc (by rw [hr, h0, Complex.ofReal_zero])
  have h4 : ∀ j, r • ρ cs (g⁻¹ * h) (ω j) ∈ Cd M := fun j => by
    obtain ⟨u, hu, h5⟩ := key j
    rw [hr, ← cv_smul'] at h5
    rw [cv_inj h5]; exact hu
  have h5 := cham_keep (cs := cs) hr0 (g⁻¹ * h) h4
  rw [h3, hZ, cham_cc]
  conv_lhs => rw [← h5]
  rw [Set.image_image, Set.image_image, Set.image_image]
  refine Set.image_congr fun u _ => ?_
  rw [cv_smul', wC_smul, wC_cv, ← rho_mul, mul_inv_cancel_left, smul_smul, ← hr, mul_div_cancel₀ _ hc, wC_cv]

theorem va_pl (i : B) : IsPl χ (LINKM.va χ i) := by unfold LINKM.va IsPl; cases h : χ.colour i <;> simp [h]

theorem va_2 (i : B) : (LINKM.va χ i).2 = i := by unfold LINKM.va; split_ifs <;> rfl

theorem va_1 (i : B) : (LINKM.va χ i).1 = 0 ∧ χ.colour i = false ∨ (LINKM.va χ i).1 = -1 ∧ χ.colour i = true := by
  unfold LINKM.va; cases h : χ.colour i <;> simp

include hM hm hst in
theorem lv_vb {p : ℕ} (hp : m = 2 * p) {j : B} (hj : IsPl χ (-1, j)) : shk χ st m 1 (-1, j) = (up χ st)^[m] (1, j) ∧ lv χ (shk χ st m 1 (-1, j)) = ω j := by
  have h1 : st^[m] j = j := by
    rw [hp, Function.iterate_mul]
    have : st^[2] = id := funext fun k => by simp [st_st hM χ hst]
    rw [this]; simp
  have h2 : shk χ st m 1 (-1, j) = (up χ st)^[m] (1, j) := by
    rw [up_it, h1]; unfold shk; refine Prod.ext (by dsimp only; ring) ?_
    dsimp only; rw [if_pos (by rw [hp]; push_cast; exact ⟨p, by ring⟩)]
  refine ⟨h2, ?_⟩
  rw [h2, lv_upn hM χ hst, lvo χ (by unfold IsPl at hj ⊢; dsimp only at hj ⊢; rw [hj]; norm_num), hp, pow_mul]; simp

include hM hm hst in
/-- the facet `fac (Pg t p) w 0`, `t = 0` or `t = -1`: the cone of its rays is `fz w C` -/
theorem rc_vi {p : ℕ} (hp : m = 2 * p) {t : ℤ} {e : Bool} (ht : t = 0 ∧ e = false ∨ t = -1 ∧ e = true) (w : W) (hC : IsCl χ st m (LINKM.Pg χ st m t p)) :
    RC cs χ m (fac χ st m (LINKM.Pg χ st m t p) w 0) = (fun z => fz χ m e • wC cs w z) '' Cham M := by
  have hF := fac_mem hM χ hm hst hC w 0
  have hL := lp_eq χ hp
  have h0 : 0 ≤ (p : ℤ) * χ.order := by positivity
  have hmem : ∀ a ∈ LINKM.Pg χ st m t p, 0 ≤ a.1 → a.1 ≤ 0 + Lp χ m - 1 → cl χ st m a (ρ cs w (lv χ a)) ∈ fac χ st m (LINKM.Pg χ st m t p) w 0 := fun a h1 h2 h3 => ⟨a, (mem_Wn χ).2 ⟨h1, h2, h3⟩, rfl⟩
  have h2 : ∀ j, IsPl χ (t + 1, j) → lv χ (t + 1, j) = ω j := fun j hj => by
    rcases ht with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at hj ⊢; exact lvo χ (by simpa using hj)
    · rw [h]; exact lvz χ j
  obtain ⟨-, -, -, h3⟩ := rc_gen hM χ hm hst hp hF t w (fun j hj => by
    rcases ht with ⟨h, -⟩ | ⟨h, -⟩
    · have := hmem _ (pg_a χ _ p hj) (by dsimp only; omega) (by dsimp only; omega)
      rw [h] at this ⊢; rwa [lvz] at this
    · have h5 : IsPl χ (-1, j) := by rwa [h] at hj
      have h4 : shk χ st m 1 (-1, j) ∈ LINKM.Pg χ st m t p := by rw [h]; exact ⟨(-1, j), h5, Or.inl rfl, 1, rfl⟩
      have := hmem _ h4 (by rw [sh_fst']; dsimp only; omega) (by rw [sh_fst']; dsimp only; omega)
      rw [(lv_vb hM χ hm hst hp h5).2] at this
      have h6 := cl_sh hM χ hst (m := m) 1 (-1, j) (ρ cs w (ω j))
      rw [sgv_even (by rw [hp]; push_cast; exact ⟨p, by ring⟩)] at h6
      rw [h6] at this; rw [h] at this ⊢; exact this) (fun j hj => by
    have := hmem _ (pg_b hM χ hst _ p hj) (by rw [up_it]; dsimp only; rcases ht with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega) (by rw [up_it]; dsimp only; rcases ht with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega)
    rwa [lv_upn hM χ hst, h2 j hj, map_smul] at this)
  rw [h3]
  have : et χ m t = fz χ m e := by
    unfold et fz
    rcases ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · simp
    · rw [if_pos rfl]; congr 3; push_cast; ring
  rw [this]

include hM hm hst in
/-- a chamber facet at `v_i` -/
theorem at_vi {p : ℕ} (hp : m = 2 * p) {i : B} {s : ℤ} (hA : Over χ st m A (Far χ st m s p)) (hv : LINKM.vt χ st m i 1 ∈ A) :
    Far χ st m s p = LINKM.Pg χ st m (LINKM.va χ i).1 p ∧ ∃ w : W, ρ cs w (ω i) = ω i ∧ A = fac χ st m (LINKM.Pg χ st m (LINKM.va χ i).1 p) w 0 := by
  obtain ⟨y, f, hf⟩ := (TUBE.over_iff hM χ hm hst).1 hA
  obtain ⟨a, ha, h1⟩ := (hf.vec _).1 hv
  have hev : ∀ k : ℤ, Even ((m : ℤ) * k) := fun k => by rw [hp]; push_cast; exact ⟨p * k, by ring⟩
  unfold LINKM.vt at h1
  rw [rho_one] at h1
  obtain ⟨k, h2, h3⟩ := (cl_iff hM χ hst).1 h1.symm
  rw [sgv_even (hev k)] at h3
  have hmem : LINKM.va χ i ∈ Far χ st m s p := by rw [h2]; exact hf.clu.1.sh a ha k
  have e := far_at hM χ hm hst hp hmem
  refine ⟨e, f 0, ?_, by rw [← e]; exact fct_fac hM χ hm hst hf 0⟩
  have hy : y (LINKM.va χ i) = ω i := by rw [h2, y_lab hM χ hst (by rw [hp]; exact ⟨p, by ring⟩) hf ha ⟨k, rfl⟩, h3]
  have hL := lp_eq χ hp
  have h0 : 0 ≤ (p : ℤ) * χ.order := by positivity
  have hpl := va_pl χ i
  rcases va_1 χ i with ⟨h, -⟩ | ⟨h, -⟩
  · have e1 : LINKM.va χ i = (0, i) := Prod.ext h (va_2 χ i)
    rw [e1] at hmem hy
    rw [hf.el 0 _ ((mem_Wn χ).2 ⟨hmem, le_rfl, by dsimp only; omega⟩), lvz] at hy; exact hy
  · have e1 : LINKM.va χ i = (-1, i) := Prod.ext h (va_2 χ i)
    rw [e1] at hmem hy hpl
    have h5 := hf.el 0 _ ((mem_Wn χ).2 ⟨hf.clu.1.sh _ hmem 1, by rw [sh_fst']; dsimp only; omega, by rw [sh_fst']; dsimp only; omega⟩)
    rw [y_lab hM χ hst (by rw [hp]; exact ⟨p, by ring⟩) hf hmem ⟨1, rfl⟩, hy, (lv_vb hM χ hm hst hp hpl).2] at h5
    exact h5.symm

end Chf

end EVEN

end

section

namespace EVENBOX

open Topology Filter Metric

section Cone

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- a cone meets each ball around `0` in a connected set -/
theorem cone_ball {D : Set V} (hc : ∀ t : ℝ, 0 < t → ∀ u ∈ D, (t : ℂ) • u ∈ D) (hD : IsPreconnected D) {ρ : ℝ} (hρ : 0 < ρ) : IsPreconnected (D ∩ ball 0 ρ) := by
  have h1 : ∀ u : V, 0 < 1 + ‖u‖ := fun u => by positivity
  have hcont : ContinuousOn (fun u : V => (((ρ / (1 + ‖u‖) : ℝ)) : ℂ) • u) D := by
    refine Continuous.continuousOn ?_
    refine Continuous.smul (Complex.continuous_ofReal.comp (Continuous.div continuous_const (by fun_prop) fun u => (h1 u).ne')) continuous_id
  have h2 := hD.image _ hcont
  convert h2 using 1
  ext w; constructor
  · rintro ⟨hw, hb⟩
    rw [mem_ball_zero_iff] at hb
    have h3 : 0 < ρ - ‖w‖ := by linarith
    refine ⟨(((1 / (ρ - ‖w‖) : ℝ)) : ℂ) • w, hc _ (by positivity) w hw, ?_⟩
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), smul_smul, ← Complex.ofReal_mul]
    have : ρ / (1 + 1 / (ρ - ‖w‖) * ‖w‖) * (1 / (ρ - ‖w‖)) = 1 := by
      have h4 : 1 + 1 / (ρ - ‖w‖) * ‖w‖ = ρ / (ρ - ‖w‖) := by field_simp; ring
      rw [h4]; field_simp
    rw [this, Complex.ofReal_one, one_smul]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨hc _ (div_pos hρ (h1 u)) u hu, ?_⟩
    rw [mem_ball_zero_iff]; dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_pos hρ (h1 u)).le, div_mul_eq_mul_div, div_lt_iff₀ (h1 u)]
    nlinarith [norm_nonneg u]

theorem cone_small {D : Set V} (hc : ∀ t : ℝ, 0 < t → ∀ u ∈ D, (t : ℂ) • u ∈ D) (hne : D.Nonempty) {ρ : ℝ} (hρ : 0 < ρ) : (D ∩ ball 0 ρ).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  have h1 : 0 < 1 + ‖u‖ := by positivity
  refine ⟨_, hc _ (div_pos hρ h1) u hu, ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_pos hρ h1).le, div_mul_eq_mul_div, div_lt_iff₀ h1]
  nlinarith [norm_nonneg u]

end Cone

section Box

variable {E : Type} [NormedAddCommGroup E] {ι : Type} [Fintype ι] {V : ι → Type} [∀ c, NormedAddCommGroup (V c)] [∀ c, NormedSpace ℂ (V c)]

variable (Θ : OpenPartialHomeomorph E (ℂ × ∀ c, V c)) {X : Set E} {X' : ∀ c, Set (V c)} {z1 : E}

/-- the part of the box where `λ` is real and `u_c` is in `D c` -/
def Nn (D : ∀ c, Set (V c)) (ρ : ℝ) : Set E := {z | z ∈ Θ.source ∧ Θ z ∈ ball (1, 0) ρ ∧ (Θ z).1.im = 0 ∧ ∀ c, (Θ z).2 c ∈ D c}

theorem ball_iff (p : ℂ × ∀ c, V c) {ρ : ℝ} (hρ : 0 < ρ) : p ∈ ball ((1 : ℂ), (0 : ∀ c, V c)) ρ ↔ ‖p.1 - 1‖ < ρ ∧ ∀ c, ‖p.2 c‖ < ρ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, sub_zero, pi_norm_lt_iff hρ]

variable {ρ : ℝ} (hρ : 0 < ρ) (hb : ball ((1 : ℂ), (0 : ∀ c, V c)) ρ ⊆ Θ.target)

include hρ hb

/-- the points of the box with given coordinates -/
theorem pt_mem {D : ∀ c, Set (V c)} {l : ℝ} {u : ∀ c, V c} (hl : |l - 1| < ρ) (hu : ∀ c, u c ∈ D c) (hu' : ∀ c, ‖u c‖ < ρ) :
    Θ.symm ((l : ℂ), u) ∈ Nn Θ D ρ ∧ Θ (Θ.symm ((l : ℂ), u)) = ((l : ℂ), u) := by
  have h1 : ((l : ℂ), u) ∈ ball ((1 : ℂ), (0 : ∀ c, V c)) ρ := (ball_iff _ hρ).2 ⟨by dsimp only; rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; exact hl, hu'⟩
  have h2 := Θ.right_inv (hb h1)
  exact ⟨⟨Θ.map_target (hb h1), by rw [h2]; exact h1, by rw [h2]; exact Complex.ofReal_im l, by rw [h2]; exact hu⟩, h2⟩

theorem nn_conn {D : ∀ c, Set (V c)} (hc : ∀ c, ∀ t : ℝ, 0 < t → ∀ u ∈ D c, (t : ℂ) • u ∈ D c) (hD : ∀ c, IsPreconnected (D c)) : IsPreconnected (Nn Θ D ρ) := by
  have h1 : IsPreconnected (((fun l : ℝ => (l : ℂ)) '' ball 1 ρ) ×ˢ Set.pi Set.univ fun c => D c ∩ ball 0 ρ) :=
    ((convex_ball (1 : ℝ) ρ).isPreconnected.image _ Complex.continuous_ofReal.continuousOn).prod (isPreconnected_univ_pi fun c => cone_ball (hc c) (hD c) hρ)
  have hsub : (((fun l : ℝ => (l : ℂ)) '' ball 1 ρ) ×ˢ Set.pi Set.univ fun c => D c ∩ ball 0 ρ) ⊆ ball ((1 : ℂ), (0 : ∀ c, V c)) ρ := by
    rintro ⟨a, u⟩ ⟨⟨l, hl, rfl⟩, hu⟩
    refine (ball_iff _ hρ).2 ⟨?_, fun c => ?_⟩
    · dsimp only; rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; exact hl
    · have := (hu c trivial).2; rwa [mem_ball_zero_iff] at this
  have h2 := h1.image Θ.symm (Θ.continuousOn_symm.mono (hsub.trans hb))
  convert h2 using 1
  ext z; constructor
  · rintro ⟨a1, a2, a3, a4⟩
    have a5 := (ball_iff _ hρ).1 a2
    have e : (((Θ z).1.re : ℝ) : ℂ) = (Θ z).1 := Complex.ext rfl (by rw [a3]; exact Complex.ofReal_im _)
    refine ⟨Θ z, ⟨⟨(Θ z).1.re, ?_, e⟩, fun c _ => ⟨a4 c, by rw [mem_ball_zero_iff]; exact a5.2 c⟩⟩, Θ.left_inv a1⟩
    have h6 := a5.1
    rw [← e, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real] at h6; exact h6
  · rintro ⟨p, hp, rfl⟩
    have h3 := Θ.right_inv (hb (hsub hp))
    refine ⟨Θ.map_target (hb (hsub hp)), by rw [h3]; exact hsub hp, ?_, ?_⟩
    · rw [h3]; obtain ⟨⟨l, _, e⟩, _⟩ := hp; rw [← e]; exact Complex.ofReal_im l
    · intro c; rw [h3]; exact (hp.2 c trivial).1

variable (hz1 : z1 ∈ Θ.source) (h1 : Θ z1 = (1, 0))

include hz1 h1

/-- `z_1` is in the closure of each such part -/
theorem nn_clos {D : ∀ c, Set (V c)} (hc : ∀ c, ∀ t : ℝ, 0 < t → ∀ u ∈ D c, (t : ℂ) • u ∈ D c) (hne : ∀ c, (D c).Nonempty) : z1 ∈ closure (Nn Θ D ρ) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  have e : Θ.symm (1, 0) = z1 := by rw [← h1]; exact Θ.left_inv hz1
  have h2 : Θ.symm ⁻¹' U ∈ 𝓝 ((1 : ℂ), (0 : ∀ c, V c)) := (Θ.continuousAt_symm (hb (mem_ball_self hρ))).preimage_mem_nhds (by rw [e]; exact hU)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.1 h2
  have hm : 0 < min δ ρ := lt_min hδ hρ
  choose u hu using fun c => cone_small (hc c) (hne c) hm
  have hu' : ∀ c, ‖u c‖ < min δ ρ := fun c => by have := (hu c).2; rwa [mem_ball_zero_iff] at this
  have h3 := (pt_mem Θ hρ hb (D := D) (l := 1) (u := u) (by simpa using hρ) (fun c => (hu c).1) fun c => (hu' c).trans_le (min_le_right _ _)).1
  refine ⟨_, hs ((ball_iff _ hδ).2 ⟨by simpa using hδ, fun c => (hu' c).trans_le (min_le_left _ _)⟩), h3⟩

variable (hX : ∀ z ∈ Θ.source, z ∈ X ↔ (Θ z).1.im = 0 ∧ ∀ c, (Θ z).2 c ∈ X' c)

include hX

omit hb hz1 h1 in
/-- a connected part of `X` in the box stays in one part -/
theorem nn_stay {S : Set E} (hS : IsPreconnected S) (hSX : S ⊆ X) (hSb : ∀ z ∈ S, z ∈ Θ.source ∧ Θ z ∈ ball (1, 0) ρ) {z0 : E} (h0 : z0 ∈ S) :
    S ⊆ Nn Θ (fun c => connectedComponentIn (X' c) ((Θ z0).2 c)) ρ := by
  intro z hz
  refine ⟨(hSb z hz).1, (hSb z hz).2, ((hX z (hSb z hz).1).1 (hSX hz)).1, fun c => ?_⟩
  have h2 : IsPreconnected ((fun z => (Θ z).2 c) '' S) := hS.image _ (((continuous_apply c).comp continuous_snd).comp_continuousOn (Θ.continuousOn.mono fun z hz => (hSb z hz).1))
  exact h2.subset_connectedComponentIn ⟨z0, h0, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact ((hX w (hSb w hw).1).1 (hSX hw)).2 c) ⟨z, hz, rfl⟩

omit hb hρ hz1 h1 in
theorem nn_sub {D : ∀ c, Set (V c)} (hD : ∀ c, D c ⊆ X' c) : Nn Θ D ρ ⊆ X := fun z hz => (hX z hz.1).2 ⟨hz.2.2.1, fun c => hD c (hz.2.2.2 c)⟩

/-- the family of cells `D` in the box gives one cell of `X` -/
theorem comp_ex {D : ∀ c, Set (V c)} (hc : ∀ c, ∀ t : ℝ, 0 < t → ∀ u ∈ D c, (t : ℂ) • u ∈ D c) (hD : ∀ c, ∃ u ∈ X' c, D c = connectedComponentIn (X' c) u) :
    ∃ Z, (∃ z ∈ X, Z = connectedComponentIn X z) ∧ Nn Θ D ρ ⊆ Z ∧ z1 ∈ closure Z := by
  have hD1 : ∀ c, IsPreconnected (D c) := fun c => by obtain ⟨u, _, e⟩ := hD c; rw [e]; exact isPreconnected_connectedComponentIn
  have hD2 : ∀ c, D c ⊆ X' c := fun c => by obtain ⟨u, _, e⟩ := hD c; rw [e]; exact connectedComponentIn_subset _ _
  have hD3 : ∀ c, (D c).Nonempty := fun c => by obtain ⟨u, hu, e⟩ := hD c; rw [e]; exact ⟨u, mem_connectedComponentIn hu⟩
  have h2 := nn_clos Θ hρ hb hz1 h1 hc hD3
  obtain ⟨z, hz⟩ : (Nn Θ D ρ).Nonempty := closure_nonempty_iff.1 ⟨_, h2⟩
  have h3 : Nn Θ D ρ ⊆ connectedComponentIn X z := (nn_conn Θ hρ hb hc hD1).subset_connectedComponentIn hz (nn_sub Θ hX hD2)
  exact ⟨_, ⟨z, nn_sub Θ hX hD2 hz, rfl⟩, h3, closure_mono h3 h2⟩

omit hb in
/-- **the germ of a cell at `z_1`** is in one part of the box, if the cell has a section `G` over a convex set `K` that is continuous at the value of `z_1` -/
theorem germ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Z : Set E} {Q : E → Y} {K : Set Y} {G : Y → E} (hZ : Z ⊆ X) (hK : Convex ℝ K) (hQ : ∀ z ∈ Z, Q z ∈ K) (hG : ∀ w ∈ K, G w ∈ Z) (hGQ : ∀ z ∈ Z, G (Q z) = z)
    (hGc : ContinuousOn G K) (hG1 : Tendsto G (𝓝[K] (Q z1)) (𝓝 z1)) (hQ1 : ContinuousAt Q z1) (hcl : z1 ∈ closure Z) :
    ∃ δ > 0, (∀ z ∈ Z, ‖Q z - Q z1‖ < δ → z ∈ Θ.source ∧ Θ z ∈ ball (1, 0) ρ) ∧
      ∀ z0 ∈ Z, ‖Q z0 - Q z1‖ < δ → ∀ z ∈ Z, ‖Q z - Q z1‖ < δ → z ∈ Nn Θ (fun c => connectedComponentIn (X' c) ((Θ z0).2 c)) ρ := by
  have hU : Θ.source ∩ Θ ⁻¹' ball (1, 0) ρ ∈ 𝓝 z1 := inter_mem (Θ.open_source.mem_nhds hz1) ((Θ.continuousAt hz1).preimage_mem_nhds (by rw [h1]; exact ball_mem_nhds _ hρ))
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1 (hG1 hU)
  have hs' : ∀ w ∈ K, ‖w - Q z1‖ < δ → G w ∈ Θ.source ∧ Θ (G w) ∈ ball (1, 0) ρ := fun w hw h => hs ⟨by rw [mem_ball, dist_eq_norm]; exact h, hw⟩
  refine ⟨δ, hδ, fun z hz h => by have := hs' _ (hQ z hz) h; rwa [hGQ z hz] at this, fun z0 h0 h0' z hz h => ?_⟩
  have hc : IsPreconnected (G '' (K ∩ ball (Q z1) δ)) := (hK.inter (convex_ball _ _)).isPreconnected.image _ (hGc.mono Set.inter_subset_left)
  refine nn_stay Θ hρ hX hc ?_ ?_ (z0 := z0) ⟨Q z0, ⟨hQ z0 h0, by rw [mem_ball, dist_eq_norm]; exact h0'⟩, hGQ z0 h0⟩ ⟨Q z, ⟨hQ z hz, by rw [mem_ball, dist_eq_norm]; exact h⟩, hGQ z hz⟩
  · rintro _ ⟨w, ⟨hw, _⟩, rfl⟩; exact hZ (hG w hw)
  · rintro _ ⟨w, ⟨hw, hw'⟩, rfl⟩; exact hs' w hw (by rwa [mem_ball, dist_eq_norm] at hw')

end Box

end EVENBOX

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Crd

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P)

local notation "ω" => TWM.fundW M

include cs in
theorem om_pos (i : B) : 0 < ω i i := by
  have := ip_pos cs (om_ne (cs := cs) i)
  rwa [ip_om (cs := cs)] at this

/-- the inclusion of the span of `K`, in coordinates -/
noncomputable def emR (K : Set B) (k : K → ℝ) : B → ℝ := fun j => if h : j ∈ K then k ⟨j, h⟩ else 0

theorem emC_ap (K : Set B) (z : K → ℂ) (j : B) : emC K z j = if h : j ∈ K then z ⟨j, h⟩ else 0 := by
  unfold emC
  rw [Finset.sum_apply]
  have h1 : ∀ k : K, (z k • cv (simpleRoot (k : B))) j = if (k : B) = j then z k else 0 := fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, cv, simpleRoot, Finsupp.single_apply]
    split_ifs <;> simp
  simp only [h1]
  split_ifs with h
  · rw [Fintype.sum_eq_single ⟨j, h⟩ fun k hk => if_neg fun e => hk (Subtype.ext e)]; simp
  · exact Finset.sum_eq_zero fun k _ => if_neg fun e => h (by rw [← e]; exact k.2)

theorem emC_rc (K : Set B) (k : K → ℝ) : emC K (rc k) = rc (emR K k) := by
  funext j; rw [emC_ap]; unfold rc emR; split_ifs <;> simp

theorem emR_em (K : Set B) (y : K →₀ ℝ) : (fun j => em K y j) = emR K fun k => y k := by
  funext j; unfold emR; split_ifs with h
  · exact FUSSLINK.em_at y ⟨j, h⟩
  · exact FUSSLINK.em_off y h

theorem emC_add (K : Set B) (z w : K → ℂ) : emC K (z + w) = emC K z + emC K w := by funext j; rw [Pi.add_apply, emC_ap, emC_ap, emC_ap]; split_ifs <;> simp

theorem emC_smul (K : Set B) (c : ℂ) (z : K → ℂ) : emC K (c • z) = c • emC K z := by funext j; rw [Pi.smul_apply, emC_ap, emC_ap]; split_ifs <;> simp

theorem emR_add (K : Set B) (z w : K → ℝ) : emR K (z + w) = emR K z + emR K w := by funext j; rw [Pi.add_apply]; unfold emR; split_ifs <;> simp

theorem emR_smul (K : Set B) (c : ℝ) (z : K → ℝ) : emR K (c • z) = c • emR K z := by funext j; rw [Pi.smul_apply]; unfold emR; split_ifs <;> simp

include hP in
theorem i_not (c : Fin r) : i ∉ P c := fun h => (hP.cover i).2 ⟨c, h⟩ (Finset.mem_singleton_self i)

include hP in
theorem sum_i (z : ∀ c, P c → ℂ) : (∑ c, emC (P c) (z c)) i = 0 := by
  rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun c _ => by rw [emC_ap, dif_neg (i_not hP c)]

include hP in
theorem sum_j (z : ∀ c, P c → ℂ) {c : Fin r} (j : P c) : (∑ c, emC (P c) (z c)) j = z c j := by
  rw [Finset.sum_apply, Finset.sum_eq_single c, emC_ap, dif_pos j.2]
  · intro d _ hd; rw [emC_ap, dif_neg fun h => Set.disjoint_left.1 (hP.disj d c hd) h j.2]
  · intro h; exact absurd (Finset.mem_univ c) h

/-- the vector with given coordinates, over `ℂ` -/
noncomputable def mk' (cs : CoxeterSystem M W) (i : B) {r : ℕ} (P : Fin r → Set B) (l : ℂ) (z : ∀ c, P c → ℂ) : B → ℂ := l • cv (ω i) + ∑ c, emC (P c) (z c)

include hP in
theorem mk_i (l : ℂ) (z : ∀ c, P c → ℂ) : mk' cs i P l z i = l * (ω i i : ℝ) := by
  unfold mk'; rw [Pi.add_apply, sum_i hP, add_zero]; rfl

include hP in
theorem mk_j (l : ℂ) (z : ∀ c, P c → ℂ) {c : Fin r} (j : P c) : mk' cs i P l z j = l * (ω i j : ℝ) + z c j := by
  unfold mk'; rw [Pi.add_apply, sum_j hP]; rfl

include hP in
theorem mk_inj {l l' : ℂ} {z z' : ∀ c, P c → ℂ} (h : mk' cs i P l z = mk' cs i P l' z') : l = l' ∧ z = z' := by
  have h0 : ((ω i i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (om_pos (cs := cs) i).ne'
  have h1 : l = l' := by
    have := congrFun h i
    rw [mk_i hP, mk_i hP] at this; exact mul_right_cancel₀ h0 this
  refine ⟨h1, ?_⟩
  funext c j
  have := congrFun h j
  rw [mk_j hP, mk_j hP, h1] at this; exact add_left_cancel this

/-- the coordinates of a real vector -/
noncomputable def lc (cs : CoxeterSystem M W) (i : B) (u : B → ℝ) : ℝ := u i / ω i i

noncomputable def kc (cs : CoxeterSystem M W) (i : B) {r : ℕ} (P : Fin r → Set B) (c : Fin r) (u : B → ℝ) : P c → ℝ := fun j => u j - lc cs i u * ω i j

theorem lc_cont : Continuous (lc cs i) := (continuous_apply i).div_const _

theorem kc_cont (c : Fin r) : Continuous (kc cs i P c) := continuous_pi fun j => (continuous_apply _).sub (lc_cont.mul continuous_const)

include hP in
theorem rc_split (u : B → ℝ) : rc u = mk' cs i P (lc cs i u) fun c => rc (kc cs i P c u) := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [mk_i hP]; unfold rc lc
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (om_pos (cs := cs) j).ne']
  · obtain ⟨c, hc⟩ := (hP.cover j).1 (by simpa using hj)
    have := mk_j (cs := cs) hP (lc cs i u) (fun c => rc (kc cs i P c u)) ⟨j, hc⟩
    dsimp only at this
    rw [this]; unfold rc kc; push_cast; ring

include hP in
theorem real_mk {l : ℂ} {z : ∀ c, P c → ℂ} : (∀ j, (mk' cs i P l z j).im = 0) ↔ l.im = 0 ∧ ∀ c j, (z c j).im = 0 := by
  have h0 := (om_pos (cs := cs) i).ne'
  constructor
  · intro h
    have h1 : l.im = 0 := by
      have := h i; rw [mk_i hP, Complex.im_mul_ofReal] at this
      exact (mul_eq_zero.1 this).resolve_right h0
    refine ⟨h1, fun c j => ?_⟩
    have := h j; rw [mk_j hP, Complex.add_im, Complex.im_mul_ofReal, h1, zero_mul, zero_add] at this; exact this
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j = i
    · subst hj; rw [mk_i hP, Complex.im_mul_ofReal, h1, zero_mul]
    · obtain ⟨c, hc⟩ := (hP.cover j).1 (by simpa using hj)
      have := mk_j (cs := cs) hP l z ⟨j, hc⟩
      dsimp only at this
      rw [this, Complex.add_im, Complex.im_mul_ofReal, h1, zero_mul, zero_add]; exact h2 c _

/-- the coordinates of a given real vector -/
theorem mk_real (l : ℝ) (k : ∀ c, P c → ℝ) : mk' cs i P l (fun c => rc (k c)) = rc (l • (fun j => ω i j) + ∑ c, emR (P c) (k c)) := by
  unfold mk'
  funext j
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rc, cv, emC_rc]
  push_cast; rfl

include hP in
theorem lk_mk (l : ℝ) (k : ∀ c, P c → ℝ) : lc cs i (l • (fun j => ω i j) + ∑ c, emR (P c) (k c)) = l ∧ ∀ c, kc cs i P c (l • (fun j => ω i j) + ∑ c, emR (P c) (k c)) = k c := by
  have h := mk_real (cs := cs) (i := i) l k
  rw [rc_split (cs := cs) hP] at h
  obtain ⟨h1, h2⟩ := mk_inj hP h
  exact ⟨(Complex.ofReal_injective h1).symm, fun c => (rc_inj (congrFun h2 c)).symm⟩

include hP in
theorem lk_ext {u v : B → ℝ} (h1 : lc cs i u = lc cs i v) (h2 : ∀ c, kc cs i P c u = kc cs i P c v) : u = v := by
  refine rc_inj ?_
  rw [rc_split (cs := cs) hP u, rc_split (cs := cs) hP v, h1]; simp only [h2]

include hP in
theorem u_split (u : B → ℝ) : u = lc cs i u • (fun j => ω i j) + ∑ c, emR (P c) (kc cs i P c u) :=
  lk_ext (cs := cs) hP (lk_mk (cs := cs) hP (lc cs i u) fun c => kc cs i P c u).1.symm fun c => ((lk_mk (cs := cs) hP (lc cs i u) fun c => kc cs i P c u).2 c).symm

theorem lk_om (hP : Comps M {i} P) : lc cs i (fun j => ω i j) = 1 ∧ ∀ c, kc cs i P c (fun j => ω i j) = 0 := by
  have h1 : lc cs i (fun j => ω i j) = 1 := div_self (om_pos (cs := cs) i).ne'
  exact ⟨h1, fun c => by unfold kc; rw [h1]; funext j; simp⟩

/-- the nodes: `i` and the nodes of the components -/
def oe (i : B) (P : Fin r → Set B) : Option (Σ c, P c) → B
  | none => i
  | some x => x.2

include hP in
theorem oe_bij : Function.Bijective (oe i P) := by
  constructor
  · rintro (_ | ⟨c, k⟩) (_ | ⟨d, l⟩) h
    · rfl
    · exact absurd (show i ∈ P d by rw [show i = (l : B) from h]; exact l.2) (i_not hP d)
    · exact absurd (show i ∈ P c by rw [show i = (k : B) from h.symm]; exact k.2) (i_not hP c)
    · have h' : (k : B) = l := h
      have hcd : c = d := by by_contra hne; exact Set.disjoint_left.1 (hP.disj c d hne) k.2 (by rw [h']; exact l.2)
      subst hcd; rw [Subtype.ext h']
  · intro j
    by_cases hj : j = i
    · exact ⟨none, hj.symm⟩
    · obtain ⟨c, hc⟩ := (hP.cover j).1 (by simpa using hj)
      exact ⟨some ⟨c, ⟨j, hc⟩⟩, rfl⟩

/-- the same, as an equivalence -/
noncomputable def oE (hP : Comps M {i} P) : Option (Σ c, P c) ≃ B := Equiv.ofBijective _ (oe_bij hP)

end Crd

section Fac

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {A : Set (Vx B)}

include hM hm hst in
/-- a list of the vertices of a facet, of the right length, has no repetition -/
theorem en_of_range (hA : A ∈ Fcs χ st m) {x : B → Vx B} (hx : Set.range x = A) : IsEn x A := by
  obtain ⟨x', hx'⟩ := en_ex hM χ hm hst hA
  have h1 : ∀ j, ∃ k, x' k = x j := fun j => by have : x j ∈ Set.range x' := by rw [hx'.2, ← hx]; exact ⟨j, rfl⟩
                                                exact this
  choose f hf using h1
  have hs : Function.Surjective f := fun k => by
    have : x' k ∈ Set.range x := by rw [hx, ← hx'.2]; exact ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hx'.1 (by rw [hf, hj])⟩
  have hi := Finite.injective_iff_surjective.2 hs
  exact ⟨fun j k e => hi (hx'.1 (by rw [hf, hf, e])), hx⟩

include hM hm hst in
/-- the vectors of a facet are a basis -/
theorem en_bas (he : Even m) (hA : A ∈ Fcs χ st m) {x : B → Vx B} (hx : IsEn x A) : ∃ b : Module.Basis B ℝ (B → ℝ), ∀ j, b j = yv (x j) := by
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
  obtain ⟨z, hz⟩ := enu_ex hM χ hm hst h.clu
  obtain ⟨b, hb⟩ := bas_ex' hM χ hm hst he h hz
  obtain ⟨σ, hσ⟩ := reenum hx (en_of hM χ hst h hz)
  exact ⟨b.reindex σ.symm, fun j => by rw [Module.Basis.reindex_apply, Equiv.symm_symm, hb, hσ, yv_cl χ he]⟩

end Fac

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Str

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {i : B} {r : ℕ} {P : Fin r → Set B} (hP : Comps M {i} P) {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

local notation "ω" => TWM.fundW M

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem emR_sum {ι : Type} [Fintype ι] (K : Set B) (a : ι → ℝ) (y : ι → K → ℝ) : emR K (∑ k, a k • y k) = ∑ k, a k • emR K (y k) := by
  let L : (K → ℝ) →ₗ[ℝ] (B → ℝ) := { toFun := emR K, map_add' := emR_add K, map_smul' := emR_smul K }
  have := map_sum L (fun k => a k • y k) Finset.univ
  simp only [map_smul] at this; exact this

/-- the vector of a vertex of the star -/
theorem yv_ph (he : Even m) (c : Fin r) {v : Vx (P c)} (hv : v ∈ Vtx (pchi χ (P c)) (s' c) m) : ∃ T : ℝ, yv (LINKM.ph cs i κ τ 1 c v) = emR (P c) (yv v) + T • fun j => ω i j := by
  obtain ⟨x, g, px, rfl⟩ := hv
  have hn : (LINKM.ph cs i κ τ 1 c (cl (pchi χ (P c)) (s' c) m x (ρ (pcs cs (P c)) g (lv (pchi χ (P c)) x)))).Nonempty := ⟨_, _, cl_self _ _ _, rfl⟩
  rw [yv_cl _ he]
  unfold yv; rw [dif_pos hn]
  obtain ⟨q, ⟨k, rfl⟩, h⟩ := hn.some_mem
  rw [← h]
  unfold LINKM.pm; dsimp only
  rw [sgv_even ((by exact_mod_cast he : Even (m : ℤ)).mul_right k), rho_one]
  refine ⟨τ c (shk (pchi χ (P c)) (s' c) m k x), ?_⟩
  rw [← emR_em]; funext j; simp

/-- the list of the vertices of the star -/
noncomputable def xo (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (κ : ∀ c, ℤ × P c → ℤ × B) (τ : ∀ c, ℤ × P c → ℝ) (xc : ∀ c, P c → Vx (P c)) : Option (Σ c, P c) → Vx B
  | none => LINKM.vt χ st m i 1
  | some x => LINKM.ph cs i κ τ 1 x.1 (xc x.1 x.2)

variable {F : ∀ c, Set (Vx (P c))} (hF : ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) (hS : LINKM.Star χ st m i κ τ 1 F ∈ Fcs χ st m) {xc : ∀ c, P c → Vx (P c)} (hx : ∀ c, IsEn (xc c) (F c))

include hM hm hst hP hS hx in
theorem star_en : IsEn (fun j => xo cs χ st m i κ τ xc ((oE hP).symm j)) (LINKM.Star χ st m i κ τ 1 F) := by
  refine en_of_range hM χ hm hst hS ?_
  rw [show (fun j => xo cs χ st m i κ τ xc ((oE hP).symm j)) = xo cs χ st m i κ τ xc ∘ (oE hP).symm from rfl, (oE hP).symm.surjective.range_comp]
  ext v; constructor
  · rintro ⟨_ | ⟨c, k⟩, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨c, xc c k, by rw [← (hx c).2]; exact ⟨k, rfl⟩, rfl⟩
  · rintro (rfl | ⟨c, e, he, rfl⟩)
    · exact ⟨none, rfl⟩
    · rw [← (hx c).2] at he; obtain ⟨k, rfl⟩ := he; exact ⟨some ⟨c, k⟩, rfl⟩

theorem yv_vt (he : Even m) : yv (LINKM.vt χ st m i 1) = fun j => ω i j := by
  unfold LINKM.vt; rw [yv_cl χ he, rho_one]

include hP in
theorem sum_oE (f : B → B → ℝ) : ∑ j, f j = f i + ∑ c, ∑ k : P c, f k := by
  rw [← Equiv.sum_comp (oE hP), Fintype.sum_option, Fintype.sum_sigma]; rfl

include hM hm hst hP hS hx in
theorem star_cone_iff (he : Even m) (u : B → ℝ) : u ∈ Cone (LINKM.Star χ st m i κ τ 1 F) ↔ ∃ (a0 : ℝ) (a : ∀ c, P c → ℝ), 0 < a0 ∧ (∀ c k, 0 < a c k) ∧ u = a0 • (fun j => ω i j) + ∑ c, ∑ k, a c k • yv (LINKM.ph cs i κ τ 1 c (xc c k)) := by
  rw [cone_en (star_en hM χ hm hst hP hS hx)]
  have key : ∀ a : B → ℝ, ∑ j, a j • yv (xo cs χ st m i κ τ xc ((oE hP).symm j)) = a i • (fun j => ω i j) + ∑ c, ∑ k : P c, a k • yv (LINKM.ph cs i κ τ 1 c (xc c k)) := fun a => by
    rw [sum_oE hP]
    congr 1
    · rw [show (oE hP).symm i = none from (Equiv.symm_apply_eq _).2 rfl]; unfold xo; rw [yv_vt χ he]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show (oE hP).symm (k : B) = some ⟨c, k⟩ from (Equiv.symm_apply_eq _).2 rfl]; rfl
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a i, fun c k => a k, ha i, fun c k => ha k, key a⟩
  · rintro ⟨a0, a, h0, ha, rfl⟩
    refine ⟨fun j => match (oE hP).symm j with | none => a0 | some x => a x.1 x.2, fun j => ?_, ?_⟩
    · dsimp only; cases (oE hP).symm j with
      | none => exact h0
      | some x => exact ha x.1 x.2
    · rw [key]
      congr 1
      · rw [show (oE hP).symm i = none from (Equiv.symm_apply_eq _).2 rfl]
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
        rw [show (oE hP).symm (k : B) = some ⟨c, k⟩ from (Equiv.symm_apply_eq _).2 rfl]

include hM hm hst hP hS hx in
theorem star_face_mem (he : Even m) {a0 : ℝ} {a : ∀ c, P c → ℝ} {c0 : Fin r} {k0 : P c0} (h0 : 0 < a0) (ha : ∀ c k, (⟨c, k⟩ : Σ c, P c) ≠ ⟨c0, k0⟩ → 0 < a c k) (hk : a c0 k0 = 0) :
    a0 • (fun j => ω i j) + ∑ c, ∑ k, a c k • yv (LINKM.ph cs i κ τ 1 c (xc c k)) ∈ Face (LINKM.Star χ st m i κ τ 1 F) (LINKM.ph cs i κ τ 1 c0 (xc c0 k0)) := by
  have e0 : LINKM.ph cs i κ τ 1 c0 (xc c0 k0) = xo cs χ st m i κ τ xc ((oE hP).symm (k0 : B)) := by
    rw [show (oE hP).symm (k0 : B) = some ⟨c0, k0⟩ from (Equiv.symm_apply_eq _).2 rfl]; rfl
  rw [e0, face_en (x0 := fun j => xo cs χ st m i κ τ xc ((oE hP).symm j)) (star_en hM χ hm hst hP hS hx)]
  refine ⟨fun j => match (oE hP).symm j with | none => a0 | some x => a x.1 x.2, fun j hj => ?_, ?_, ?_⟩
  · dsimp only
    rcases h : (oE hP).symm j with _ | ⟨c, k⟩
    · exact h0
    · refine ha c k fun e => hj ?_
      rw [e] at h; exact ((Equiv.symm_apply_eq _).1 h)
  · dsimp only
    rw [show (oE hP).symm (k0 : B) = some ⟨c0, k0⟩ from (Equiv.symm_apply_eq _).2 rfl]; exact hk
  · rw [sum_oE hP]
    congr 1
    · dsimp only; rw [show (oE hP).symm i = none from (Equiv.symm_apply_eq _).2 rfl]; unfold xo; rw [yv_vt χ he]
    · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      rw [show (oE hP).symm (k : B) = some ⟨c, k⟩ from (Equiv.symm_apply_eq _).2 rfl]; rfl

include hP in
/-- the coordinates of a sum over the star -/
theorem star_coord {T : ∀ c, P c → ℝ} (hT : ∀ c k, yv (LINKM.ph cs i κ τ 1 c (xc c k)) = emR (P c) (yv (xc c k)) + T c k • fun j => ω i j) (a0 : ℝ) (a : ∀ c, P c → ℝ) :
    a0 • (fun j => ω i j) + ∑ c, ∑ k, a c k • yv (LINKM.ph cs i κ τ 1 c (xc c k)) = (a0 + ∑ c, ∑ k, a c k * T c k) • (fun j => ω i j) + ∑ c, emR (P c) (∑ k, a c k • yv (xc c k)) := by
  simp only [hT, emR_sum, smul_add, Finset.sum_add_distrib, add_smul, Finset.sum_smul, smul_smul]
  abel

include hM hm hst hP hF hS hx in
/-- **the cone of the star near `ω_i`** is the product of the cones of the components -/
theorem star_cone (he : Even m) (hMc : ∀ c, F16.IsIrreducible (F13.restrictMatrix M (P c)))
    (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) :
    ∃ ε > 0, ∀ u : B → ℝ, ‖u - fun j => ω i j‖ < ε → (u ∈ Cone (LINKM.Star χ st m i κ τ 1 F) ↔ ∀ c, kc cs i P c u ∈ Cone (F c)) := by
  have hv : ∀ c k, xc c k ∈ Vtx (pchi χ (P c)) (s' c) m := fun c k => fcs_vtx (hMc c) (pchi χ (P c)) hm (hs c) (hF c) (by rw [← (hx c).2]; exact ⟨k, rfl⟩)
  choose T hT using fun c k => yv_ph (κ := κ) (τ := τ) χ he c (hv c k)
  choose b hb using fun c => en_bas (hMc c) (pchi χ (P c)) hm (hs c) he (hF c) (hx c)
  let G : (B → ℝ) → ℝ := fun u => lc cs i u - ∑ c, ∑ k, (b c).coord k (kc cs i P c u) * T c k
  have hG : Continuous G := by
    have h1 : ∀ c k, Continuous fun u => (b c).coord k (kc cs i P c u) := fun c k => (coord_cont (b := b c) k).comp (kc_cont c)
    have h2 : Continuous (lc cs i) := lc_cont
    simp only [G]
    fun_prop
  have h1 : 0 < G fun j => ω i j := by
    simp only [G]; rw [(lk_om (cs := cs) hP).1]; simp only [(lk_om (cs := cs) hP).2, map_zero, zero_mul, Finset.sum_const_zero]; norm_num
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.1 (hG.continuousAt.eventually (Ioi_mem_nhds h1))
  refine ⟨ε, hε, fun u hu => ?_⟩
  have hu' : 0 < G u := hh (by rw [dist_eq_norm]; exact hu)
  rw [star_cone_iff hM χ hm hst hP hS hx he]
  constructor
  · rintro ⟨a0, a, h0, ha, rfl⟩ c
    rw [star_coord hP hT, (lk_mk hP _ _).2 c, cone_en (hx c)]
    exact ⟨a c, ha c, rfl⟩
  · intro h
    choose a ha h2 using fun c => (cone_en (hx c) _).1 (h c)
    have h3 : ∀ c k, (b c).coord k (kc cs i P c u) = a c k := fun c k => by
      rw [h2 c, map_sum, Finset.sum_eq_single k]
      · rw [map_smul, ← hb, coord_self, if_pos rfl, smul_eq_mul, mul_one]
      · intro l _ hl; rw [map_smul, ← hb, coord_self, if_neg hl, smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    refine ⟨G u, a, hu', ha, ?_⟩
    rw [star_coord hP hT]
    conv_lhs => rw [u_split (cs := cs) hP u]
    simp only [G, h3, sub_add_cancel, ← h2]

include hM hm hst hP hF hS hx in
/-- **points of an open face of the star near `ω_i`** -/
theorem star_face (he : Even m) (hMc : ∀ c, F16.IsIrreducible (F13.restrictMatrix M (P c)))
    (hs : ∀ c j, ρ (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)) (c0 : Fin r) (k0 : P c0) {U : Set (B → ℝ)} (hU : U ∈ 𝓝 fun j => ω i j) :
    ∃ η ∈ U, η ∈ Face (LINKM.Star χ st m i κ τ 1 F) (LINKM.ph cs i κ τ 1 c0 (xc c0 k0)) ∧ (∀ c, c ≠ c0 → kc cs i P c η ∈ Cone (F c)) ∧ kc cs i P c0 η ∈ Face (F c0) (xc c0 k0) := by
  have hv : ∀ c k, xc c k ∈ Vtx (pchi χ (P c)) (s' c) m := fun c k => fcs_vtx (hMc c) (pchi χ (P c)) hm (hs c) (hF c) (by rw [← (hx c).2]; exact ⟨k, rfl⟩)
  choose T hT using fun c k => yv_ph (κ := κ) (τ := τ) χ he c (hv c k)
  let a : ℝ → ∀ c, P c → ℝ := fun t c k => if (⟨c, k⟩ : Σ c, P c) = ⟨c0, k0⟩ then 0 else t
  let H : ℝ → B → ℝ := fun t => (1 : ℝ) • (fun j => ω i j) + ∑ c, ∑ k, a t c k • yv (LINKM.ph cs i κ τ 1 c (xc c k))
  have hH : Continuous H := by
    have h1 : ∀ c k, Continuous fun t => a t c k := fun c k => by simp only [a]; split_ifs; exacts [continuous_const, continuous_id]
    simp only [H]
    fun_prop
  have h0 : H 0 = fun j => ω i j := by simp [H, a]
  have h1 : H ⁻¹' U ∈ 𝓝 (0 : ℝ) := hH.continuousAt.preimage_mem_nhds (by rw [h0]; exact hU)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith
  have h4 : 0 < δ / 2 := by linarith
  refine ⟨H (δ / 2), h2 h3, star_face_mem hM χ hm hst hP hS hx he one_pos (fun c k h => by simp only [a]; rw [if_neg h]; exact h4) (by simp [a]), fun c hc => ?_, ?_⟩
  · simp only [H]
    rw [star_coord hP hT, (lk_mk hP _ _).2 c, cone_en (hx c)]
    exact ⟨a (δ / 2) c, fun k => by simp only [a]; rw [if_neg fun e => hc (congrArg Sigma.fst e)]; exact h4, rfl⟩
  · simp only [H]
    rw [star_coord hP hT, (lk_mk hP _ _).2 c0, face_en (hx c0)]
    refine ⟨a (δ / 2) c0, fun k hk => by simp only [a]; rw [if_neg fun e => hk (by simpa using e)]; exact h4, by simp [a], rfl⟩

end Str

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

attribute [local instance] FUSSLINK.setFin

section Tls

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {Q : (B → ℂ) → B → ℂ}

local notation "ω" => TWM.fundW M

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

theorem cell_eq {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {z : B → ℂ} (hz : z ∈ Z) : Z = connectedComponentIn (Xr cs Q) z := by
  obtain ⟨z0, h0, rfl⟩ := hZ; exact connectedComponentIn_eq hz

/-- two cells with a common point are equal -/
theorem cell_uni {Z Z' : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hZ' : IsCell cs Q Z') {z : B → ℂ} (h : z ∈ Z) (h' : z ∈ Z') : Z = Z' := by rw [cell_eq hZ h, cell_eq hZ' h']

theorem cell_ne' {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : Z.Nonempty := by obtain ⟨z, hz, rfl⟩ := hZ; exact ⟨z, mem_connectedComponentIn hz⟩

/-- **points of the closure of a cell with near values are near** -/
theorem near_clos (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) {p : B → ℂ} (hp : p ∈ closure Z) {U : Set (B → ℂ)} (hU : U ∈ 𝓝 p) :
    ∃ δ > 0, ∀ q ∈ closure Z, ‖Q q - Q p‖ < δ → q ∈ U := by
  obtain ⟨-, -, -, -, -, G, g1, -, g3, -⟩ := hC Z hZ
  have hmap : Set.MapsTo Q Z (TK (Kc Q Z)) := fun z hz => re_mem hZ hz
  have hmc := hmap.closure (q_cont hQ)
  have h1 : ContinuousOn (fun p => G (Q p)) (closure Z) := g1.comp (q_cont hQ).continuousOn hmc
  have key : Set.EqOn (fun p => G (Q p)) id (closure Z) := Set.EqOn.of_subset_closure (fun z hz => g3 z hz) h1 continuousOn_id subset_closure le_rfl
  have h2 : G ⁻¹' U ∈ 𝓝[closure (TK (Kc Q Z))] (Q p) := (g1 (Q p) (hmc hp)).preimage_mem_nhdsWithin (by rw [show G (Q p) = p from key hp]; exact hU)
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine ⟨δ, hδ, fun q hq h => ?_⟩
  have := hs ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact h, hmc hq⟩
  rwa [Set.mem_preimage, show G (Q q) = q from key hq] at this

theorem small (hQ : IsQ cs χ m Q) {r : ℝ} (hr : 0 < r) : ∃ δ > 0, ∀ w, ‖Q w‖ < δ → ‖w‖ < r := by
  obtain ⟨c, hc, h⟩ := hQ.grow
  refine ⟨c * r ^ deg χ m, by positivity, fun w hw => ?_⟩
  by_contra h1; push Not at h1
  have h2 := pow_le_pow_left₀ hr.le h1 (deg χ m)
  have h3 := h w
  nlinarith

/-- a linear homeomorphism that keeps `Xr` carries cells to cells -/
theorem cell_im (T : (B → ℂ) ≃L[ℂ] (B → ℂ)) (h : ∀ z, T z ∈ Xr cs Q ↔ z ∈ Xr cs Q) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) : IsCell cs Q (T '' Z) := by
  have hi : T '' Xr cs Q = Xr cs Q := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact (h w).2 hw
    · intro hz; exact ⟨T.symm z, (h _).1 (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz), T.apply_symm_apply z⟩
  obtain ⟨z, hz, rfl⟩ := hZ
  refine ⟨T z, (h z).2 hz, ?_⟩
  have h1 := T.toHomeomorph.image_connectedComponentIn (s := Xr cs Q) (x := z) hz
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, hi] at h1; exact h1

theorem cg_xr (hQ : IsQ cs χ m Q) {c : ℂ} (hc : c ≠ 0) {r : ℝ} (hr : r ≠ 0) (hcr : c ^ deg χ m = (r : ℂ)) (g : W) (z : B → ℂ) : CG cs c hc g z ∈ Xr cs Q ↔ z ∈ Xr cs Q := by
  rw [CG_ap]
  change (c • wC cs g z ∈ Rg cs ∧ ∀ i, (Q (c • wC cs g z) i).im = 0) ↔ (z ∈ Rg cs ∧ ∀ i, (Q z i).im = 0)
  have h1 : c • wC cs g z ∈ Rg cs ↔ z ∈ Rg cs := by
    rw [← rg_wC χ hQ g z]
    unfold Rg; simp only [Set.mem_setOf_eq, map_smul, smul_eq_mul]
    refine forall_congr' fun u => imp_congr_right fun _ => ?_
    rw [ne_eq, mul_eq_zero, not_or]; exact and_iff_right hc
  rw [h1, hQ.hom, hQ.equi, hcr, real_iff, real_iff]
  refine and_congr_right fun _ => ⟨fun ⟨v, hv⟩ => ⟨SWf cs g⁻¹ (r⁻¹ • v), ?_⟩, fun ⟨v, hv⟩ => ⟨r • SWf cs g v, ?_⟩⟩
  · have h2 : wC cs g (Q z) = rc (r⁻¹ • v) := by
      have h3 : rc (r⁻¹ • v) = ((r⁻¹ : ℝ) : ℂ) • rc v := by funext j; simp [rc]
      rw [h3, ← hv, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one, one_smul]
    rw [← wC_rc, ← h2, ← wC_mul, inv_mul_cancel, wC_one]
  · rw [hv, wC_rc]; funext j; simp [rc]

/-- the phase `fz` to the power `d` is `±1` -/
theorem fz_pow (he : Even m) (e : Bool) : ∃ r : ℝ, r ≠ 0 ∧ fz χ m e ^ deg χ m = (r : ℂ) := by
  cases e
  · exact ⟨1, one_ne_zero, by unfold fz; simp⟩
  · refine ⟨(-1) ^ (m / 2), by positivity, ?_⟩
    obtain ⟨p, hp⟩ := he
    have h1 : m / 2 = p := by omega
    have h2 : deg χ m = p * χ.order + 1 := by unfold deg; rw [h1]
    have h3 : ((p : ℂ) * χ.order + 1) ≠ 0 := by exact_mod_cast (by positivity : p * χ.order + 1 ≠ 0)
    unfold fz; rw [if_pos rfl, ← Complex.exp_nat_mul, h1, h2, hp]
    push_cast
    rw [show ((p : ℂ) * χ.order + 1) * (-(Real.pi * (p + p) / ((p + p) * χ.order + 2)) * Complex.I) = (p : ℂ) * (-(Real.pi * Complex.I)) by
      rw [show ((p : ℂ) + p) * χ.order + 2 = 2 * (p * χ.order + 1) by ring]; field_simp; ring, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

theorem fz_ne (e : Bool) : fz χ m e ≠ 0 := by unfold fz; split_ifs; exacts [Complex.exp_ne_zero _, one_ne_zero]

/-- the stabiliser of `ω_i` -/
theorem fix_par (i : B) (w : W) (h : ρ cs w (ω i) = ω i) : w ∈ F16.parabolic cs {j | j ≠ i} := by
  rw [← F49.StabApi.stab_perp cs {j | j ≠ i} w]
  intro x hx
  have e : x = (2 * F16.CoxeterMatrix.geometricForm M (simpleRoot i) x) • ω i := by
    conv_lhs => rw [om_exp (cs := cs) x]
    refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
    rw [hx j hj, mul_zero, zero_smul]
  rw [e, map_smul, h]

include hM hm hst in
/-- FACECELL without lists; the cell of a chamber facet is the cone of its rays -/
theorem fci [Nonempty B] (he : Even m) (hQ : IsQ cs χ m Q) (hC : CELLS cs Q) (h : FACECELL cs χ st m Q) : ∃ cel : Set (Vx B) → Set (B → ℂ), Set.BijOn cel (Fcs χ st m) {Z | IsCell cs Q Z} ∧
    (∀ A ∈ Fcs χ st m, Kc Q (cel A) = Cone A) ∧ (∀ A ∈ Fcs χ st m, ∀ v ∈ A, r1 cs χ m v ∈ closure (cel A)) ∧ (∀ A ∈ Fcs χ st m, ∀ v ∈ Vtx χ st m, r1 cs χ m v ∈ closure (cel A) → v ∈ A) ∧
    (∀ s A, Over χ st m A (Far χ st m s (m / 2)) → cel A = RC cs χ m A) ∧
    ∀ A A' b b' q, WallF χ st m A A' b b' q → ∀ η ∈ Face A b, Half cs Q (cel A) (cel A') η (yv b) := by
  obtain ⟨cel, c1, c2, c3, c4, c5⟩ := h
  refine ⟨cel, c1, fun A hA => ?_, fun A hA v hv => (c3 A hA v (fcs_vtx hM χ hm hst hA hv)).2 hv, fun A hA v hv => (c3 A hA v hv).1, fun s A hA => ?_, fun A A' b b' q hw η hη => ?_⟩
  · obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst h.clu
    rw [c2 C y f A x h hx, cone_cn hM χ hst he h hx]
  · obtain ⟨g, c, hc, h1⟩ := c4 s A hA
    have hF : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
    exact cel_rc hM χ hm hst (p := m / 2) (by obtain ⟨q, rfl⟩ := he; omega) hA hc h1 fun v hv => (c3 A hF v (fcs_vtx hM χ hm hst hF hv)).2 hv
  · obtain ⟨C, C', b₁, b₁', c₀, y, y', f, f', hW⟩ := TUBE.wd_of hM χ hm hst hw
    obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hW.fa.clu
    have hb : b ∈ A := (TUBE.wall1 hM χ hm hst hw).1
    rw [vert_rng hM χ hst hW.fa hx] at hb
    obtain ⟨k, rfl⟩ := hb
    dsimp only at hη hw ⊢
    rw [face_fc hM χ hst he hW.fa hx] at hη
    rw [yv_cl χ he]
    exact c5 C y f A x hW.fa hx k A' b' q hw η hη

end Tls

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

open EVENBOX (Nn)

attribute [local instance] FUSSLINK.setFin

section Vd

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

/-- the data at `v_i` that do not use the facets -/
structure VD (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) (i : B) {r : ℕ} (P : Fin r → Set B) (Qc : ∀ c, (P c → ℂ) → P c → ℂ)
    (Θ : OpenPartialHomeomorph (B → ℂ) (ℂ × ∀ c, P c → ℂ)) (δ : ℝ) (z1 : B → ℂ) : Prop where
  hQ : IsQ cs χ m Q
  hC : CELLS cs Q
  hP : Comps M {i} P
  hQc : ∀ c, IsQ (pcs cs (P c)) (pchi χ (P c)) m (Qc c)
  hCc : ∀ c, CELLS (pcs cs (P c)) (Qc c)
  d0 : 0 < δ
  hb : Metric.ball ((1 : ℂ), (0 : ∀ c, P c → ℂ)) δ ⊆ Θ.target
  hz1 : z1 ∈ Θ.source
  h1 : Θ z1 = (1, 0)
  hq : ∀ z ∈ Θ.source, Q z = mk' cs i P (Θ z).1 fun c => Qc c ((Θ z).2 c)
  hrg : ∀ z ∈ Θ.source, z ∈ Rg cs ↔ ∀ c, (Θ z).2 c ∈ Rg (pcs cs (P c))

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {i : B} {r : ℕ} {P : Fin r → Set B} {Qc : ∀ c, (P c → ℂ) → P c → ℂ}
  {Θ : OpenPartialHomeomorph (B → ℂ) (ℂ × ∀ c, P c → ℂ)} {δ : ℝ} {z1 : B → ℂ}

local notation "ω" => TWM.fundW M

namespace VD

variable (V : VD cs χ m Q i P Qc Θ δ z1)

include V

theorem hX (z : B → ℂ) (hz : z ∈ Θ.source) : z ∈ Xr cs Q ↔ (Θ z).1.im = 0 ∧ ∀ c, (Θ z).2 c ∈ Xr (pcs cs (P c)) (Qc c) := by
  change (z ∈ Rg cs ∧ ∀ j, (Q z j).im = 0) ↔ _ ∧ ∀ c, (_ ∈ Rg (pcs cs (P c)) ∧ ∀ j, (Qc c _ j).im = 0)
  rw [V.hrg z hz, V.hq z hz, real_mk V.hP, forall_and]; tauto

theorem qz1 : Q z1 = rc fun j => ω i j := by
  rw [V.hq z1 V.hz1, V.h1]
  have h0 : ∀ c, Qc c 0 = 0 := fun c => q0 _ (V.hQc c)
  have h2 := rc_split (cs := cs) V.hP fun j => ω i j
  rw [(lk_om (cs := cs) V.hP).1] at h2
  simp only [(lk_om (cs := cs) V.hP).2] at h2
  rw [h2, Complex.ofReal_one]
  congr 1; funext c; rw [show ((1 : ℂ), (0 : ∀ c, P c → ℂ)).2 c = 0 from rfl, h0]; funext j; simp [rc]

variable {D : ∀ c, Set (P c → ℂ)} (hD : ∀ c, IsCell (pcs cs (P c)) (Qc c) (D c))

include hD

theorem scal : ∀ c, ∀ t : ℝ, 0 < t → ∀ u ∈ D c, (t : ℂ) • u ∈ D c := fun c t ht u hu => cell_smul (V.hQc c) (hD c) ht hu

/-- the cell of a family of cells -/
theorem cell_ex : ∃ Z, IsCell cs Q Z ∧ Nn Θ D δ ⊆ Z ∧ z1 ∈ closure Z :=
  EVENBOX.comp_ex Θ V.d0 V.hb V.hz1 V.h1 V.hX (V.scal hD) hD

theorem clos1 : z1 ∈ closure (Nn Θ D δ) := EVENBOX.nn_clos Θ V.d0 V.hb V.hz1 V.h1 (V.scal hD) fun c => cell_ne' (hD c)

omit hD in
/-- the germ of a cell at `z_1` -/
theorem grm {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hcl : z1 ∈ closure Z) : ∃ ε > 0, (∀ z ∈ Z, ‖Q z - Q z1‖ < ε → z ∈ Θ.source ∧ Θ z ∈ Metric.ball (1, 0) δ) ∧
    ∀ z0 ∈ Z, ‖Q z0 - Q z1‖ < ε → ∀ z ∈ Z, ‖Q z - Q z1‖ < ε → z ∈ Nn Θ (fun c => connectedComponentIn (Xr (pcs cs (P c)) (Qc c)) ((Θ z0).2 c)) δ := by
  obtain ⟨-, k2, -, -, -, G, g1, -, g3, -⟩ := V.hC Z hZ
  have hmap : Set.MapsTo Q Z (TK (Kc Q Z)) := fun z hz => re_mem hZ hz
  have hmc := hmap.closure (q_cont V.hQ)
  have h1 : ContinuousOn (fun p => G (Q p)) (closure Z) := g1.comp (q_cont V.hQ).continuousOn hmc
  have key : Set.EqOn (fun p => G (Q p)) id (closure Z) := Set.EqOn.of_subset_closure (fun z hz => g3 z hz) h1 continuousOn_id subset_closure le_rfl
  have hsub : rc '' Kc Q Z ⊆ closure (TK (Kc Q Z)) := by
    rintro _ ⟨v, hv, rfl⟩; exact subset_closure (show (fun j => (rc v j).re) ∈ Kc Q Z by simpa [rc] using hv)
  let L : (B → ℝ) →ₗ[ℝ] (B → ℂ) := { toFun := rc, map_add' := fun u v => by funext j; simp [rc], map_smul' := fun c u => by funext j; simp [rc] }
  have hcv : Convex ℝ (rc '' Kc Q Z) := k2.linear_image L
  refine EVENBOX.germ Θ V.d0 V.hz1 V.h1 V.hX (cell_sub hZ) hcv (fun z hz => ⟨_, re_mem hZ hz, funext fun j => Complex.ext (by simp [rc]) (by simp [rc, (cell_sub hZ hz).2 j])⟩) ?_ g3 (g1.mono hsub) ?_ (q_cont V.hQ).continuousAt hcl
  · rintro _ ⟨v, ⟨z, hz, h⟩, rfl⟩; rw [← h, g3 z hz]; exact hz
  · have h2 := (g1 (Q z1) (hmc hcl)).mono hsub
    have h3 : G (Q z1) = z1 := key hcl
    unfold ContinuousWithinAt at h2; rwa [h3] at h2

/-- all points of the cell near `z_1` are in the box part -/
theorem nn_near {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hN : Nn Θ D δ ⊆ Z) : ∃ ε > 0, ∀ z ∈ Z, ‖Q z - Q z1‖ < ε → z ∈ Nn Θ D δ := by
  have hcl := V.clos1 hD
  obtain ⟨ε, hε, -, h2⟩ := V.grm hZ (closure_mono hN hcl)
  refine ⟨ε, hε, fun z hz h => ?_⟩
  have hc : ContinuousAt (fun z => ‖Q z - Q z1‖) z1 := by have := q_cont V.hQ; fun_prop
  obtain ⟨z0, h3, h4⟩ := mem_closure_iff_nhds.1 hcl _ (hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε)))
  have h5 := h2 z0 (hN h4) h3 z hz h
  refine ⟨h5.1, h5.2.1, h5.2.2.1, fun c => ?_⟩
  rw [cell_eq (hD c) (h4.2.2.2 c)]; exact h5.2.2.2 c

omit hD in
/-- a cell with `z_1` in the closure is the cell of a family of cells -/
theorem fam_ex {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hcl : z1 ∈ closure Z) : ∃ D : ∀ c, Set (P c → ℂ), (∀ c, IsCell (pcs cs (P c)) (Qc c) (D c)) ∧
    ∀ Z', IsCell cs Q Z' → Nn Θ D δ ⊆ Z' → Z' = Z := by
  obtain ⟨ε, hε, h0, h2⟩ := V.grm hZ hcl
  have hc : ContinuousAt (fun z => ‖Q z - Q z1‖) z1 := by have := q_cont V.hQ; fun_prop
  obtain ⟨z0, h3, h4⟩ := mem_closure_iff_nhds.1 hcl _ (hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε)))
  have h5 := h2 z0 h4 h3 z0 h4 h3
  exact ⟨_, fun c => ⟨_, ((V.hX z0 h5.1).1 (cell_sub hZ h4)).2 c, rfl⟩, fun Z' hZ' h => cell_uni hZ' hZ (h h5) h4⟩

/-- two families with one cell are equal -/
theorem fam_uni {D' : ∀ c, Set (P c → ℂ)} (hD' : ∀ c, IsCell (pcs cs (P c)) (Qc c) (D' c)) {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) (h : Nn Θ D δ ⊆ Z) (h' : Nn Θ D' δ ⊆ Z) : D = D' := by
  obtain ⟨ε, hε, h2⟩ := V.nn_near hD hZ h
  have hc : ContinuousAt (fun z => ‖Q z - Q z1‖) z1 := by have := q_cont V.hQ; fun_prop
  obtain ⟨z0, h3, h4⟩ := mem_closure_iff_nhds.1 (V.clos1 hD') _ (hc.preimage_mem_nhds (Iio_mem_nhds (by simpa using hε)))
  have h5 := h2 z0 (h' h4) h3
  funext c; exact cell_uni (hD c) (hD' c) (h5.2.2.2 c) (h4.2.2.2 c)

omit hD in
/-- points with given coordinates -/
theorem pt {l : ℂ} {u : ∀ c, P c → ℂ} (hl : ‖l - 1‖ < δ) (hu : ∀ c, ‖u c‖ < δ) : Θ.symm (l, u) ∈ Θ.source ∧ Θ (Θ.symm (l, u)) = (l, u) ∧ Θ (Θ.symm (l, u)) ∈ Metric.ball (1, 0) δ ∧ (l, u) ∈ Θ.target ∧
    Q (Θ.symm (l, u)) = mk' cs i P l fun c => Qc c (u c) := by
  have h1 : (l, u) ∈ Metric.ball ((1 : ℂ), (0 : ∀ c, P c → ℂ)) δ := (EVENBOX.ball_iff _ V.d0).2 ⟨hl, hu⟩
  have h2 := Θ.right_inv (V.hb h1)
  have h3 := Θ.map_target (V.hb h1)
  exact ⟨h3, h2, by rw [h2]; exact h1, V.hb h1, by rw [V.hq _ h3, h2]⟩

/-- **the cone of the cell near `ω_i`** is the product of the cones of the cells -/
theorem knear {Z : Set (B → ℂ)} (hZ : IsCell cs Q Z) (hN : Nn Θ D δ ⊆ Z) : ∃ ε > 0, ∀ u : B → ℝ, ‖u - fun j => ω i j‖ < ε → (u ∈ Kc Q Z ↔ ∀ c, kc cs i P c u ∈ Kc (Qc c) (D c)) := by
  obtain ⟨ε, hε, h2⟩ := V.nn_near hD hZ hN
  choose η hη h3 using fun c => small _ (V.hQc c) V.d0
  have c0 : Continuous (rc : (B → ℝ) → B → ℂ) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have c1 : ∀ᶠ u in 𝓝 fun j => ω i j, ‖rc u - Q z1‖ < ε := by
    have : ContinuousAt (fun u => ‖rc u - Q z1‖) fun j => ω i j := by fun_prop
    exact this.eventually (Iio_mem_nhds (by rw [V.qz1]; simpa using hε))
  have c2 : ∀ᶠ u in 𝓝 fun j => ω i j, |lc cs i u - 1| < δ := by
    have h := lc_cont (cs := cs) (i := i)
    have : ContinuousAt (fun u => |lc cs i u - 1|) fun j => ω i j := by fun_prop
    exact this.eventually (Iio_mem_nhds (by dsimp only; rw [(lk_om (cs := cs) V.hP).1]; simpa using V.d0))
  have c3 : ∀ᶠ u in 𝓝 fun j => ω i j, ∀ c, ‖rc (kc cs i P c u)‖ < η c := by
    refine eventually_all.2 fun c => ?_
    have c0' : Continuous (rc : (P c → ℝ) → P c → ℂ) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
    have h := kc_cont (cs := cs) (i := i) (P := P) c
    have : ContinuousAt (fun u => ‖rc (kc cs i P c u)‖) fun j => ω i j := by fun_prop
    refine this.eventually (Iio_mem_nhds ?_)
    dsimp only; rw [(lk_om (cs := cs) V.hP).2 c]
    have h0 : rc (0 : P c → ℝ) = 0 := by funext j; simp [rc]
    rw [h0, norm_zero]; exact hη c
  obtain ⟨ε', hε', h4⟩ := Metric.eventually_nhds_iff.1 (c1.and (c2.and c3))
  refine ⟨ε', hε', fun u hu => ?_⟩
  obtain ⟨d1, d2, d3⟩ := h4 (by rw [dist_eq_norm]; exact hu)
  constructor
  · rintro ⟨z, hz, h⟩ c
    have h5 := h2 z hz (by rw [h]; exact d1)
    have h6 : mk' cs i P (Θ z).1 (fun c => Qc c ((Θ z).2 c)) = mk' cs i P (lc cs i u) fun c => rc (kc cs i P c u) := (V.hq z h5.1).symm.trans (h.trans (rc_split V.hP u))
    exact ⟨_, h5.2.2.2 c, congrFun (mk_inj V.hP h6).2 c⟩
  · intro h
    choose w hw h5 using h
    have h6 : ∀ c, ‖w c‖ < δ := fun c => h3 c _ (by rw [h5 c]; exact d3 c)
    obtain ⟨h7, h8⟩ := EVENBOX.pt_mem Θ V.d0 V.hb (D := D) d2 hw h6
    refine ⟨_, hN h7, ?_⟩
    rw [V.hq _ h7.1, h8]; dsimp only
    rw [rc_split (cs := cs) V.hP u]; congr 1; funext c; exact h5 c

end VD

end Vd

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

open EVENBOX (Nn)

attribute [local instance] FUSSLINK.setFin

section Vh

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {i : B} {r : ℕ} {P : Fin r → Set B} {Qc : ∀ c, (P c → ℂ) → P c → ℂ}
  {Θ : OpenPartialHomeomorph (B → ℂ) (ℂ × ∀ c, P c → ℂ)} {δ : ℝ} {z1 : B → ℂ}

local notation "ω" => TWM.fundW M

theorem mk_lin (l l' a : ℂ) (z z' : ∀ c, P c → ℂ) : mk' cs i P (l + a * l') (fun c => z c + a • z' c) = mk' cs i P l z + a • mk' cs i P l' z' := by
  unfold mk'
  simp only [emC_add, emC_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_add, add_smul, mul_smul]
  abel

theorem rc_norm {B : Type} [Fintype B] (v : B → ℝ) : ‖rc v‖ = ‖v‖ := by
  simp only [Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun j _ => ?_
  ext; simp [rc]

/-- `e^(-iθ)` has norm one -/
theorem ex_norm (θ : ℝ) : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _

namespace VD

variable (V : VD cs χ m Q i P Qc Θ δ z1)

include V

/-- **the half turn of a component gives the half turn at `v_i`** -/
theorem half {D : ∀ c, Set (P c → ℂ)} (hD : ∀ c, IsCell (pcs cs (P c)) (Qc c) (D c)) {c0 : Fin r} {G : Set (P c0 → ℂ)} {Z Z' : Set (B → ℂ)} (hN : Nn Θ D δ ⊆ Z) (hN' : Nn Θ (Function.update D c0 G) δ ⊆ Z')
    {σ : ℝ} (hs : ∀ c w, ‖Qc c w‖ < σ → ‖w‖ < δ) {η : B → ℝ} (h1 : |lc cs i η - 1| < δ) (h2 : ∀ c, ‖kc cs i P c η‖ < σ) (h3 : ∀ c, c ≠ c0 → kc cs i P c η ∈ Kc (Qc c) (D c))
    {y : P c0 → ℝ} (hH : Half (pcs cs (P c0)) (Qc c0) (D c0) G (kc cs i P c0 η) y) {T : ℝ} {yb : B → ℝ} (hy : yb = emR (P c0) y + T • fun j => ω i j) : Half cs Q Z Z' η yb := by
  obtain ⟨a₀, L, h0, hL, hh⟩ := hH
  have h3' : ∀ c, ∃ w : P c → ℂ, c ≠ c0 → w ∈ D c ∧ Qc c w = rc (kc cs i P c η) := fun c => by
    by_cases hc : c = c0
    · exact ⟨0, fun h => absurd hc h⟩
    · obtain ⟨w, hw, h⟩ := h3 c hc; exact ⟨w, fun _ => ⟨hw, h⟩⟩
  choose w hw using h3'
  set a₁ := min a₀ (min ((δ - |lc cs i η - 1|) / (|T| + 1)) ((σ - ‖kc cs i P c0 η‖) / (‖y‖ + 1))) with ha₁
  have e1 : 0 < (δ - |lc cs i η - 1|) / (|T| + 1) := div_pos (by linarith) (by positivity)
  have e2 : 0 < (σ - ‖kc cs i P c0 η‖) / (‖y‖ + 1) := div_pos (by linarith [h2 c0]) (by positivity)
  let E : ℝ → ℝ → ℂ := fun a θ => (a : ℂ) * Complex.exp (-(θ * Complex.I))
  let p : ℝ → ℝ → ℂ × ∀ c, P c → ℂ := fun a θ => ((lc cs i η : ℂ) + E a θ * T, Function.update w c0 (L a θ))
  have hE : ∀ a θ, 0 < a → ‖E a θ‖ = a := fun a θ ha => by simp only [E]; rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hsub : ∀ a ∈ Set.Ioo 0 a₁, a ∈ Set.Ioo 0 a₀ := fun a ha => ⟨ha.1, ha.2.trans_le (min_le_left _ _)⟩
  have n1 : ∀ a ∈ Set.Ioo 0 a₁, ∀ θ, ‖(p a θ).1 - 1‖ < δ := fun a ha θ => by
    have k1 : a < (δ - |lc cs i η - 1|) / (|T| + 1) := ha.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at k1
    have k2 : (p a θ).1 - 1 = ((lc cs i η - 1 : ℝ) : ℂ) + E a θ * T := by simp only [p]; push_cast; ring
    rw [k2]
    refine (norm_add_le _ _).trans_lt ?_
    rw [Complex.norm_real, norm_mul, hE a θ ha.1, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [ha.1, abs_nonneg T]
  have n2 : ∀ a ∈ Set.Ioo 0 a₁, ∀ θ ∈ Set.Icc 0 Real.pi, ∀ c, ‖(p a θ).2 c‖ < δ := fun a ha θ hθ c => by
    simp only [p]
    by_cases hc : c = c0
    · subst hc; rw [Function.update_self]
      refine hs c _ ?_
      have k1 : a < (σ - ‖kc cs i P c η‖) / (‖y‖ + 1) := ha.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ (by positivity)] at k1
      rw [((hh a (hsub a ha)).2.2 θ hθ).2]
      refine (norm_add_le _ _).trans_lt ?_
      rw [show ‖((a : ℂ) * Complex.exp (-(θ * Complex.I))) • rc y‖ = ‖E a θ‖ * ‖rc y‖ from norm_smul _ _, hE a θ ha.1, rc_norm, rc_norm]
      nlinarith [ha.1, norm_nonneg y]
    · rw [Function.update_of_ne hc]
      refine hs c _ ?_
      rw [(hw c hc).2, rc_norm]; exact h2 c
  have hpt := fun a ha θ hθ => V.pt (n1 a ha θ) (n2 a ha θ hθ)
  refine ⟨a₁, fun a θ => Θ.symm (p a θ), lt_min h0 (lt_min e1 e2), ?_, fun a ha => ⟨?_, ?_, fun θ hθ => ⟨?_, ?_⟩⟩⟩
  · refine Θ.continuousOn_symm.comp (f := fun q : ℝ × ℝ => p q.1 q.2) ?_ fun q hq => (hpt q.1 hq.1 q.2 hq.2).2.2.2.1
    refine ContinuousOn.prodMk (Continuous.continuousOn (by simp only [E]; fun_prop)) (continuousOn_pi.2 fun c => ?_)
    by_cases hc : c = c0
    · subst hc; simp only [Function.update_self]
      exact hL.mono fun q hq => ⟨hsub _ hq.1, hq.2⟩
    · simp only [Function.update_of_ne hc]; exact continuousOn_const
  · have hθ : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    obtain ⟨q1, q2, q3, -, -⟩ := hpt a ha 0 hθ
    refine hN ⟨q1, q3, ?_, fun c => ?_⟩
    · rw [q2]; simp [p, E]
    · rw [q2]; simp only [p]
      by_cases hc : c = c0
      · subst hc; rw [Function.update_self]; exact (hh a (hsub a ha)).1
      · rw [Function.update_of_ne hc]; exact (hw c hc).1
  · have hθ : Real.pi ∈ Set.Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    obtain ⟨q1, q2, q3, -, -⟩ := hpt a ha Real.pi hθ
    refine hN' ⟨q1, q3, ?_, fun c => ?_⟩
    · rw [q2]; simp [p, E, Complex.exp_neg, Complex.exp_pi_mul_I]
    · rw [q2]; simp only [p]
      by_cases hc : c = c0
      · subst hc; rw [Function.update_self, Function.update_self]; exact (hh a (hsub a ha)).2.1
      · rw [Function.update_of_ne hc, Function.update_of_ne hc]; exact (hw c hc).1
  · obtain ⟨q1, q2, -, -, -⟩ := hpt a ha θ hθ
    rw [V.hrg _ q1, q2]
    intro c; simp only [p]
    by_cases hc : c = c0
    · subst hc; rw [Function.update_self]; exact ((hh a (hsub a ha)).2.2 θ hθ).1
    · rw [Function.update_of_ne hc]
      exact (cell_sub (hD c) (hw c hc).1).1
  · obtain ⟨-, -, -, -, q5⟩ := hpt a ha θ hθ
    change Q (Θ.symm ((p a θ).1, (p a θ).2)) = _
    rw [q5, rc_split (cs := cs) V.hP η]
    have k1 : rc yb = mk' cs i P (T : ℂ) fun c => rc (Function.update (0 : ∀ c, P c → ℝ) c0 y c) := by
      rw [mk_real, hy]; congr 1
      rw [add_comm]; congr 1
      rw [Finset.sum_eq_single c0]
      · rw [Function.update_self]
      · intro c _ hc; rw [Function.update_of_ne hc]; funext j; simp [emR]
      · intro h; exact absurd (Finset.mem_univ c0) h
    rw [k1, ← mk_lin]
    simp only [p]
    congr 1; funext c
    by_cases hc : c = c0
    · subst hc; rw [Function.update_self, Function.update_self]; exact ((hh a (hsub a ha)).2.2 θ hθ).2
    · rw [Function.update_of_ne hc, Function.update_of_ne hc, (hw c hc).2]; funext j; simp [rc]

end VD

end Vh

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

open EVENBOX (Nn)

attribute [local instance] FUSSLINK.setFin

section Vl

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {i : B} {r : ℕ} {P : Fin r → Set B} {Qc : ∀ c, (P c → ℂ) → P c → ℂ}
  {Θ : OpenPartialHomeomorph (B → ℂ) (ℂ × ∀ c, P c → ℂ)} {δ : ℝ} {z1 : B → ℂ}

variable (hM : F16.IsIrreducible M) (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

local notation "ω" => TWM.fundW M

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

/-- the vertex `r_1(v_i)` -/
theorem r1_vt (i : B) : r1 cs χ m (LINKM.vt χ st m i 1) = fz χ m (χ.colour i) • cv (ω i) := by
  unfold LINKM.vt; rw [r1_cl, rho_one]
  congr 1
  unfold fz
  rcases va_1 χ i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  · simp
  · rw [if_pos rfl]; congr 3; push_cast; ring

/-- the cells of the facets of the components -/
structure CELc (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (P : Fin r → Set B) (s' : ∀ c, P c → P c) (Qc : ∀ c, (P c → ℂ) → P c → ℂ) (cel : ∀ c, Set (Vx (P c)) → Set (P c → ℂ)) : Prop where
  irr : ∀ c, F16.IsIrreducible (F13.restrictMatrix M (P c))
  hs : ∀ c j, F16.CoxeterSystem.geometricRepresentation (pcs cs (P c)) (Fw (pchi χ (P c)) (pchi χ (P c)).order) (simpleRoot j) = -simpleRoot (s' c j)
  bij : ∀ c, Set.BijOn (cel c) (Fcs (pchi χ (P c)) (s' c) m) {Z | IsCell (pcs cs (P c)) (Qc c) Z}
  con : ∀ c, ∀ A ∈ Fcs (pchi χ (P c)) (s' c) m, Kc (Qc c) (cel c A) = Cone A
  clo : ∀ c, ∀ A ∈ Fcs (pchi χ (P c)) (s' c) m, ∀ v ∈ A, r1 (pcs cs (P c)) (pchi χ (P c)) m v ∈ closure (cel c A)
  clb : ∀ c, ∀ A ∈ Fcs (pchi χ (P c)) (s' c) m, ∀ v ∈ Vtx (pchi χ (P c)) (s' c) m, r1 (pcs cs (P c)) (pchi χ (P c)) m v ∈ closure (cel c A) → v ∈ A
  chm : ∀ c s A, Over (pchi χ (P c)) (s' c) m A (Far (pchi χ (P c)) (s' c) m s (m / 2)) → cel c A = RC (pcs cs (P c)) (pchi χ (P c)) m A
  hlf : ∀ c A A' b b' q, WallF (pchi χ (P c)) (s' c) m A A' b b' q → ∀ η ∈ Face A b, Half (pcs cs (P c)) (Qc c) (cel c A) (cel c A') η (yv b)

/-- `f` is zero but at `c0` -/
theorem emR_single {c0 : Fin r} (y : P c0 → ℝ) : ∑ c, emR (P c) (Function.update (0 : ∀ c, P c → ℝ) c0 y c) = emR (P c0) y := by
  rw [Finset.sum_eq_single c0]
  · rw [Function.update_self]
  · intro c _ hc; rw [Function.update_of_ne hc]; funext j; simp [emR]
  · intro h; exact absurd (Finset.mem_univ c0) h

include hM hm hst in
/-- **the labels at `v_i`** -/
theorem loc_vi (he : Even m) (V : VD cs χ m Q i P Qc Θ δ z1) {cel : ∀ c, Set (Vx (P c)) → Set (P c → ℂ)} (E : CELc cs χ m P s' Qc cel)
    (hr1 : ∃ s : ℝ, 0 < s ∧ z1 = (s : ℂ) • r1 cs χ m (LINKM.vt χ st m i 1))
    (hbij : Set.BijOn (LINKM.Star χ st m i κ τ 1) {F : ∀ c, Set (Vx (P c)) | ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m} {A | A ∈ Fcs χ st m ∧ LINKM.vt χ st m i 1 ∈ A})
    (hWA : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → ∀ A' b b' q', WallF χ st m (LINKM.Star χ st m i κ τ 1 F) A' b b' q' → b ≠ LINKM.vt χ st m i 1 →
      ∃ c G v v' q, WallF (pchi χ (P c)) (s' c) m (F c) G v v' q ∧ A' = LINKM.Star χ st m i κ τ 1 (Function.update F c G) ∧ b = LINKM.ph cs i κ τ 1 c v)
    (h5 : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → ∀ s, Over χ st m (LINKM.Star χ st m i κ τ 1 F) (Far χ st m s (m / 2)) → ∀ Z, IsCell cs Q Z → Nn Θ (fun c => cel c (F c)) δ ⊆ Z → Z = RC cs χ m (LINKM.Star χ st m i κ τ 1 F)) :
    LOC cs χ st m Q (LINKM.vt χ st m i 1) := by
  have hcell : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → ∀ c, IsCell (pcs cs (P c)) (Qc c) (cel c (F c)) := fun F hF c => (E.bij c).mapsTo (hF c)
  have h1 : ∀ A, A ∈ Fcs χ st m ∧ LINKM.vt χ st m i 1 ∈ A → ∃ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) ∧ LINKM.Star χ st m i κ τ 1 F = A := fun A hA => hbij.surjOn hA
  choose! FA hFA hFS using h1
  have h2 : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → ∃ Z, IsCell cs Q Z ∧ Nn Θ (fun c => cel c (F c)) δ ⊆ Z ∧ z1 ∈ closure Z := fun F hF => V.cell_ex (hcell F hF)
  choose! ZF hZ1 hZ2 hZ3 using h2
  have hS : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → LINKM.Star χ st m i κ τ 1 F ∈ Fcs χ st m ∧ LINKM.vt χ st m i 1 ∈ LINKM.Star χ st m i κ τ 1 F := fun F hF => hbij.mapsTo hF
  have hFF : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → FA (LINKM.Star χ st m i κ τ 1 F) = F := fun F hF => hbij.injOn (hFA _ (hS F hF)) hF (hFS _ (hS F hF))
  obtain ⟨s, hs, hz⟩ := hr1
  have cl1 : ∀ Z, IsCell cs Q Z → (r1 cs χ m (LINKM.vt χ st m i 1) ∈ closure Z ↔ z1 ∈ closure Z) := fun Z hZ => by
    constructor
    · intro h; rw [hz]; exact clos_smul V.hQ hZ hs h
    · intro h
      have := clos_smul V.hQ hZ (inv_pos.2 hs) h
      rwa [hz, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul] at this
  refine ⟨fun A => ZF (FA A), fun A hA hv => ⟨hZ1 _ (hFA A ⟨hA, hv⟩), (cl1 _ (hZ1 _ (hFA A ⟨hA, hv⟩))).2 (hZ3 _ (hFA A ⟨hA, hv⟩))⟩, fun Z hZ hcl => ?_, fun A hA hv => ?_, fun A A' b b' c hw hv hb ε hε => ?_, fun s A hA hv => ?_, fun A hA A' hA' hv hv' k hk hkv H => ?_⟩
  · obtain ⟨D, hD, hD'⟩ := V.fam_ex hZ ((cl1 Z hZ).1 hcl)
    choose F hF hFD using fun c => (E.bij c).surjOn (hD c)
    have hFD' : (fun c => cel c (F c)) = D := funext hFD
    refine ⟨LINKM.Star χ st m i κ τ 1 F, ⟨(hS F hF).1, (hS F hF).2, ?_⟩, ?_⟩
    · dsimp only; rw [hFF F hF]; exact hD' _ (hZ1 F hF) (by rw [← hFD']; exact hZ2 F hF)
    · rintro A' ⟨a1, a2, a3⟩
      have hF' := hFA A' ⟨a1, a2⟩
      dsimp only at a3
      have h3 := hZ2 _ hF'
      rw [a3] at h3
      have h4 := hD' _ (hZ1 F hF) (by rw [← hFD']; exact hZ2 F hF)
      have h6 := hZ2 F hF
      rw [h4] at h6
      have h7 := V.fam_uni (hcell F hF) (hcell _ hF') hZ h6 h3
      rw [← hFS A' ⟨a1, a2⟩]
      congr 1
      funext c; exact ((E.bij c).injOn (hF c) (hF' c) (congrFun h7 c)).symm
  · have hF := hFA A ⟨hA, hv⟩
    have hA2 := hFS A ⟨hA, hv⟩
    set F := FA A with hFd
    choose xc hxc using fun c => en_ex (E.irr c) (pchi χ (P c)) hm (E.hs c) (hF c)
    obtain ⟨ε, hε, k1⟩ := V.knear (hcell F hF) (hZ1 F hF) (hZ2 F hF)
    obtain ⟨ε', hε', k2⟩ := star_cone hM χ hm hst V.hP hF (hS F hF).1 hxc he E.irr E.hs
    refine ⟨min ε ε', lt_min hε hε', fun u hu => ?_⟩
    rw [yv_vt χ he] at hu
    rw [k1 u (hu.trans_le (min_le_left _ _)), ← hA2, k2 u (hu.trans_le (min_le_right _ _))]
    exact forall_congr' fun c => by rw [E.con c _ (hF c)]
  · have hA : A ∈ Fcs χ st m := by
      obtain ⟨C, C', b₁, b₁', c₀, y, y', f, f', hW⟩ := TUBE.wd_of hM χ hm hst hw
      exact (TUBE.over_fcs hM χ hm hst).1 ⟨_, (TUBE.over_iff hM χ hm hst).2 ⟨_, _, hW.fa⟩⟩
    have hF := hFA A ⟨hA, hv⟩
    have hA2 := hFS A ⟨hA, hv⟩
    set F := FA A with hFd
    rw [← hA2] at hw
    obtain ⟨c0, G, v, v', q, hw', rfl, rfl⟩ := hWA F hF _ _ _ _ hw (Ne.symm hb)
    have hG : G ∈ Fcs (pchi χ (P c0)) (s' c0) m := by
      obtain ⟨C, C', b₁, b₁', c₀, y, y', f, f', hW⟩ := TUBE.wd_of (E.irr c0) (pchi χ (P c0)) hm (E.hs c0) hw'
      exact (TUBE.over_fcs (E.irr c0) (pchi χ (P c0)) hm (E.hs c0)).1 ⟨_, (TUBE.over_iff (E.irr c0) (pchi χ (P c0)) hm (E.hs c0)).2 ⟨_, _, hW.fa'⟩⟩
    have hF' : ∀ c, Function.update F c0 G c ∈ Fcs (pchi χ (P c)) (s' c) m := fun c => by
      by_cases hc : c = c0
      · subst hc; rw [Function.update_self]; exact hG
      · rw [Function.update_of_ne hc]; exact hF c
    choose xc hxc using fun c => en_ex (E.irr c) (pchi χ (P c)) hm (E.hs c) (hF c)
    have hvF : v ∈ F c0 := (TUBE.wall1 (E.irr c0) (pchi χ (P c0)) hm (E.hs c0) hw').1
    obtain ⟨k0, rfl⟩ : ∃ k, xc c0 k = v := by have : v ∈ Set.range (xc c0) := by rw [(hxc c0).2]; exact hvF
                                              exact this
    choose η' hη' hsm using fun c => small _ (V.hQc c) V.d0
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ > 0, ∀ c, σ ≤ η' c := by
      by_cases hr : Nonempty (Fin r)
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty η', (Finset.lt_inf'_iff _).2 fun c _ => hη' c, fun c => Finset.inf'_le _ (Finset.mem_univ c)⟩
      · exact ⟨1, one_pos, fun c => absurd ⟨c⟩ hr⟩
    have c1 : ∀ᶠ u in 𝓝 fun j => ω i j, ‖u - fun j => ω i j‖ < ε := by
      have : ContinuousAt (fun u : B → ℝ => ‖u - fun j => ω i j‖) fun j => ω i j := by fun_prop
      exact this.eventually (Iio_mem_nhds (by simpa using hε))
    have c2 : ∀ᶠ u in 𝓝 fun j => ω i j, |lc cs i u - 1| < δ := by
      have h := lc_cont (cs := cs) (i := i)
      have : ContinuousAt (fun u => |lc cs i u - 1|) fun j => ω i j := by fun_prop
      exact this.eventually (Iio_mem_nhds (by dsimp only; rw [(lk_om (cs := cs) V.hP).1]; simpa using V.d0))
    have c3 : ∀ᶠ u in 𝓝 fun j => ω i j, ∀ c, ‖kc cs i P c u‖ < σ := by
      refine eventually_all.2 fun c => ?_
      have h := kc_cont (cs := cs) (i := i) (P := P) c
      have : ContinuousAt (fun u => ‖kc cs i P c u‖) fun j => ω i j := by fun_prop
      refine this.eventually (Iio_mem_nhds ?_)
      dsimp only; rw [(lk_om (cs := cs) V.hP).2 c, norm_zero]; exact hσ
    obtain ⟨η, ⟨d1, d2, d3⟩, f1, f2, f3⟩ := star_face hM χ hm hst V.hP hF (hS F hF).1 hxc he E.irr E.hs c0 k0 (c1.and (c2.and c3))
    rw [← hA2]
    refine ⟨η, f1, by rw [yv_vt χ he]; exact d1, ?_⟩
    dsimp only
    rw [hFF F hF, hFF _ hF']
    obtain ⟨T, hT⟩ := yv_ph (κ := κ) (τ := τ) (i := i) χ he c0 (fcs_vtx (E.irr c0) (pchi χ (P c0)) hm (E.hs c0) (hF c0) hvF)
    refine V.half (hcell F hF) (hZ2 F hF) (G := cel c0 G) ?_ (fun c w h => hsm c w (h.trans_le (hσ' c))) d2 d3 (fun c hc => by rw [E.con c _ (hF c)]; exact f2 c hc) (E.hlf c0 _ _ _ _ _ hw' _ f3) hT
    have h7 : Function.update (fun c => cel c (F c)) c0 (cel c0 G) = fun c => cel c (Function.update F c0 G c) := by
      funext c
      by_cases hc : c = c0
      · subst hc; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hc, Function.update_of_ne hc]
    rw [h7]; exact hZ2 _ hF'
  · have hA' : A ∈ Fcs χ st m := (TUBE.over_fcs hM χ hm hst).1 ⟨_, hA⟩
    have hF := hFA A ⟨hA', hv⟩
    have hA2 := hFS A ⟨hA', hv⟩
    dsimp only
    rw [h5 _ hF s (by rw [hA2]; exact hA) _ (hZ1 _ hF) (hZ2 _ hF), hA2]
  · have hF := hFA A ⟨hA, hv⟩
    have hA2 := hFS A ⟨hA, hv⟩
    have hF' := hFA A' ⟨hA', hv'⟩
    have hA2' := hFS A' ⟨hA', hv'⟩
    dsimp only at H
    set F := FA A with hFd
    set F' := FA A' with hFd'
    rw [← hA2] at hk
    rcases hk with hk | ⟨c0, e, hec, rfl⟩
    · exact absurd hk hkv
    have heV := fcs_vtx (E.irr c0) (pchi χ (P c0)) hm (E.hs c0) (hF c0) hec
    obtain ⟨T, hT⟩ := yv_ph (κ := κ) (τ := τ) (i := i) χ he c0 heV
    have key : ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → ∃ ε > 0, ∀ p ∈ closure (ZF F), ‖Q p - Q z1‖ < ε → p ∈ Θ.source ∧ ∀ c, (Θ p).2 c ∈ closure (cel c (F c)) := fun F hF => by
      obtain ⟨ε, hε, k1⟩ := V.nn_near (hcell F hF) (hZ1 F hF) (hZ2 F hF)
      obtain ⟨ε', hε', k2⟩ := near_clos χ V.hQ V.hC (hZ1 F hF) (hZ3 F hF) (Θ.open_source.mem_nhds V.hz1)
      refine ⟨min ε ε', lt_min hε hε', fun p hp h => ?_⟩
      have hps := k2 p hp (h.trans_le (min_le_right _ _))
      refine ⟨hps, fun c => ?_⟩
      have hc : ContinuousAt (fun z => ‖Q z - Q z1‖) p := by have := q_cont V.hQ; fun_prop
      have h8 : p ∈ closure (Nn Θ (fun c => cel c (F c)) δ) := by
        rw [mem_closure_iff_nhds]
        intro U hU
        obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := mem_closure_iff_nhds.1 hp _ (inter_mem hU (hc.preimage_mem_nhds (Iio_mem_nhds (h.trans_le (min_le_left _ _)))))
        exact ⟨z, hz1, k1 z hz3 hz2⟩
      have h9 : ContinuousAt (fun z => (Θ z).2 c) p := ((continuous_apply c).comp continuous_snd).continuousAt.comp (Θ.continuousAt hps)
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 h8 _ (h9.preimage_mem_nhds hU)
      exact ⟨_, hz1, hz2.2.2.2 c⟩
    obtain ⟨ε, hε, k1⟩ := key F hF
    obtain ⟨ε', hε', k2⟩ := key F' hF'
    set y := yv (LINKM.ph cs i κ τ 1 c0 e) with hy
    have c0' : Continuous fun a : ℝ => ‖rc ((fun j => ω i j) + a • y) - Q z1‖ := by
      have : Continuous (rc : (B → ℝ) → B → ℂ) := continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
      fun_prop
    have c1 : ∀ᶠ a in 𝓝 (0 : ℝ), ‖rc ((fun j => ω i j) + a • y) - Q z1‖ < min ε ε' := c0'.continuousAt.eventually (Iio_mem_nhds (by dsimp only; rw [zero_smul, add_zero, V.qz1]; simpa using ⟨hε, hε'⟩))
    obtain ⟨ε₂, hε₂, k3⟩ := Metric.eventually_nhds_iff.1 c1
    obtain ⟨a, ha, p, p1, p2, p3⟩ := H ε₂ hε₂
    rw [yv_vt χ he] at p3
    have k4 := k3 (y := a) (by rw [dist_zero_right, Real.norm_of_nonneg ha.1.le]; exact ha.2)
    rw [← p3] at k4
    obtain ⟨q1, q2⟩ := k1 p p1 (k4.trans_le (min_le_left _ _))
    obtain ⟨-, q3⟩ := k2 p p2 (k4.trans_le (min_le_right _ _))
    have q4 : Qc c0 ((Θ p).2 c0) = rc (a • yv e) := by
      have h7 : (fun j => ω i j) + a • y = (1 + a * T) • (fun j => ω i j) + ∑ c, emR (P c) (Function.update (0 : ∀ c, P c → ℝ) c0 (a • yv e) c) := by
        rw [emR_single, hT, emR_smul]; funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h8 := V.hq p q1
      rw [p3, h7, ← mk_real (cs := cs)] at h8
      have := congrFun (mk_inj V.hP h8).2 c0
      rw [Function.update_self] at this; exact this.symm
    obtain ⟨t, ht, h9⟩ : ∃ t : ℝ, 0 < t ∧ Qc c0 (r1 (pcs cs (P c0)) (pchi χ (P c0)) m e) = (t : ℂ) • rc (yv e) := by
      obtain ⟨x, g, px, rfl⟩ := heV
      obtain ⟨t, ht, h⟩ := rayq (st := s' c0) (pchi χ (P c0)) hm he (V.hQc c0) px g
      exact ⟨t, ht, by rw [h, yv_cl _ he, rc_cv]⟩
    obtain ⟨u, hu, hu'⟩ := root_ex (deg (pchi χ (P c0)) m) (deg_ne _) (div_pos ha.1 ht)
    have h10 : (Θ p).2 c0 = (u : ℂ) • r1 (pcs cs (P c0)) (pchi χ (P c0)) m e := by
      refine inj_clos (V.hQc c0) (V.hCc c0) (hcell F hF c0) (q2 c0) (clos_smul (V.hQc c0) (hcell F hF c0) hu (E.clo c0 _ (hF c0) e hec)) ?_
      rw [q4, q_smul (V.hQc c0), hu', h9, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ ht.ne']
      funext j; simp [rc]
    have h11 := q3 c0
    rw [h10] at h11
    have h12 := clos_smul (V.hQc c0) (hcell F' hF' c0) (inv_pos.2 hu) h11
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hu.ne', Complex.ofReal_one, one_smul] at h12
    rw [← hA2']
    exact Set.mem_insert_of_mem _ ⟨c0, e, E.clb c0 _ (hF' c0) e heV h12, rfl⟩

end Vl

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

open EVENBOX (Nn)

attribute [local instance] FUSSLINK.setFin

section Vc

open Classical

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} {i : B} {r : ℕ} {P : Fin r → Set B} {Qc : ∀ c, (P c → ℂ) → P c → ℂ}
  {Θ : OpenPartialHomeomorph (B → ℂ) (ℂ × ∀ c, P c → ℂ)} {δ : ℝ} {z1 : B → ℂ}

variable (hM : F16.IsIrreducible M) (hm : 1 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (F16.simpleRoot i) = -F16.simpleRoot (st i))

variable {s' : ∀ c, P c → P c} {κ : ∀ c, ℤ × P c → ℤ × B} {τ : ∀ c, ℤ × P c → ℝ}

local notation "ω" => TWM.fundW M

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

include hM hm hst in
/-- **at a chamber facet the cell is the cone of the rays** -/
theorem chm_vi (he : Even m) (V : VD cs χ m Q i P Qc Θ δ z1) {cel : ∀ c, Set (Vx (P c)) → Set (P c → ℂ)} (E : CELc cs χ m P s' Qc cel) (hK : IsCell cs Q (Cham M))
    {s0 : ℝ} (hs0 : 0 < s0) (hz : z1 = ((s0 : ℂ) * fz χ m (χ.colour i)) • cv (ω i))
    (heq : ∀ w u, w ∈ F16.parabolic cs {j | j ≠ i} → LINKM.Pts cs w u → ∀ z ∈ Θ.source, wC cs w z ∈ Θ.source ∧ (Θ (wC cs w z)).1 = (Θ z).1 ∧ ∀ c, (Θ (wC cs w z)).2 c = wC (pcs cs (P c)) (u c) ((Θ z).2 c))
    (hch : ∀ z ∈ Θ.source, z ∈ (fun z => fz χ m (χ.colour i) • z) '' Cham M → ∀ c, (Θ z).2 c ∈ (fun z => fz (pchi χ (P c)) m (χ.colour i) • z) '' Cham (F13.restrictMatrix M (P c)))
    (hbij : Set.BijOn (LINKM.Star χ st m i κ τ 1) {F : ∀ c, Set (Vx (P c)) | ∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m} {A | A ∈ Fcs χ st m ∧ LINKM.vt χ st m i 1 ∈ A})
    (hCL : ∀ p ≤ m, LINKM.CStar χ st m i κ (fun c => LINKM.Pg (pchi χ (P c)) (s' c) m (LINKM.va χ i).1 p) = LINKM.Pg χ st m (LINKM.va χ i).1 p)
    (hFl : ∀ w u, w ∈ F16.parabolic cs {j | j ≠ i} → LINKM.Pts cs w u → ∀ C' : ∀ c, Set (ℤ × P c), (∀ c, IsCl (pchi χ (P c)) (s' c) m (C' c)) →
      LINKM.Star χ st m i κ τ 1 (fun c => fac (pchi χ (P c)) (s' c) m (C' c) (u c) 0) = fac χ st m (LINKM.CStar χ st m i κ C') (1 * w) 0) :
    ∀ F : ∀ c, Set (Vx (P c)), (∀ c, F c ∈ Fcs (pchi χ (P c)) (s' c) m) → ∀ s, Over χ st m (LINKM.Star χ st m i κ τ 1 F) (Far χ st m s (m / 2)) → ∀ Z, IsCell cs Q Z → Nn Θ (fun c => cel c (F c)) δ ⊆ Z → Z = RC cs χ m (LINKM.Star χ st m i κ τ 1 F) := by
  intro F hF s hA Z hZ hN
  have hp : m = 2 * (m / 2) := by obtain ⟨q, rfl⟩ := he; omega
  obtain ⟨e1, w, hw, hA2⟩ := at_vi hM χ hm hst hp hA (Set.mem_insert _ _)
  have hwp : w ∈ F16.parabolic cs {j | j ≠ i} := fix_par i w hw
  obtain ⟨u, hu⟩ : ∃ u : ∀ c, F13.parabolic cs (P c), LINKM.Pts cs w u := FUSSLINK.split_ex V.hP (by rwa [show {j : B | j ∉ ({i} : Finset B)} = {j | j ≠ i} by ext j; simp])
  have hcl : ∀ c, IsCl (pchi χ (P c)) (s' c) m (LINKM.Pg (pchi χ (P c)) (s' c) m (LINKM.va χ i).1 (m / 2)) := fun c => by
    rw [← far_pg (E.irr c) (pchi χ (P c)) hm (E.hs c) hp, far_eq (E.irr c) (pchi χ (P c)) (E.hs c)]
    exact mx_cl (E.irr c) (pchi χ (P c)) hm (E.hs c) _ fun _ => by omega
  have hFe : F = fun c => fac (pchi χ (P c)) (s' c) m (LINKM.Pg (pchi χ (P c)) (s' c) m (LINKM.va χ i).1 (m / 2)) (u c) 0 :=
    hbij.injOn hF (fun c => fac_mem (E.irr c) (pchi χ (P c)) hm (E.hs c) (hcl c) _ _) (hA2.trans (by rw [hFl w u hwp hu _ hcl, hCL _ (by omega), one_mul]))
  have hD : ∀ c, cel c (F c) = (fun z => fz (pchi χ (P c)) m (χ.colour i) • wC (pcs cs (P c)) (u c) z) '' Cham (F13.restrictMatrix M (P c)) := fun c => by
    have h1 : F c = fac (pchi χ (P c)) (s' c) m (LINKM.Pg (pchi χ (P c)) (s' c) m (LINKM.va χ i).1 (m / 2)) (u c) 0 := congrFun hFe c
    rw [E.chm c (LINKM.va χ i).1 (F c) (by rw [far_pg (E.irr c) (pchi χ (P c)) hm (E.hs c) hp]; exact ⟨hcl c, _, _, h1⟩), h1]
    exact rc_vi (E.irr c) (pchi χ (P c)) hm (E.hs c) hp (va_1 χ i) (u c) (hcl c)
  have hClP : IsCl χ st m (LINKM.Pg χ st m (LINKM.va χ i).1 (m / 2)) := by rw [← e1]; exact hA.1
  rw [hA2, rc_vi hM χ hm hst hp (va_1 χ i) w hClP]
  set S := (fun z => fz χ m (χ.colour i) • wC cs w z) '' Cham M with hS
  obtain ⟨ρ0, hρ0, hρ1⟩ := fz_pow χ he (χ.colour i)
  have hSc : IsCell cs Q S := cell_im (CG cs _ (fz_ne χ _) w) (cg_xr χ V.hQ (fz_ne χ _) hρ0 hρ1 w) hK
  let v : ℝ → B →₀ ℝ := fun t => s0 • ω i + t • ∑ j, (1 : ℝ) • ω j
  let x : ℝ → B → ℂ := fun t => fz χ m (χ.colour i) • (cv (ρ cs w (s0 • ω i)) + (t : ℂ) • cv (ρ cs w (∑ j, (1 : ℝ) • ω j)))
  have hx : ∀ t, x t = fz χ m (χ.colour i) • wC cs w (cv (v t)) := fun t => by
    simp only [x, v]; rw [wC_cv, map_add, map_smul _ t, cv_add', cv_smul']
  have hxc : Continuous x := by simp only [x]; fun_prop
  have hx0 : x 0 = z1 := by
    simp only [x]; rw [Complex.ofReal_zero, zero_smul, add_zero, map_smul, hw, cv_smul', smul_smul, hz, mul_comm]
  have hv : ∀ t, 0 < t → v t ∈ Cc M := fun t ht j => by
    simp only [v]
    rw [map_add, map_smul, map_smul, gf_sum (cs := cs), gf_om (cs := cs), smul_eq_mul, smul_eq_mul]
    split_ifs <;> positivity
  have hU : Θ.source ∩ Θ ⁻¹' Metric.ball (1, 0) δ ∈ 𝓝 z1 := inter_mem (Θ.open_source.mem_nhds V.hz1) ((Θ.continuousAt V.hz1).preimage_mem_nhds (by rw [V.h1]; exact Metric.ball_mem_nhds _ V.d0))
  have hx1 : x ⁻¹' (Θ.source ∩ Θ ⁻¹' Metric.ball (1, 0) δ) ∈ 𝓝 (0 : ℝ) := hxc.continuousAt.preimage_mem_nhds (by rw [hx0]; exact hU)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hx1
  obtain ⟨hz1, hz2⟩ := hb (show ε / 2 ∈ Metric.ball (0 : ℝ) ε by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith)
  set z := x (ε / 2) with hzd
  have hzS : z ∈ S := ⟨cv (v (ε / 2)), by rw [cham_cc]; exact ⟨_, hv _ (by linarith), rfl⟩, (hx _).symm⟩
  have hui : LINKM.Pts cs w⁻¹ fun c => (u c)⁻¹ := fun c x => by
    have h1 := hu c (ρ (pcs cs (P c)) (u c)⁻¹ x)
    rw [← rho_mul, mul_inv_cancel, rho_one] at h1
    rw [← h1, rho_inv]
  obtain ⟨g1, -, g3⟩ := heq w⁻¹ _ (inv_mem hwp) hui z hz1
  have hy : wC cs w⁻¹ z ∈ (fun z => fz χ m (χ.colour i) • z) '' Cham M := by
    refine ⟨cv (v (ε / 2)), by rw [cham_cc]; exact ⟨_, hv _ (by linarith), rfl⟩, ?_⟩
    dsimp only; rw [hzd, hx, wC_smul, ← wC_mul, inv_mul_cancel, wC_one]
  have g4 := hch _ g1 hy
  have hzN : z ∈ Nn Θ (fun c => cel c (F c)) δ := by
    refine ⟨hz1, hz2, ((V.hX z hz1).1 (cell_sub hSc hzS)).1, fun c => ?_⟩
    obtain ⟨z', hz', g5⟩ := g4 c
    dsimp only at g5 ⊢
    rw [g3 c] at g5
    rw [hD c]
    refine ⟨z', hz', ?_⟩
    dsimp only
    rw [← wC_smul, g5, ← wC_mul, mul_inv_cancel, wC_one]
  exact cell_uni hZ hSc (hN hzN) hzS

end Vc

end EVEN

end

section

namespace EVEN

open Topology Filter

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FIVEFLIPS PERC

open TUBE (Vx Over WallF WallC)

open SOLM (IsSolm)

open FUSSLINK (em pcs pchi Comps)

open EVENBOX (Nn)

attribute [local instance] FUSSLINK.setFin

/-- **E5, THE ASSEMBLY**: the flat map, the cells, the link of `v_i`, the normal form at `v_i` and "each cell has a vertex" give the labels -/
theorem labels_closes (h0 : UNIT_QMAP) (h1 : UNIT_CELLS) (h2 : LINKM.UNIT_LINKM) (h3 : UNIT_NFV) (h4 : UNIT_HASV) : UNIT_LABELS := by
  intro B W _ _ M _ _ cs hM χ m hm he st hst hB IH Q hQ hC hN hK hO
  obtain ⟨hrot, hL⟩ := h2 B W M cs hM χ m hm st hst
  refine labels_of_loc hM χ hm hst he (loc_all hM χ hm hst he hQ hrot fun i => ?_) (chf hM χ hm hst he) (h4 B W M cs hM χ m hm he st hst hB Q hQ hC hN)
  obtain ⟨r, P, hP⟩ := FUSSLINK.comps_exist M {i}
  have irr : ∀ c, F16.IsIrreducible (F13.restrictMatrix M (P c)) := hP.irr
  choose s' hs using fun c => (st_ex (irr c) (pchi χ (P c))).exists
  obtain ⟨κ, τ, -, hCL, hFA, hWA⟩ := hL i r P hP s' hs
  choose Qc hQc using fun c => h0 (P c) (F13.parabolic cs (P c)) _ (pcs cs (P c)) (irr c) (pchi χ (P c)) m hm he
  have hcc := fun c => h1 (P c) (F13.parabolic cs (P c)) _ (pcs cs (P c)) (irr c) (pchi χ (P c)) m hm he (Qc c) (hQc c)
  have hcard : ∀ c, Fintype.card (P c) < Fintype.card B := fun c => by
    have h : ∃ x : B, x ∉ P c := ⟨i, i_not hP c⟩
    obtain ⟨x, hx⟩ := h
    exact Fintype.card_subtype_lt (p := fun j => j ∈ P c) hx
  have hfc : ∀ c, FACECELL (pcs cs (P c)) (pchi χ (P c)) (s' c) m (Qc c) := fun c =>
    IH (P c) (F13.parabolic cs (P c)) _ (pcs cs (P c)) (irr c) (hcard c) (pchi χ (P c)) (s' c) (hs c) (Qc c) (hQc c)
  have hne : ∀ c, Nonempty (P c) := fun c => (irr c).1
  choose cel e1 e2 e3 e4 e5 e6 using fun c => @fci (P c) (F13.parabolic cs (P c)) _ _ _ _ _ (pcs cs (P c)) (irr c) (pchi χ (P c)) m hm (s' c) (hs c) (Qc c) (hne c) he (hQc c) (hcc c).1 (hfc c)
  have E : CELc cs χ m P s' Qc cel := ⟨irr, hs, e1, e2, e3, e4, e5, e6⟩
  obtain ⟨s0, Θ, hs0, hz1, hΘ1, hq, hrg, heq, hch⟩ := h3 B W M cs hM χ m hm he hB Q hQ i r P hP Qc hQc
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 Θ.open_target (1, 0) (by rw [← hΘ1]; exact Θ.map_source hz1)
  have V : VD cs χ m Q i P Qc Θ δ (((s0 : ℂ) * fz χ m (χ.colour i)) • cv (TWM.fundW M i)) := ⟨hQ, hC, hP, hQc, fun c => (hcc c).1, hδ, hb, hz1, hΘ1, hq, hrg⟩
  obtain ⟨f1, f2, f3⟩ := hFA 1
  refine loc_vi hM hm hst he V E ⟨s0, hs0, by rw [r1_vt, smul_smul]⟩ f1 (fun F hF A' b b' q' hw hne => ?_)
    (chm_vi hM hm hst he V E hK.1 hs0 rfl heq hch f1 hCL.2 fun w u hw hu => (f3 w u hw hu).1)
  obtain ⟨c, G, v, v', g1, g2, g3, -, -⟩ := (hWA 1 F hF).2 A' b b' q' hw hne
  exact ⟨c, G, v, v', _, g1, g2, g3⟩

end EVEN

end
