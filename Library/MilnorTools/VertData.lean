/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.SumNonposZero

@[expose] public section

/-!
# The coordinates and the charts of the tropical space in finite type

HAND PROOF. The space `X` has one coordinate vector for each seed `s`; two seeds are related by the
piecewise linear mutation map. `σ^s` is the cone where all coordinates at `s` are `≥ 0`, and `Σ` is
the set of the faces of these cones. Let the exchange graph have the matrix of a finite irreducible
Coxeter group at some vertex. By an earlier theorem `X` is then the space of the cluster fan, the
vertices `s` have lists of clusters, and the coordinates at `s` are the coefficients on the cluster
(`good_ex`, `vert_data`).

T3: there are finitely many lists of clusters, and the matrix and the coordinate change of a word of
mutations are those of a list and a permutation of it. So there are finitely many pairs of a matrix
and a coordinate change (`t3`).

T4: each point `(x, y)` of the space `𝒮` is in one set `F(σ^s, τ)`, and `σ^s` and `τ` are unique. In
coordinates: `y_i ≥ 0` for all `i`, `x_i > 0` where `y_i = 0`, and `τ` is the face where these
coordinates are `0`. For the uniqueness let two clusters `c` and `d` describe the same point. They
share the face of `y`. Move `x` by a large multiple of that face. Then all its coordinates for `c`
become positive and it is in the cone of `d`; so each member of `c` is in `d` (`cell_sub`).

T5: if `σ^s = σ^t`, the two clusters are equal as sets, so the coordinates agree up to a permutation
(`t5`). T6: a walk of mutations from `t` can be copied from `t'` if the matrices agree. The mutation
map is injective, so the coordinates agree at the start exactly when they agree at the end (`walk`).
Go to the seed `s` where the cone is given, use T5 there, and test with the points that have one
coordinate `1` to see that the two bijections are equal (`t6`). T7 is a rearrangement of an earlier
theorem on the charts of `𝒮` (`t7`).

FIDELITY. This is a support file for statements on the space of a cluster atlas. T4 corresponds to
Section 8.1 and Lemma 8.2 (i) of Bridgeland and Ruddat, for exchange graphs of simply laced finite
type only, and with the description of the cells in coordinates and their uniqueness as extra
clauses. The file states no result of the folder `MilnorFibres/`.
-/

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

section

namespace TROPICAL

open Topology Filter

open CLCHART (TropAtlas)

open BRCHART STABZ

section Source

variable (A : TropAtlas)

/-- **T4, the unique cell** (Bridgeland and Ruddat, Section 8.1 and Lemma 8.2 (i)). (a) Each point `p = (x, y)` of `𝒮` is in a set `F(σ^s, τ)` with a cone `τ ⊆ σ^s` of the fan `Σ`.
(b) `F(σ^s, τ)` in coordinates, for `τ ⊆ σ^s` in `Σ` and any `p = (x, y)` in `X × X`: all `y_i ≥ 0` at `s`, `x_i > 0` where `y_i = 0`, and `τ` is the face of `σ^s` on which these coordinates are 0.
(c) The cones `σ^s` and `τ` are unique. -/
def T4 : Prop :=
  (∀ p ∈ A.S, ∃ s, ∃ τ ∈ Sig A, τ ⊆ sig A s ∧ p ∈ Fcell A (sig A s) τ) ∧
  (∀ (p : A.X × A.X) (s : A.V), ∀ τ ∈ Sig A, τ ⊆ sig A s →
    (p ∈ Fcell A (sig A s) τ ↔ (∀ i, 0 ≤ p.2.1 s i ∧ (p.2.1 s i = 0 → 0 < p.1.1 s i)) ∧ τ = {x | x ∈ sig A s ∧ ∀ i, p.2.1 s i = 0 → x.1 s i = 0})) ∧
  ∀ (p : A.X × A.X) (s s' : A.V), ∀ τ ∈ Sig A, ∀ τ' ∈ Sig A, τ ⊆ sig A s → τ' ⊆ sig A s' → p ∈ Fcell A (sig A s) τ → p ∈ Fcell A (sig A s') τ' → sig A s = sig A s' ∧ τ = τ'

/-- **T5**: two vertices with the same maximal cone have the same coordinates on all of `X`, up to a bijection of the names. -/
def T5 : Prop := ∀ s t : A.V, sig A s = sig A t → ∃ π : A.I s ≃ A.I t, ∀ (x : A.X) (i : A.I s), x.1 t (π i) = x.1 s i

/-- **T6**: let the matrices at `t` and `t'` agree by the bijection `o`, and let the coordinates agree by `o` on ONE maximal cone `σ^s`. Then the coordinates agree by `o` on all of `X`. -/
def T6 : Prop := ∀ (s t t' : A.V) (o : A.I t ≃ A.I t'), (∀ i j, A.v t i j = A.v t' (o i) (o j)) → (∀ x ∈ sig A s, ∀ i, x.1 t i = x.1 t' (o i)) → ∀ (x : A.X) (i : A.I t), x.1 t i = x.1 t' (o i)

/-- **T7, the charts of `𝒮`**: `μ_σ(a, s)` is unique; for a cone `τ ⊆ σ^s` of `Σ` the set `U(σ^s, τ)` is open and lies in `𝒮`; `ϖ(σ^s, τ)` exists and is unique on it, it is `μ ∘ φ_S(a)` on `U(σ^s, τ) ∩ (X × σ^a)` for each `a` with `τ ⊆ σ^a`,
and with each numbering of `I(s)` it is a chart (an open partial homeomorphism of `𝒮`) on ALL of `U(σ^s, τ)`. -/
def T7 (B : Type) : Prop :=
  (∀ a s : A.V, ∃! μ, IsMu A (sig A s) a s μ) ∧
  ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s →
    IsOpen (U A (sig A s) τ) ∧ U A (sig A s) τ ⊆ A.S ∧
    (∀ w w', IsVarpi A s τ w → IsVarpi A s τ w' → Set.EqOn w w' (U A (sig A s) τ)) ∧
    ∃ w, IsVarpi A s τ w ∧
      (∀ a : A.V, τ ⊆ sig A a → ∀ μ, IsMu A (sig A s) a s μ → ∀ p ∈ U A (sig A s) τ, p.2 ∈ sig A a → w p = muC μ (phS A a p)) ∧
      Nonempty (B ≃ A.I s) ∧ ∀ o : B ≃ A.I s, ∃ e : OpenPartialHomeomorph A.S (B → ℂ), IsChart A e ∧ e.source = {p | p.1 ∈ U A (sig A s) τ} ∧ ∀ p ∈ e.source, ∀ i, e p i = w p.1 (o i)

end Source

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

/-- **T3, finitely many seeds**: from the matrix `v₀` the words of mutations reach finitely many pairs (matrix, coordinate change); so there are finitely many coordinate changes. -/
def T3 {B : Type} [DecidableEq B] (v₀ : Matrix B B ℝ) : Prop :=
  {φ | ∃ v, Reach v₀ v φ}.Finite ∧ {p : Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) | Reach v₀ p.1 p.2}.Finite

def UNIT_TROPICAL_ADE : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M → (∀ i j, i ≠ j → M i j = 2 ∨ M i j = 3) →
    ∀ [Quiver.{0} B] [∀ i j : B, Fintype (i ⟶ j)], VIII10C.IsOrient M →
      T3 (fun i j => (VIII10C.quivM B i j : ℝ)) ∧ ∀ (A : TropAtlas) (s₀ : A.V) (e₀ : B ≃ A.I s₀), (∀ i j, A.v s₀ (e₀ i) (e₀ j) = VIII10C.quivM B i j) → T4 A ∧ T5 A ∧ T6 A ∧ T7 A B

end TROPICAL

end

section

namespace TROPICAL

open Topology Filter

open CLCHART (TropAtlas mutM mutT mutM_congr mutT_congr mutT_mutT Reach reach_vertex vertex_reach)

open BRCHART STABZ

theorem mutT_inj {I : Type} [DecidableEq I] (v : Matrix I I ℝ) (k : I) : Function.Injective (mutT v k) := fun w w' h => by
  rw [← mutT_mutT v k w, h, mutT_mutT]

/-- **the parallel walk**: a walk from `t` to `s` is copied from `t'`, if the matrices at `t`, `t'` agree by `o`. The matrices at the two ends agree by a bijection `o'`, and for each point the coordinates agree at the start if and only if they agree at the end. -/
theorem walk (A : TropAtlas) {t t' : A.V} (o : A.I t ≃ A.I t') (h : ∀ i j, A.v t i j = A.v t' (o i) (o j)) (s : A.V) :
    ∃ (s' : A.V) (o' : A.I s ≃ A.I s'), (∀ i j, A.v s i j = A.v s' (o' i) (o' j)) ∧ ∀ x : A.X, (∀ i, x.1 t i = x.1 t' (o i)) ↔ ∀ i, x.1 s i = x.1 s' (o' i) := by
  induction A.conn t s with
  | refl => exact ⟨t', o, h, fun x => Iff.rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨k, rfl⟩ := hbc
    obtain ⟨b', o', h1, h2⟩ := ih
    let _ := A.dec
    refine ⟨A.tgt b' (o' k), ((A.ρ b k).symm.trans o').trans (A.ρ b' (o' k)), fun i j => ?_, fun x => (h2 x).trans ?_⟩
    · obtain ⟨i, rfl⟩ := (A.ρ b k).surjective i
      obtain ⟨j, rfl⟩ := (A.ρ b k).surjective j
      show _ = A.v _ (A.ρ b' (o' k) (o' ((A.ρ b k).symm (A.ρ b k i)))) (A.ρ b' (o' k) (o' ((A.ρ b k).symm (A.ρ b k j))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, A.mut_v, A.mut_v]
      exact (mutM_congr o' (fun i j => (h1 i j).symm) k i j).symm
    · have e1 : ∀ i, x.1 (A.tgt b k) (A.ρ b k i) = mutT (A.v b) k (x.1 b) i := fun i => by rw [x.2 b (A.tgt b k), A.mut_φ]
      have e2 : ∀ i, x.1 (A.tgt b' (o' k)) (A.ρ b' (o' k) (o' i)) = mutT (A.v b) k (fun i => x.1 b' (o' i)) i := fun i => by
        rw [x.2 b' (A.tgt b' (o' k)), A.mut_φ]
        exact mutT_congr o' (fun i j => (h1 i j).symm) k (fun _ => rfl) i
      constructor
      · intro h3 i
        obtain ⟨i, rfl⟩ := (A.ρ b k).surjective i
        show _ = x.1 _ (A.ρ b' (o' k) (o' ((A.ρ b k).symm (A.ρ b k i))))
        rw [Equiv.symm_apply_apply, e1, e2, show x.1 b = fun i => x.1 b' (o' i) from funext h3]
      · intro h3
        refine congrFun (mutT_inj (A.v b) k (funext fun i => ?_))
        have h4 := h3 (A.ρ b k i)
        have h5 : x.1 (A.tgt b k) (A.ρ b k i) = x.1 (A.tgt b' (o' k)) (A.ρ b' (o' k) (o' ((A.ρ b k).symm (A.ρ b k i)))) := h4
        rw [Equiv.symm_apply_apply, e1, e2] at h5
        exact h5

end TROPICAL

end

section

namespace TROPICAL

open Topology Filter

open BRCHART STABZ

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FANCHAR (Lists mem_ap)

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)

variable {A : TropAtlas} {T : TT χ ≃ₜ A.X} (hM : IsIrreducible M)

include hM in
/-- an exchange graph with the matrix `v0 χ` at some vertex: its vertices are the clusters -/
theorem good_ex (A : TropAtlas) {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = v0 χ i j) : ∃ T : TT χ ≃ₜ A.X, JOIN68.IsTheta cs χ A s₀ e₀ T ∧ Good cs χ T := by
  have h := JOIN68.viii_10_5 cs hM χ
  obtain ⟨⟨k, hk⟩, h1⟩ := h
  obtain ⟨⟨P, hP, -⟩, h2⟩ := h1 k hk
  obtain ⟨⟨T, hT, -⟩, -⟩ := (h2 P hP).2 A s₀ e₀ he
  exact ⟨T, hT, good_of cs χ T hM he hT⟩

/-- the labels of a list are in `aPos` -/
theorem im_pos {c : B → B →₀ ℝ} (hc : Lists χ c) : ∀ y ∈ Finset.univ.image c, y ∈ aPos cs := fun y hy => by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy; exact mem_ap cs χ hc j

include hM in
/-- the maximal cones are inclusion-maximal: if `σ^s ⊆ σ^t`, the two lists have the same set -/
theorem sig_sub {s t : A.V} {o : B ≃ A.I s} {p : B ≃ A.I t} {c d : B → B →₀ ℝ} (hc : Vx cs χ T s o c) (hd : Vx cs χ T t p d) (h : sig A s ⊆ sig A t) :
    Finset.univ.image c = Finset.univ.image d := by
  rw [sig_eq cs χ hM hc, sig_eq cs χ hM hd] at h
  refine Finset.eq_of_subset_of_card_le (Fc_sub cs χ (im_pos cs χ hc.1) h) ?_
  rw [Finset.card_image_of_injective _ hc.1.1, Finset.card_image_of_injective _ hd.1.1]

include hM in
/-- T5 from an inclusion of the cones -/
theorem t5_sub (hG : Good cs χ T) {s t : A.V} (h : sig A s ⊆ sig A t) : ∃ π : A.I s ≃ A.I t, ∀ (x : A.X) (i : A.I s), x.1 t (π i) = x.1 s i := by
  obtain ⟨o⟩ := hG.num s
  obtain ⟨p⟩ := hG.num t
  obtain ⟨c, hc⟩ := hG.list s o
  obtain ⟨d, hd⟩ := hG.list t p
  obtain ⟨e, he⟩ := L73W.same_image_perm hc.1.1 (sig_sub cs χ hM hc hd h)
  obtain rfl : c = d ∘ e := funext he
  refine ⟨(o.symm.trans e).trans p, fun x i => ?_⟩
  obtain ⟨φ, rfl⟩ := T.surjective x
  obtain ⟨i, rfl⟩ := o.surjective i
  show (T φ).1 t (p (e (o.symm (o i)))) = _
  rw [o.symm_apply_apply, hd.2, hc.2, q_perm cs χ hM hd.1]

theorem t5 (hG : Good cs χ T) (hM : IsIrreducible M) : T5 A := fun _ _ h => t5_sub cs χ hM hG h.subset

include hM in
theorem t6 (hG : Good cs χ T) : T6 A := by
  intro s t t' o hv h
  obtain ⟨s', o', -, h2⟩ := walk A o hv s
  have h3 : ∀ x ∈ sig A s, ∀ i, x.1 s i = x.1 s' (o' i) := fun x hx => (h2 x).1 (h x hx)
  obtain ⟨π, hπ⟩ := t5_sub cs χ hM hG (s := s) (t := s') fun x hx i => by
    obtain ⟨i, rfl⟩ := o'.surjective i
    rw [← h3 x hx]; exact hx i
  have h4 : ∀ i, π i = o' i := fun i => by
    let _ := A.dec s
    obtain ⟨x, hx⟩ := (unitProof_CLSPACE.2.1 A s).surjective (Pi.single i (1 : ℝ))
    have hx' : x.1 s = Pi.single i 1 := hx
    have hs : x ∈ sig A s := fun j => by
      rw [hx']; by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne hj]
    have h5 := h3 x hs (π.symm (o' i))
    by_contra hne
    have h6 : x.1 s' (π (π.symm (o' i))) = 1 := by rw [π.apply_symm_apply, ← h3 x hs i, hx', Pi.single_eq_same]
    rw [hπ, hx', Pi.single_eq_of_ne fun h7 => hne (π.symm_apply_eq.1 h7).symm] at h6
    exact zero_ne_one h6
  exact fun x => (h2 x).2 fun i => by rw [← h4, hπ]

include hM in
/-- the relative interior of the cone of `F`: the points with support `F` -/
theorem rint_iff (hG : Good cs χ T) {F : Finset (B →₀ ℝ)} {d : B → B →₀ ℝ} (hd : Lists χ d) (hF : Has d F) {φ : TT χ} : T φ ∈ rint A (Fc cs χ T F) ↔ ∀ b : Lbl cs, φ.1 b ≠ 0 ↔ b.1 ∈ F := by
  have hS : Fc cs χ T F ∈ Sig A := (Sig_iff cs χ hM hG _).2 ⟨_, d, hd, hF, rfl⟩
  constructor
  · intro h b
    exact ⟨fun hb => (mem_Fc cs χ).1 h.1 b hb, fun hb => (star_iff cs χ hM hG hd hF).1 ⟨_, hS, subset_rfl, h⟩ b hb⟩
  · intro h
    refine ⟨(mem_Fc cs χ).2 fun b hb => (h b).1 hb, fun τ' h1 h2 h3 => ?_⟩
    obtain ⟨F', d', hd', hF', rfl⟩ := (Sig_iff cs χ hM hG _).1 h1
    exact h2.2 (Fc_mono cs χ fun y hy => (mem_Fc cs χ).1 h3 ⟨y, has_pos cs χ hd hF y hy⟩ ((h ⟨y, has_pos cs χ hd hF y hy⟩).2 hy))

include hM in
/-- the set `F(σ^s, τ)` in the labels -/
theorem cell_iff (hG : Good cs χ T) {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) {F : Finset (B →₀ ℝ)} (hF : Has c F) (φ ψ : TT χ) :
    (T φ, T ψ) ∈ Fcell A (sig A s) (Fc cs χ T F) ↔ (∀ i, c i ∉ F → 0 < q χ c φ.1 i) ∧ ∀ b : Lbl cs, ψ.1 b ≠ 0 ↔ b.1 ∈ F :=
  and_congr (int_iff cs χ hM hG h hF φ) (rint_iff cs χ hM hG h.1 hF)

include hM in
/-- the face of `σ^s` where the coordinates in a set `Z` of positions are 0 -/
theorem face_eq {s : A.V} {o : B ≃ A.I s} {c : B → B →₀ ℝ} (h : Vx cs χ T s o c) (F : Finset (B →₀ ℝ)) (hF : Has c F) : Fc cs χ T F = {x | x ∈ sig A s ∧ ∀ i, c i ∉ F → x.1 s (o i) = 0} := by
  ext x; obtain ⟨φ, rfl⟩ := T.surjective x
  have hs := (Fc_sig cs χ hM h (has_pos cs χ h.1 hF)).2 hF
  constructor
  · intro h1
    refine ⟨hs h1, fun i hi => ?_⟩
    rw [h.2, q_own cs χ hM h.1 ((mem_sig cs χ hM h).1 (hs h1))]
    by_contra h2; exact hi ((mem_Fc cs χ).1 h1 _ h2)
  · rintro ⟨h1, h2⟩
    have h3 := (mem_sig cs χ hM h).1 h1
    refine (mem_Fc cs χ).2 fun b hb => ?_
    obtain ⟨j, hj⟩ := h3.2 b hb
    by_contra h4
    have h5 := h2 j (by rw [hj]; exact h4)
    rw [h.2, q_own cs χ hM h.1 h3] at h5
    obtain rfl : lab h.1 j = b := Subtype.ext hj
    exact hb h5

include hM in
/-- the cone `σ^s` of a cell is unique: `c ⊆ d` for the two lists -/
theorem cell_sub (hG : Good cs χ T) {s s' : A.V} {o : B ≃ A.I s} {o' : B ≃ A.I s'} {c d : B → B →₀ ℝ} (hc : Vx cs χ T s o c) (hd : Vx cs χ T s' o' d) {F : Finset (B →₀ ℝ)} (hF : Has c F) (hF' : Has d F) {φ : TT χ}
    (h1 : ∀ i, c i ∉ F → 0 < q χ c φ.1 i) (h2 : ∀ i, d i ∉ F → 0 < q χ d φ.1 i) : sig A s ⊆ sig A s' := by
  classical
  let y : B → ℝ := fun j => if d j ∈ F then 0 else q χ d φ.1 j
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ i, 0 < (Gm cs χ c d).mulVec y i + N := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun i => -(Gm cs χ c d).mulVec y i).bddAbove
    exact ⟨max 0 m + 1, by positivity, fun i => by have h3 : -(Gm cs χ c d).mulVec y i ≤ m := hm ⟨i, rfl⟩; have := le_max_right 0 m; linarith⟩
  obtain ⟨φ', hφ'⟩ := pt_ex cs χ hM hd.1 fun j => if d j ∈ F then N else q χ d φ.1 j
  have h3 : φ'.1 ∈ TTD χ d := cone_of_nonneg cs χ hM hd.1 fun j => by
    rw [hφ']; show 0 ≤ if d j ∈ F then N else q χ d φ.1 j
    split_ifs with hj
    · exact hN0
    · exact (h2 j hj).le
  have h4 : ∀ i, c i ∉ F → q χ c φ'.1 i = q χ c φ.1 i := off_eq cs χ hM hd.1 hF' (fun j hj => by rw [hφ']; exact ite_eq_right hj) hc.1 hF
  have h5 : ∀ i, 0 < q χ c φ'.1 i := fun i => by
    by_cases hi : c i ∈ F
    · obtain ⟨k, hk⟩ := hF' _ hi
      have e1 : q χ c φ'.1 i = (Gm cs χ c d).mulVec y i + N := by
        rw [q_TTD cs χ hd.1 h3.2 χ c, show (fun j => φ'.1 (lab hd.1 j)) = fun j => if d j ∈ F then N else q χ d φ.1 j from (q_own cs χ hM hd.1 h3).symm.trans hφ', ← sub_eq_iff_eq_add']
        show ∑ j, Gm cs χ c d i j * (if d j ∈ F then N else q χ d φ.1 j) - ∑ j, Gm cs χ c d i j * (if d j ∈ F then 0 else q χ d φ.1 j) = N
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · have : Gm cs χ c d i k = 1 := by
            show col cs χ c (d k) i = 1
            rw [hk, col_self cs χ hM hc.1, ite_eq_left rfl]
          rw [this, hk, ite_eq_left hi, ite_eq_left hi]; ring
        · intro j _ hj
          by_cases hjF : d j ∈ F
          · obtain ⟨l, hl⟩ := hF _ hjF
            have : Gm cs χ c d i j = 0 := by
              show col cs χ c (d j) i = 0
              rw [← hl, col_self cs χ hM hc.1, ite_eq_right]
              rintro rfl; exact hj (hd.1.1 (hl.symm.trans hk.symm))
            rw [this]; ring
          · rw [ite_eq_right hjF, ite_eq_right hjF, sub_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [e1]; exact hN i
    · rw [h4 i hi]; exact h1 i hi
  have h6 : φ'.1 ∈ TTD χ c := cone_of_nonneg cs χ hM hc.1 fun i => (h5 i).le
  rw [sig_eq cs χ hM hc, sig_eq cs χ hM hd]
  refine Fc_mono cs χ fun z hz => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  have h7 := h5 i
  rw [q_own cs χ hM hc.1 h6] at h7
  obtain ⟨j, hj⟩ := h3.2 (lab hc.1 i) h7.ne'
  exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩

include hM in
theorem t4 (hG : Good cs χ T) : T4 A := by
  classical
  have hU : ∀ τ ∈ Sig A, ∀ s : A.V, τ ⊆ sig A s → ∃ (o : B ≃ A.I s) (c : B → B →₀ ℝ) (_ : Vx cs χ T s o c) (F : Finset (B →₀ ℝ)), Has c F ∧ τ = Fc cs χ T F := fun τ hτ s hs => by
    obtain ⟨F, d0, hd0, hF0, rfl⟩ := (Sig_iff cs χ hM hG _).1 hτ
    obtain ⟨o⟩ := hG.num s
    obtain ⟨c, hc⟩ := hG.list s o
    exact ⟨o, c, hc, F, (Fc_sig cs χ hM hc (has_pos cs χ hd0 hF0)).1 hs, rfl⟩
  have hb : ∀ (p : A.X × A.X) (s : A.V), ∀ τ ∈ Sig A, τ ⊆ sig A s →
      (p ∈ Fcell A (sig A s) τ ↔ (∀ i, 0 ≤ p.2.1 s i ∧ (p.2.1 s i = 0 → 0 < p.1.1 s i)) ∧ τ = {x | x ∈ sig A s ∧ ∀ i, p.2.1 s i = 0 → x.1 s i = 0}) := by
    rintro ⟨x, y⟩ s τ hτ hs
    obtain ⟨φ, rfl⟩ := T.surjective x
    obtain ⟨ψ, rfl⟩ := T.surjective y
    obtain ⟨o, c, hc, F, hF, rfl⟩ := hU τ hτ s hs
    rw [cell_iff cs χ hM hG hc hF]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ψ.1 ∈ TTD χ c := ⟨ψ.2, fun b hb => hF _ ((h2 b).1 hb)⟩
      have h4 : ∀ i, (T ψ).1 s (o i) = ψ.1 (lab hc.1 i) := fun i => by rw [hc.2, q_own cs χ hM hc.1 h3]
      have h5 : ∀ i, (T ψ).1 s (o i) = 0 ↔ c i ∉ F := fun i => by rw [h4]; exact not_iff_not.1 ((h2 (lab hc.1 i)).trans not_not.symm)
      refine ⟨fun j => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := o.surjective j
        exact ⟨(h4 i).symm ▸ ψ.2.1 _, fun h => by show 0 < (T φ).1 s (o i); rw [hc.2]; exact h1 i ((h5 i).1 h)⟩
      · rw [face_eq cs χ hM hc F hF]
        ext x
        refine and_congr_right fun _ => ⟨fun h j hj => ?_, fun h i hi => h _ ((h5 i).2 hi)⟩
        obtain ⟨i, rfl⟩ := o.surjective j
        exact h i ((h5 i).1 hj)
    · rintro ⟨h1, h2⟩
      have h3 : ψ.1 ∈ TTD χ c := (mem_sig cs χ hM hc).1 fun j => (h1 j).1
      have h4 : ∀ i, (T ψ).1 s (o i) = ψ.1 (lab hc.1 i) := fun i => by rw [hc.2, q_own cs χ hM hc.1 h3]
      have h5 : ∀ i, c i ∈ F ↔ (T ψ).1 s (o i) ≠ 0 := fun i => by
        have e1 : ∀ k, (T (sg cs χ hc.1 i)).1 s (o k) = if i = k then 1 else 0 := fun k => by
          rw [hc.2, q_own cs χ hM hc.1 (sg_TTD cs χ hc.1 i)]; exact sg_lab cs χ hc.1 i k
        have e2 : T (sg cs χ hc.1 i) ∈ Fc cs χ T F ↔ c i ∈ F := by
          rw [mem_Fc]
          refine ⟨fun h => h (lab hc.1 i) (by rw [sg_lab, ite_eq_left rfl]; exact one_ne_zero), fun h b hb => ?_⟩
          have : b = lab hc.1 i := by by_contra h2; exact hb (Pi.single_eq_of_ne h2 _)
          rw [this]; exact h
        rw [← e2, h2]
        constructor
        · rintro ⟨-, h⟩ h0
          have := h _ h0
          rw [e1, ite_eq_left rfl] at this
          exact one_ne_zero this
        · refine fun h => ⟨(mem_sig cs χ hM hc).2 (sg_TTD cs χ hc.1 i), fun j hj => ?_⟩
          obtain ⟨k, rfl⟩ := o.surjective j
          rw [e1, ite_eq_right]
          rintro rfl; exact h hj
      refine ⟨fun i hi => ?_, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
      · have := (h1 (o i)).2 (by by_contra h; exact hi ((h5 i).2 h))
        rw [← hc.2]; exact this
      · obtain ⟨j, hj⟩ := h3.2 b hb
        obtain rfl : lab hc.1 j = b := Subtype.ext hj
        exact (h5 j).2 (by rw [h4]; exact hb)
      · obtain ⟨j, hj⟩ := hF _ hb
        obtain rfl : lab hc.1 j = b := Subtype.ext hj
        rw [← h4]; exact (h5 j).1 hb
  refine ⟨?_, hb, ?_⟩
  · rintro ⟨x, y⟩ ⟨a, ha⟩
    obtain ⟨φ, rfl⟩ := T.surjective x
    obtain ⟨ψ, rfl⟩ := T.surjective y
    obtain ⟨o⟩ := hG.num a
    obtain ⟨c, hc⟩ := hG.list a o
    have h1 : ∀ i, 0 < (T ψ).1 a i ∨ (T ψ).1 a i = 0 ∧ 0 < (T φ).1 a i := fun i => (mem_Hhalf _ _).1 (ha i)
    have h3 : ψ.1 ∈ TTD χ c := (mem_sig cs χ hM hc).1 fun i => (h1 i).elim le_of_lt fun h => h.1.ge
    have hF := has_supp cs h3.2
    refine ⟨a, _, (Sig_iff cs χ hM hG _).2 ⟨supp cs ψ.1, c, hc.1, hF, rfl⟩, (Fc_sig cs χ hM hc (has_pos cs χ hc.1 hF)).2 hF, (cell_iff cs χ hM hG hc hF φ ψ).2 ⟨fun i hi => ?_, fun b => ?_⟩⟩
    · have h4 : (T ψ).1 a (o i) = 0 := by
        rw [hc.2, q_own cs χ hM hc.1 h3]
        by_contra h; exact hi ((mem_supp cs).2 ⟨_, h, rfl⟩)
      rw [← hc.2]
      exact ((h1 (o i)).resolve_left (by rw [h4]; exact lt_irrefl _)).2
    · rw [mem_supp]
      exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨b', h, e⟩ => by rwa [← Subtype.ext e]⟩
  · rintro ⟨x, y⟩ s s' τ hτ τ' hτ' hs hs' h h'
    obtain ⟨φ, rfl⟩ := T.surjective x
    obtain ⟨ψ, rfl⟩ := T.surjective y
    obtain ⟨o, c, hc, F, hF, rfl⟩ := hU τ hτ s hs
    obtain ⟨o', d, hd, F', hF', rfl⟩ := hU τ' hτ' s' hs'
    obtain ⟨h1, h2⟩ := (cell_iff cs χ hM hG hc hF φ ψ).1 h
    obtain ⟨h1', h2'⟩ := (cell_iff cs χ hM hG hd hF' φ ψ).1 h'
    obtain rfl : F = F' := by
      ext z
      exact ⟨fun hz => (h2' ⟨z, has_pos cs χ hc.1 hF z hz⟩).1 ((h2 ⟨z, has_pos cs χ hc.1 hF z hz⟩).2 hz), fun hz => (h2 ⟨z, has_pos cs χ hd.1 hF' z hz⟩).1 ((h2' ⟨z, has_pos cs χ hd.1 hF' z hz⟩).2 hz)⟩
    exact ⟨(cell_sub cs χ hM hG hc hd hF hF' h1 h1').antisymm (cell_sub cs χ hM hG hd hc hF' hF h1' h1), rfl⟩

include hM in
/-- the matrix and the chart at a vertex, with a numbering `f`, are those of a list of a cluster and a permutation of it. The first part of the proof is that of `BRCHART.good_of`. -/
theorem vert_data {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = v0 χ i j) (hT : JOIN68.IsTheta cs χ A s₀ e₀ T) (s : A.V) (f : B ≃ A.I s) :
    ∃ (a : B → B →₀ ℝ) (e : B ≃ B), Lists χ a ∧ Vx cs χ T s f (a ∘ e) ∧ ∀ i j, A.v s (f i) (f j) = L73W.clExch cs χ a (e j) (e i) := by
  obtain ⟨v, g, p, hr, h1, h2⟩ := vertex_reach A e₀ he s
  obtain ⟨a, ha, hv, h3⟩ := reach_list cs χ hM hr
  have key : ∀ (φ : TT χ) (i : B), (T φ).1 s (p i) = q χ a φ.1 i := fun φ i => by
    obtain ⟨d, hd, h1⟩ := TT_list cs χ φ.2
    have h4 : (fun i => (T φ).1 s₀ (e₀ i)) = q χ O φ.1 := funext fun i => hT _ ((isG_GG cs χ hM (lists_O cs χ)).2 rfl) φ i
    have h5 := congrFun (h3 _ (trop_ofF cs χ hd h1)) i
    rw [Q_ofF, Q_ofF] at h5
    rw [(T φ).2 s₀ s, h2, h4]
    exact h5
  refine ⟨a, f.trans p.symm, ha, ⟨lists_perm cs χ ha _, fun φ i => ?_⟩, fun i j => ?_⟩
  · rw [q_perm cs χ hM ha, ← key]; simp
  · rw [← hv, ← h1]; simp

/-- there are finitely many lists of clusters -/
theorem lists_fin : Finite {c : B → B →₀ ℝ // Lists χ c} := by
  refine Finite.of_injective (β := B → Lbl cs) (fun c i => lab c.2 i) fun c d h => Subtype.ext (funext fun i => ?_)
  exact congrArg Subtype.val (congrFun h i)

include hM in
/-- T3 for the matrix `u` of any vertex `s₀` of an exchange graph that has the matrix `v0 χ` at some vertex `s₁` -/
theorem t3 (A : TropAtlas) {s₀ s₁ : A.V} {e₀ : B ≃ A.I s₀} {e₁ : B ≃ A.I s₁} {u : Matrix B B ℝ} (h₀ : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = u i j) (h₁ : ∀ i j, A.v s₁ (e₁ i) (e₁ j) = v0 χ i j) : T3 u := by
  classical
  obtain ⟨T, hT, hG⟩ := good_ex cs χ hM A h₁
  have hfin := lists_fin cs χ
  have hsur : ∀ w : B → ℝ, ∃ φ : TT χ, ∀ i, (T φ).1 s₀ (e₀ i) = w i := fun w => by
    obtain ⟨x, hx⟩ := (unitProof_CLSPACE.2.1 A s₀).surjective fun j => w (e₀.symm j)
    obtain ⟨φ, rfl⟩ := T.surjective x
    exact ⟨φ, fun i => (congrFun hx (e₀ i)).trans (congrArg w (e₀.symm_apply_apply i))⟩
  choose P hP using hsur
  let R : {c : B → B →₀ ℝ // Lists χ c} × (B ≃ B) → Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) := fun z =>
    (fun i j => L73W.clExch cs χ z.1.1 (z.2 j) (z.2 i), fun w => q χ (z.1.1 ∘ z.2) (P w).1)
  have key : {p : Matrix B B ℝ × ((B → ℝ) → (B → ℝ)) | Reach u p.1 p.2}.Finite := by
    refine (Set.finite_range R).subset ?_
    rintro ⟨v, φ⟩ hr
    obtain ⟨s, f, h2, h3⟩ := reach_vertex A e₀ h₀ hr
    obtain ⟨a, e, ha, hV, h4⟩ := vert_data cs χ hM h₁ hT s f
    refine ⟨(⟨a, ha⟩, e), Prod.ext (funext fun i => funext fun j => ?_) (funext fun w => funext fun i => ?_)⟩
    · exact (h4 i j).symm.trans (h2 i j)
    · show q χ (a ∘ e) (P w).1 i = φ w i
      rw [← hV.2, (T (P w)).2 s₀ s, h3, show (fun i => (T (P w)).1 s₀ (e₀ i)) = w from funext (hP w)]
  refine ⟨(key.image Prod.snd).subset ?_, key⟩
  rintro φ ⟨v, hr⟩
  exact ⟨(v, φ), hr, rfl⟩

end TROPICAL

end

section

namespace TROPICAL

open Topology Filter

open BRCHART STABZ

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

theorem t7 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (A : TropAtlas) {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = v0 χ i j) : T7 A B := by
  obtain ⟨⟨h1, -, h2⟩, -, h3, -⟩ := unitProof_BRCHART B W M cs hM χ A s₀ e₀ he
  refine ⟨h1, fun τ hτ s hs => ?_⟩
  obtain ⟨a1, a2, ⟨w, hw⟩, a3⟩ := h2 τ hτ s hs
  obtain ⟨n, h4⟩ := h3 τ hτ s hs
  refine ⟨a1, a2, a3, w, hw, hw.2, n, fun o => ?_⟩
  obtain ⟨e, w', c1, c2, c3, c4⟩ := h4 o
  exact ⟨e, c1, c3, fun p hp i => (c4 p hp i).trans (congrFun (a3 w' w c2 hw (by rw [c3] at hp; exact hp)) (o i))⟩

/-- T4 to T7 for an exchange graph with the matrix `v0 χ` at some vertex -/
theorem t47 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs)
    (A : TropAtlas) {s₀ : A.V} {e₀ : B ≃ A.I s₀} (he : ∀ i j, A.v s₀ (e₀ i) (e₀ j) = v0 χ i j) : T4 A ∧ T5 A ∧ T6 A ∧ T7 A B := by
  obtain ⟨T, -, hG⟩ := good_ex cs χ hM A he
  exact ⟨t4 cs χ hM hG, t5 cs χ hG hM, t6 cs χ hM hG, t7 cs hM χ A he⟩

theorem unitProof_TROPICAL_ADE : UNIT_TROPICAL_ADE := by
  intro B W _ _ M _ _ cs hM hs _ _ hQ
  obtain ⟨χ⟩ := VIII10C.colouring cs
  refine ⟨?_, fun A s₀ e₀ he => ?_⟩
  · obtain ⟨A, s₀, e₀, he⟩ := unitProof_CLSPACE.1 B (Matrix.of fun i j => (VIII10C.quivM B i j : ℝ))
    obtain ⟨t, f, hf⟩ := VIII10C.orient_belongs cs hM hs hQ χ A s₀ e₀ he
    exact t3 cs χ hM A he hf
  · obtain ⟨t, f, hf⟩ := VIII10C.orient_belongs cs hM hs hQ χ A s₀ e₀ he
    exact t47 cs hM χ A hf

end TROPICAL

end
