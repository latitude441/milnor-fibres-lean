/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.Tilt
import Library.MilnorSteps.IsRootOf

/-!
# Appendix A.6: the local translations

PRINTED TEXT (the subsection "Symmetries of the flat structure"): "\emph{Translations.} Let $A_0$ be a face and $u\in\C^{A_0}$. On the open set of the $z$ with $\supp\psi(z)\supset A_0$ and $\psi_a+\Re u_a>0$ for $a\in A_0$ the formula $Q^A\mapsto Q^A+u$, $A\supset A_0$, defines in the same way a homeomorphism $\tau_u$ onto an open set. It keeps the mirrors, is affine in the flat functions and commutes with the elements of $W$ that fix $A_0$."

HAND PROOF. Let `U_u` be the set of the `z` with `ψ_a(z) > 0` and `ψ_a(z) + Re u_a > 0` for `a` in `A_0`, and put `u_v = 0` for the other vertices. It is open, as the `ψ_a` are continuous. If `A` is a facet at `z` in `U_u`, then `A_0 ⊂ A`, since `ψ(z)` is `0` outside `A`. The real parts of `Q^A(z) + u` are `ψ_a(z) + Re u_a ≥ 0`, so there is exactly one point `z'` of `St(A)` with `Q^A(z') = Q^A(z) + u`, because `Q^A` is a homeomorphism from `St(A)` onto `(ℝ_≥0 + iℝ)^A`.
`z'` does not depend on `A`: two facets at `z` are joined by a chain of changes of the chart at `z`. In a change at `a` we have `ψ_a(z) = 0`, so `a` is not in `A_0`, and `u_a = 0`. So `Q^A(z')_a = Q^A(z)_a`, and the same change is possible at `z'`. The new vertex `a*` is not in `A`, so `u_(a*) = 0`. The change is `Q_(a*) = -Q_a`, `Q_e ↦ Q_e + c_e Q_a`, so the difference of the coordinates of `z'` and `z` is `u` also in the new chart.
So `τ_u(z) = z'` is defined, and `ψ(z') = ψ(z) + Re u`. So `τ_u` maps `U_u` to `U_(-u)`, and `τ_(-u)` is the inverse. On each of the finitely many closed sets `St(A)` the map `τ_u` is continuous, so it is continuous on `U_u`.
Let `w` in `W` fix the vertices of `A_0`. As `Q^(wA)(w z)_(wa) = Q^A(z)_a` and `u_(wa) = u_a`, the points `w τ_u(z)` and `τ_u(w z)` have the same coordinates in `St(wA)`. Let `z` be on the mirror of the root `b`, with the reflection `w`. Then `w z = z`, so `w` fixes each vertex `v` with `ψ_v(z) ≠ 0`, in particular those of `A_0`. So `w τ_u(z) = τ_u(w z) = τ_u(z)`. The converse is the same for `τ_(-u)`.

FIDELITY. The space of the fan is `V × V`, `z = r + i j`. `Stc χ st m A` is `St(A)`, "`A` is at `z`" is `z ∈ Stc χ st m A`, `QU χ st m A z a` is `Q^A(z)_a`, `psiV` is `ψ`; `Wa cs w` is the action of `w` on the vertices and `FUSSRAY.wL cs w` its action on `V × V`; `OnM M b z` says that `z` is on the mirror of the root `b`. `u` is a function on all vertices that is `0` outside `A₀`. `Tr χ st m A₀ u` is the open set of the text. `A₀` is any finite set of vertices; if it is not a face, the set `Tr` is empty.
`translations`: `Tr A₀ u` is open, and there is a partial homeomorphism `τ` with the open source `Tr A₀ u` and the open target `Tr A₀ (-u)` (so the text's "onto an open set" is made explicit) such that for each `z` in the source: (1) `A₀ ⊂ A` for each facet `A` at `z`; (2) the facets at `τ z` are the facets at `z`, and `Q^A(τ z) = Q^A(z) + u` for each of them; (3) `τ z` is the only point with this formula for one facet at `z`; (4) `τ z` is on the mirror of `b` if and only if `z` is, for each root `b`; (5) for `w` in `W` that fixes each vertex of `A₀`, `w z` is in the source and `τ (w z) = w (τ z)`; (6) `τ` is affine in the flat functions: near `z`, in each star the coordinates `Q^A(τ z)` are the coordinates `Q^A(z)` plus the constant `u` (2); `EXTENDM.Aff` is the form of this in the library, from which `EXTENDM.aff_ch` gives the affine rule in flat charts. The proof does not use the shears. `W` finite and irreducible, `m ≥ 2`. No cited theorem.

Reader verdict:
- `MilnorFibres.Translations.translations`: WEAKER, Section A.6, translations: Domain, homeomorphism, formula, mirrors and W-part match (image set and uniqueness are extra); missing: "affine in the flat functions" as one affine map near a point; the theorem gives an affine map for each pair of facet charts only.
The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.Translations
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
local notation "V" => (B →₀ ℝ)
local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))
local notation "ρ" => F16.CoxeterSystem.geometricRepresentation
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- the points `z` with `ψ_a(z) > 0` and `ψ_a(z) + Re u_a > 0` for `a` in `A₀` -/
def Tr (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A₀ : Finset Cl) (u : Cl → ℂ) : Set (V × V) := {z | ∀ a ∈ A₀, 0 < psiV χ st m z a ∧ 0 < psiV χ st m z a + (u a).re}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem psi_off {A : Finset Cl} {z : V × V} (h : z ∈ Stc χ st m A) {v : Cl} (hv : v ∉ A) : psiV χ st m z v = 0 := by
  rw [Stc_eq hM χ hm2 hst] at h
  obtain ⟨A', h⟩ := h
  exact h.2.1 v hv

include hM hst hm2 in
theorem uniq {A : Finset Cl} {z z' : V × V} (h : z ∈ Stc χ st m A) (h' : z' ∈ Stc χ st m A) (e : ∀ a ∈ A, QU χ st m A z a = QU χ st m A z' a) : z = z' := by
  obtain ⟨p, -, -, p3⟩ := pt_ex hM χ hm2 hst (stc_fac hM χ hm2 hst h)
  let q : {q : A → ℂ | ∀ a, 0 ≤ (q a).re} := ⟨fun a => QU χ st m A z' a, fun a => by rw [QU_re']; exact (MP hM χ hm2 hst).psi0 z' a⟩
  rw [p3 z h q fun a => e a a.2, p3 z' h' q fun a => rfl]

variable {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ}

include hM hst hm2 in
theorem tr_sub {z : V × V} (hz : z ∈ Tr χ st m A₀ u) {A : Finset Cl} (h : z ∈ Stc χ st m A) : A₀ ⊆ A := fun a ha => by
  by_contra h1; exact (hz a ha).1.ne' (psi_off hM χ hm2 hst h h1)

variable (hu : ∀ a, a ∉ A₀ → u a = 0)

include hM hst hm2 hu in
theorem tr_nn {z : V × V} (hz : z ∈ Tr χ st m A₀ u) (A : Finset Cl) (a : Cl) : 0 ≤ (QU χ st m A z a + u a).re := by
  rw [Complex.add_re, QU_re']
  by_cases h : a ∈ A₀
  · exact (hz a h).2.le
  · rw [hu a h, Complex.zero_re, add_zero]; exact (MP hM χ hm2 hst).psi0 z a

include hM hst hm2 hu in
/-- the formula does not depend on the facet -/
theorem tr_ex {z : V × V} (hz : z ∈ Tr χ st m A₀ u) : ∃ z' : V × V, ∀ A, z ∈ Stc χ st m A → z' ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A z' a = QU χ st m A z a + u a := by
  obtain ⟨S, hS⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨p, -, p2, -⟩ := pt_ex hM χ hm2 hst (stc_fac hM χ hm2 hst hS)
  obtain ⟨g1, g2⟩ := p2 ⟨fun a => QU χ st m S z a + u a, fun a => tr_nn hM χ hm2 hst hu hz S a⟩
  obtain ⟨z', g1, g2⟩ : ∃ z', z' ∈ Stc χ st m S ∧ ∀ a ∈ S, QU χ st m S z' a = QU χ st m S z a + u a := ⟨_, g1, fun a ha => g2 ⟨a, ha⟩⟩
  refine ⟨z', fun A hA => ?_⟩
  have h3 := flat3 hM χ hm2 hst
  have key := h3.2.2.1 z S A hS hA
  suffices ∀ T, Relation.ReflTransGen _ S T → z ∈ Stc χ st m T ∧ z' ∈ Stc χ st m T ∧ ∀ a ∈ T, QU χ st m T z' a = QU χ st m T z a + u a from (this A key).2
  intro T hT
  induction hT with
  | refl => exact ⟨hS, g1, g2⟩
  | @tail S T _ h1 ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨C, y, f, a₀, q₀, c, g, hc, rfl⟩ := h1
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    have aS : VIII11M.cl χ st m a₀ (y a₀) ∈ S := (c1.vec _).2 ⟨a₀, c2, rfl⟩
    have a0 : u (VIII11M.cl χ st m a₀ (y a₀)) = 0 := hu _ fun h => (hz _ h).1.ne' c4
    have e1 : QU χ st m S z' (VIII11M.cl χ st m a₀ (y a₀)) = QU χ st m S z (VIII11M.cl χ st m a₀ (y a₀)) := by rw [i3 _ aS, a0, add_zero]
    have hc' : Chg χ st m z' S C y f a₀ q₀ c g := ⟨c1, c2, i2, by rw [← QU_re' χ st m S, e1, QU_re', c4], by rw [e1]; exact c5⟩
    obtain ⟨n1, n2, -, n3, n4⟩ := h3.2.1 z S C y f a₀ q₀ c g ⟨c1, c2, c3, c4, c5⟩
    obtain ⟨-, n2', -, n3', n4'⟩ := h3.2.1 z' S C y f a₀ q₀ c g hc'
    refine ⟨n2, n2', fun e he => ?_⟩
    rw [newF_eq, Finset.mem_insert, Finset.mem_erase] at he
    rcases he with rfl | ⟨he, heS⟩
    · rw [n3, n3', e1, hu _ fun h => n1 (tr_sub hM χ hm2 hst hz i1 h), add_zero]
    · rw [n4 e heS he, n4' e heS he, e1, i3 e heS]; ring

open Classical in
/-- the translation by `u` (the identity outside its domain) -/
def tau0 (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A₀ : Finset Cl) (u : Cl → ℂ) (z : V × V) : V × V :=
  if h : z ∈ Tr χ st m A₀ u ∧ ∃ z' : V × V, ∀ A, z ∈ Stc χ st m A → z' ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A z' a = QU χ st m A z a + u a then h.2.choose else z

include hM hst hm2 hu in
theorem tau_at {z : V × V} (hz : z ∈ Tr χ st m A₀ u) {A : Finset Cl} (hA : z ∈ Stc χ st m A) : tau0 χ st m A₀ u z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (tau0 χ st m A₀ u z) a = QU χ st m A z a + u a := by
  have h := tr_ex hM χ hm2 hst hu hz
  unfold tau0
  rw [dif_pos ⟨hz, h⟩]
  exact h.choose_spec A hA

include hM hst hm2 hu in
theorem tau_psi {z : V × V} (hz : z ∈ Tr χ st m A₀ u) (v : Cl) : psiV χ st m (tau0 χ st m A₀ u z) v = psiV χ st m z v + (u v).re := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨h1, h2⟩ := tau_at hM χ hm2 hst hu hz hA
  by_cases hv : v ∈ A
  · rw [← QU_re' χ st m A, h2 v hv, Complex.add_re, QU_re']
  · rw [psi_off hM χ hm2 hst h1 hv, psi_off hM χ hm2 hst hA hv, hu v fun h => hv (tr_sub hM χ hm2 hst hz hA h), Complex.zero_re, add_zero]

include hM hst hm2 hu in
theorem tau_mem {z : V × V} (hz : z ∈ Tr χ st m A₀ u) : tau0 χ st m A₀ u z ∈ Tr χ st m A₀ (-u) := fun a ha => by
  rw [tau_psi hM χ hm2 hst hu hz]
  refine ⟨(hz a ha).2, ?_⟩
  rw [Pi.neg_apply, Complex.neg_re, add_neg_cancel_right]; exact (hz a ha).1

include hM hst hm2 hu in
theorem tau_inv {z : V × V} (hz : z ∈ Tr χ st m A₀ u) : tau0 χ st m A₀ (-u) (tau0 χ st m A₀ u z) = z := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨h1, h2⟩ := tau_at hM χ hm2 hst hu hz hA
  obtain ⟨h3, h4⟩ := tau_at hM χ hm2 hst (u := -u) (fun a ha => by rw [Pi.neg_apply, hu a ha, neg_zero]) (tau_mem hM χ hm2 hst hu hz) h1
  exact uniq hM χ hm2 hst h3 hA fun a ha => by rw [h4 a ha, h2 a ha, Pi.neg_apply, add_neg_cancel_right]

include hM hst hm2 in
theorem tr_open : IsOpen (Tr χ st m A₀ u) := by
  obtain ⟨k1, -⟩ := crd_all hM χ hm2 hst
  have e : Tr χ st m A₀ u = ⋂ a ∈ A₀, ({z | 0 < psiV χ st m z a} ∩ {z | 0 < psiV χ st m z a + (u a).re}) := by
    ext z; simp [Tr]
  rw [e]
  exact isOpen_biInter_finset fun a _ => (isOpen_lt continuous_const (k1 a)).inter (isOpen_lt continuous_const ((k1 a).add continuous_const))

include hM hst hm2 hu in
theorem tau_cont : ContinuousOn (tau0 χ st m A₀ u) (Tr χ st m A₀ u) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨k1, k2, -⟩ := crd_all hM χ hm2 hst
  rw [continuousOn_iff_continuous_domRestrict]
  let F : {A : Finset Cl // A ∈ Fs χ st m} → Set (Tr χ st m A₀ u) := fun A => {z | z.1 ∈ Stc χ st m A.1}
  refine (locallyFinite_of_finite F).continuous ?_ (fun A => ?_) fun A => ?_
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z.1
    exact mem_iUnion.2 ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, hA⟩
  · have hcl : IsClosed (Stc χ st m A.1) := by rw [Stc_eq hM χ hm2 hst]; exact FANVM.st_closed (P := MP hM χ hm2 hst) k1 k2 _
    exact hcl.preimage continuous_subtype_val
  · rw [continuousOn_iff_continuous_domRestrict]
    obtain ⟨p, p1, -, p3⟩ := pt_ex hM χ hm2 hst ((mem_Fs hM χ hm hst).1 A.2)
    let q : F A → {q : A.1 → ℂ | ∀ a, 0 ≤ (q a).re} := fun z => ⟨fun a => QU χ st m A.1 z.1.1 a + u a, fun a => tr_nn hM χ hm2 hst hu z.1.2 A.1 a⟩
    have c1 : Continuous fun z : F A => fun a : A.1 => QU χ st m A.1 z.1.1 a + u a := continuous_pi fun a =>
      ((QU_cont' hM χ hm2 hst k1 k2 A.1 a.1).comp ((continuous_subtype_val (p := fun z => z ∈ Tr χ st m A₀ u)).comp (continuous_subtype_val (p := fun z => z ∈ F A)))).add (continuous_const (y := u a.1))
    have cq : Continuous q := c1.subtype_mk _
    refine (p1.comp cq).congr fun z => ?_
    obtain ⟨h1, h2⟩ := tau_at hM χ hm2 hst hu z.1.2 z.2
    exact (p3 _ h1 (q z) fun a => h2 a a.2).symm

include hM hst hm2 hu in
theorem tau_W (w : W) (hw : ∀ a ∈ A₀, Wa cs w a = a) {z : V × V} (hz : z ∈ Tr χ st m A₀ u) :
    FUSSRAY.wL cs w z ∈ Tr χ st m A₀ u ∧ tau0 χ st m A₀ u (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (tau0 χ st m A₀ u z) := by
  obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
  obtain ⟨g1, g2⟩ := stc_W hM χ hm2 hst w hA
  have h1 : FUSSRAY.wL cs w z ∈ Tr χ st m A₀ u := fun a ha => by
    have h2 : psiV χ st m (FUSSRAY.wL cs w z) a = psiV χ st m z a := by
      have h3 := congrArg Complex.re (g2 a (tr_sub hM χ hm2 hst hz hA ha))
      rwa [QU_re', QU_re', hw a ha] at h3
    rw [h2]; exact hz a ha
  refine ⟨h1, ?_⟩
  obtain ⟨t1, t2⟩ := tau_at hM χ hm2 hst hu hz hA
  obtain ⟨s1, s2⟩ := stc_W hM χ hm2 hst w t1
  obtain ⟨r1, r2⟩ := tau_at hM χ hm2 hst hu h1 g1
  refine uniq hM χ hm2 hst r1 s1 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  have hua : u (Wa cs w a) = u a := by
    by_cases h : a ∈ A₀
    · rw [hw a h]
    · rw [hu a h, hu _ fun h' => h ?_]
      have := FLATCHARTS.Wa_inj w (hw _ h')
      rwa [this] at h'
  rw [r2 _ hb, g2 a ha, s2 a ha, t2 a ha, hua]

include hM hst hm2 hu in
theorem tau_mir1 {b : V} (hb : IsRoot cs b) {z : V × V} (hz : z ∈ Tr χ st m A₀ u) (h : OnM M b z) : OnM M b (tau0 χ st m A₀ u z) := by
  obtain ⟨w, -, -, h1⟩ := onM_fix (cs := cs) hb
  have h2 := (h1 z).1 h
  have h3 := (fix_iff' hM χ hm2 hst w z).1 h2
  have h4 := (tau_W hM χ hm2 hst hu w (fun a ha => h3 a (Or.inl (hz a ha).1.ne')) hz).2
  rw [h2] at h4
  exact (h1 _).2 h4.symm

include hM hst hm2 hu in
/-- **the local translations** -/
theorem translations : IsOpen (Tr χ st m A₀ u) ∧ ∃ τ : OpenPartialHomeomorph (V × V) (V × V), τ.source = Tr χ st m A₀ u ∧ τ.target = Tr χ st m A₀ (-u) ∧
    ∀ z ∈ Tr χ st m A₀ u,
      (∀ A, z ∈ Stc χ st m A → A₀ ⊆ A) ∧
      (∀ A, (τ z ∈ Stc χ st m A ↔ z ∈ Stc χ st m A) ∧ (z ∈ Stc χ st m A → ∀ a ∈ A, QU χ st m A (τ z) a = QU χ st m A z a + u a)) ∧
      (∀ z' A, z ∈ Stc χ st m A → z' ∈ Stc χ st m A → (∀ a ∈ A, QU χ st m A z' a = QU χ st m A z a + u a) → z' = τ z) ∧
      (∀ b, IsRoot cs b → (OnM M b (τ z) ↔ OnM M b z)) ∧
      (∀ w : W, (∀ a ∈ A₀, Wa cs w a = a) → FUSSRAY.wL cs w z ∈ Tr χ st m A₀ u ∧ τ (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (τ z)) ∧
      Aff χ st m τ z := by
  have hu' : ∀ a, a ∉ A₀ → (-u) a = 0 := fun a ha => by rw [Pi.neg_apply, hu a ha, neg_zero]
  have hm : 1 ≤ m := by omega
  let τ : OpenPartialHomeomorph (V × V) (V × V) :=
    { toFun := tau0 χ st m A₀ u
      invFun := tau0 χ st m A₀ (-u)
      source := Tr χ st m A₀ u
      target := Tr χ st m A₀ (-u)
      map_source' := fun z hz => tau_mem hM χ hm2 hst hu hz
      map_target' := fun z hz => by have := tau_mem hM χ hm2 hst hu' hz; rwa [neg_neg] at this
      left_inv' := fun z hz => tau_inv hM χ hm2 hst hu hz
      right_inv' := fun z hz => by have := tau_inv hM χ hm2 hst hu' hz; rwa [neg_neg] at this
      open_source := tr_open hM χ hm2 hst
      open_target := tr_open hM χ hm2 hst
      continuousOn_toFun := tau_cont hM χ hm2 hst hu
      continuousOn_invFun := tau_cont hM χ hm2 hst hu' }
  refine ⟨tr_open hM χ hm2 hst, τ, rfl, rfl, fun z hz => ⟨fun A hA => tr_sub hM χ hm2 hst hz hA, fun A => ⟨⟨fun h => ?_, fun h => (tau_at hM χ hm2 hst hu hz h).1⟩, fun h => (tau_at hM χ hm2 hst hu hz h).2⟩, fun z' A h h' e => ?_, fun b hb => ⟨fun h => ?_, tau_mir1 hM χ hm2 hst hu hb hz⟩, fun w hw => tau_W hM χ hm2 hst hu w hw hz, ?_⟩⟩
  · have := (tau_at hM χ hm2 hst hu' (tau_mem hM χ hm2 hst hu hz) h).1
    rwa [tau_inv hM χ hm2 hst hu hz] at this
  · obtain ⟨h1, h2⟩ := tau_at hM χ hm2 hst hu hz h
    exact uniq hM χ hm2 hst h' h1 fun a ha => (e a ha).trans (h2 a ha).symm
  · have := tau_mir1 hM χ hm2 hst hu' hb (tau_mem hM χ hm2 hst hu hz) h
    rwa [tau_inv hM χ hm2 hst hu hz] at this
  · refine ⟨{A : Finset Cl // A ∈ Fs χ st m}, inferInstance, fun p => p.1, fun p => p.1, fun _ a₁ a => if a = a₁ then 1 else 0, fun _ a₁ => u a₁, ?_⟩
    filter_upwards [(tr_open hM χ hm2 hst (A₀ := A₀) (u := u)).mem_nhds hz] with y hy
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst y
    obtain ⟨h1, h2⟩ := tau_at hM χ hm2 hst hu hy hA
    refine ⟨⟨A, (mem_Fs hM χ hm hst).2 (stc_fac hM χ hm2 hst hA)⟩, hA, h1, fun a ha => (h2 a ha).trans ?_⟩
    congr 1
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' A a fun x => QU χ st m A y x, if_pos ha]
end MilnorFibres.Translations
end
#print axioms MilnorFibres.Translations.translations
