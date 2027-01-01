/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.OrthZero
public import Library.MilnorTools.WaRmFix

@[expose] public section

/-!
# Lemma A.8 and Lemma A.9: the roots of the walls of a facet, and the mirrors in the charts

PRINTED TEXT OF A.8. "Let `A` be a facet and `v ∈ A`. There is a root `b_v` with `⟨b_v, y_e⟩ = 0` for all `e ∈ A ∖ {v}` and `⟨b_v, y_v⟩ ≠ 0`. The roots `b_v`, `v ∈ A`, are independent."

PRINTED TEXT OF A.9. "If `A` is at `z`, `a ∈ A ∖ supp ψ(z)` and `Im Q^A(z)_a = 0`, then `z` is on the mirror of the root `b_a` of Lemma A.8. If `z` is on a mirror, there are such `A` and `a`. The same holds for the facets `B` with `z ∈ St'(B)`, `b ∈ B ∖ supp φ(z)` and
`Re Q_(B)(z)_b`."

HAND PROOF OF A.8 (`wallroot`). Write `A = [C, f]` and `v = [a₀; f l_(a₀)]`. The root `b = f_s d_(a₀)`, `s = t_(a₀)`, has `⟨b, y_e⟩ = ⟨d_(a₀), l_e⟩ = 0` for each other label of `C`, by the compatibility. So the reflection in `b` fixes the other vertices. If
`⟨b, y_v⟩ = 0`, it fixes all vertices of `A`. They span `V`, so the reflection is the identity, a contradiction. If `∑_v x_v b_v = 0`, the pairing with `y_a` gives `x_a ⟨b_a, y_a⟩ = 0`, so `x_a = 0`.

HAND PROOF OF A.9 (`mirror`). Let `z ∈ τ(A, B)` and `0 = Im Q^A(z)_a = ∑_b G_ab φ_b`. The row `a` of `G` has one sign, so `G_ab = 0` for each `b` in the support of `φ`. So the reflection in `b_a` fixes `ρ_1(e)` for `e ≠ a` and `ρ_2(b)` for `b` in the support of `φ`, and these
vectors span the cone of `z`. So a reflection `w` fixes `z` and all vertices of `A` other than `a`. Let `β` be its root. Then `β` and the given `b_a` are both orthogonal to `y_e`, `e ≠ a`, and `⟨β, y_a⟩ ≠ 0`. So `b_a - t β` is orthogonal to a basis for one number `t`. So
`b_a = t β` and `⟨b_a, z⟩ = t ⟨β, z⟩ = 0`. Conversely let `z` be on the mirror of the root of a reflection `s`. The mirror has the real dimension `2n - 2` and is the union of the cones whose vertices are fixed by `s`. So `z` is in a cone with `n - 1` vertices `A_1` in the first
copy and `n - 1` vertices `B_1` in the second copy. Let `τ(A, B)` be a maximal cone with this face and `A = A_1 ∪ {a}`. For `b ∈ B_1` the pairing of `y_b = ∑ G_eb y_e` with the root gives `G_ab = 0`. So `Im Q^A(z)_a = 0`. The second family is the first one for `ζ z`.

FIDELITY. `W` is any finite irreducible Coxeter group, with either two-colouring, and `m ≥ 2` (the paper has `m ≥ 2` in this appendix). There is no other hypothesis and no cited theorem. `st` is the map `i ↦ i*`. A facet is a set `A` with `A ∈ Fcs`. A vertex is a class of pairs
(place, vector), so its vector is defined up to the sign that the class allows, and the statements are about every representative. `IsRoot b`: `b = u α_i`. `WallVec A v b`: `b` is orthogonal to the vectors of the vertices of `A` other than `v`, and not to that of `v`. A
point `z = p + i q` is the pair `(p, q)`, and `OnM b z` says `⟨b, p⟩ = 0 = ⟨b, q⟩`. `Stc A` is `St(A)`, `Std A'` is `St'(A')`, `QU A` is `Q^A`, `QL A'` is `Q_(A')`, `psiV z` is `ψ(z)`, `phiV z` is `φ(z)`.
DIFFERENCES, all to the stronger side. In A.8 the independence is stated for each family of vectors (not only roots) with the property. In A.9 the vector `b_a` is each vector with the property of A.8, not one chosen root. The proof of A.8 differs from the print, which uses
the star of a vertex and induction on the rank.

READER VERDICTS

None, because no numbered statement of the paper is in this file.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedFintypeInType false
set_option linter.style.longLine false

namespace PLZ5

open F1 F16 FUSSPL VIII11M FLATCHARTS

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B}

end Defs

section Prf

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst in
/-- a vertex is the class of each of its pairs -/
theorem cl_mem {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) (hm2 : 2 ≤ m) {v : Cl} (hv : v ∈ A) : v.Nonempty ∧ ∀ q ∈ v, v = cl χ st m q.1 q.2 := by
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ (by omega) hst hAF
  obtain ⟨a, ha, rfl⟩ := (hA.vec v).1 (Finset.mem_coe.2 hv)
  refine ⟨⟨_, cl_self χ a (y a)⟩, ?_⟩
  rintro q ⟨k, rfl⟩
  exact (cl_sh hM χ hst k a (y a)).symm

include hM hst in
theorem fix_q {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) (hm2 : 2 ≤ m) {v : Cl} (hv : v ∈ A) {q : (ℤ × B) × V} (hq : q ∈ v) (w : W) : Wa cs w v = v ↔ ρ cs w q.2 = q.2 := by
  have h := (cl_mem hM χ hst hAF hm2 hv).2 q hq
  have h1 := Wa_fix hM χ hst (m := m) (w := w) (a := q.1) (v := q.2)
  rwa [← h] at h1

include hM hst hm2 in
/-- a reflection that fixes all vertices but `a` gives a wall vector -/
theorem wv_of {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) {w : W} (hw : IsRf cs w) (h : ∀ e ∈ A, e ≠ a → Wa cs w e = e) {β : V} (h0 : β ≠ 0) (hβ : ∀ v, ρ cs w v = v - ip M β v • β) :
    WallVec M A a β := by
  have h1 : Wa cs w a ≠ a := fun h4 => by
    obtain ⟨x, hx, hx'⟩ := rf_nf hM χ hm2 hst hw hAF
    by_cases e : x = a
    · exact hx' (e ▸ h4)
    · exact hx' (h x hx e)
  exact ⟨fun e he hne q hq => (ref_fix h0 hβ _).1 ((fix_q hM χ hst hAF hm2 he hq w).1 (h e he hne)), fun q hq h2 => h1 ((fix_q hM χ hst hAF hm2 ha hq w).2 ((ref_fix h0 hβ _).2 h2))⟩

include hM hst hm2 in
/-- a vector orthogonal to all vectors of a facet is 0 -/
theorem orth_zero {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {b : V} (h : ∀ e ∈ A, ∀ q ∈ e, ip M b q.2 = 0) : b = 0 := by
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ (by omega) hst hAF
  by_contra h0
  obtain ⟨c, hc⟩ := y_span hM χ hm2 hst hA 0 b
  have h1 : ip M b b = 0 := by
    have h2 := congrArg (ip M b) hc
    rw [map_sum] at h2
    rw [h2]
    exact Finset.sum_eq_zero fun a ha => by
      rw [map_smul, h _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨a, ((mem_Wn χ).1 ha).1, rfl⟩)) _ (cl_self χ a (y a)), smul_zero]
  exact (ip_pos (cs := cs) h0).ne' h1

include hM hst hm2 in
/-- two wall vectors of one vertex are proportional -/
theorem wv_uni {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) {b β : V} (hb : WallVec M A a b) (hβ : WallVec M A a β) : ∃ t : ℝ, b = t • β := by
  obtain ⟨⟨q, hq⟩, h1⟩ := cl_mem hM χ hst hAF hm2 ha
  refine ⟨ip M b q.2 / ip M β q.2, sub_eq_zero.1 (orth_zero hM χ hm2 hst hAF fun e he p hp => ?_)⟩
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hea : e = a
  · subst hea
    have h2 := h1 q hq
    rw [h2] at hp
    obtain ⟨k, rfl⟩ := hp
    have h3 := hβ.2 q hq
    dsimp only
    unfold sgv
    split_ifs
    · field_simp; ring
    · rw [map_neg, map_neg]; field_simp; ring
  · rw [hb.1 e he hea p hp, hβ.1 e he hea p hp]; ring

include hM hst hm2 in
theorem wall_ex {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) : ∃ w, IsRf cs w ∧ ∀ e ∈ A, e ≠ a → Wa cs w e = e := by
  obtain ⟨w, h1, h2, -⟩ := wallA hM χ hm2 hst hAF ha
  exact ⟨w, h1, fun e he hne => h2 e (Finset.mem_erase.2 ⟨hne, he⟩)⟩

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

include hM hst hm2 in
theorem mirA {z : V × V} {A : Finset Cl} (h : z ∈ Stc χ st m A) {a : Cl} (ha : a ∈ A) (h0 : psiV χ st m z a = 0) (hi : (QU χ st m A z a).im = 0) :
    (A : Set Cl) ∈ Fcs χ st m ∧ ∃ w, IsRf cs w ∧ FUSSRAY.wL cs w z = z ∧ ∀ e ∈ A, e ≠ a → Wa cs w e = e := by
  rw [Stc_eq hM χ hm2 hst] at h
  obtain ⟨A', h⟩ := h
  rw [QU_im hM χ hm2 hst] at hi
  obtain ⟨s, h1, h2⟩ := (RP hM χ hm2 hst).mir_a h ha h0 hi
  exact ⟨h.1.1, s.1, s.2, h1, fun e he hne => h2 e (Finset.mem_erase.2 ⟨hne, he⟩)⟩

include hM hst hm2 in
theorem mirB {z : V × V} {A : Finset Cl} (h : z ∈ Std χ st m A) {a : Cl} (ha : a ∈ A) (h0 : phiV χ st m z a = 0) (hi : (QL χ st m A z a).re = 0) :
    (A : Set Cl) ∈ Fcs χ st m ∧ ∃ w, IsRf cs w ∧ FUSSRAY.wL cs w z = z ∧ ∀ e ∈ A, e ≠ a → Wa cs w e = e := by
  rw [Std_eq hM χ hm2 hst] at h
  obtain ⟨A', h⟩ := h
  rw [QL_re hM χ hm2 hst] at hi
  obtain ⟨s, h1, h2⟩ := (RP hM χ hm2 hst).dual.mir_a h ha h0 hi
  exact ⟨((PM.At_dual _).1 h).1.2.1, s.1, s.2, h1, fun e he hne => h2 e (Finset.mem_erase.2 ⟨hne, he⟩)⟩

end Prf

/-- **Lemma A.8**: each vertex `v` of a facet `A` has a root orthogonal to the other vertices and not to `v`; any family of such vectors is linearly independent. Hand proof (1) and fidelity: head of the file. -/
theorem wallroot {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m) :
    (∀ v ∈ A, ∃ b, IsRoot cs b ∧ WallVec M A v b) ∧
    ∀ b : A → (B →₀ ℝ), (∀ v : A, WallVec M A v (b v)) → LinearIndependent ℝ b := by
  classical
  refine ⟨fun v hv => ?_, fun b hb => ?_⟩
  · obtain ⟨w, h1, h2⟩ := wall_ex hM χ hm2 hst hA hv
    obtain ⟨β, h3, h4, h5⟩ := rf_root' h1
    exact ⟨β, h3, wv_of hM χ hm2 hst hA hv h1 h2 h4 h5⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg v
    obtain ⟨⟨q, hq⟩, -⟩ := cl_mem hM χ hst hA hm2 v.2
    have h1 := LinearMap.congr_fun (congrArg (ip M) hg) q.2
    rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply, Finset.sum_eq_single v (fun u _ hu => by
      rw [map_smul, LinearMap.smul_apply, (hb u).1 v v.2 (fun h => hu (Subtype.ext h).symm) q hq, smul_zero]) (fun h => absurd (Finset.mem_univ _) h), map_smul, LinearMap.smul_apply] at h1
    exact (smul_eq_zero.1 h1).resolve_right ((hb v).2 q hq)

/-- **Lemma A.9**, with the root named: if `A` is at `z`, `ψ_a(z) = 0` and `Im Q^A(z)_a = 0`, then `z` is on the mirror of each `b` as in `wallroot`; a point on the mirror of a root has such
`A` and `a`; and the same for the second family. Hand proof (2) and fidelity: head of the file. -/
theorem mirror {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    (∀ A, z ∈ Stc χ st m A → ∀ a ∈ A, psiV χ st m z a = 0 → (QU χ st m A z a).im = 0 → ∀ b, WallVec M A a b → OnM M b z) ∧
    ((∃ b, IsRoot cs b ∧ OnM M b z) → ∃ A, z ∈ Stc χ st m A ∧ ∃ a ∈ A, psiV χ st m z a = 0 ∧ (QU χ st m A z a).im = 0) ∧
    (∀ A', z ∈ Std χ st m A' → ∀ a ∈ A', phiV χ st m z a = 0 → (QL χ st m A' z a).re = 0 → ∀ b, WallVec M A' a b → OnM M b z) ∧
    ((∃ b, IsRoot cs b ∧ OnM M b z) → ∃ A', z ∈ Std χ st m A' ∧ ∃ a ∈ A', phiV χ st m z a = 0 ∧ (QL χ st m A' z a).re = 0) := by
  have fl := flat3 hM χ hm2 hst
  have hOn : (∃ b, IsRoot cs b ∧ OnM M b z) → OnMir cs z := by
    rintro ⟨b, hb, h1, h2⟩
    obtain ⟨w, h3, h4⟩ := root_rf hb
    exact ⟨w, h3, by rw [h4, h1, zero_smul, sub_zero], by rw [h4, h2, zero_smul, sub_zero]⟩
  have key : ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m → ∀ a ∈ A, ∀ w, IsRf cs w → FUSSRAY.wL cs w z = z → (∀ e ∈ A, e ≠ a → Wa cs w e = e) → ∀ b, WallVec M A a b → OnM M b z := by
    intro A hA a ha w hw hz h b hb
    obtain ⟨β, h3, h4, h5⟩ := rf_root' hw
    obtain ⟨t, rfl⟩ := wv_uni hM χ hm2 hst hA ha hb (wv_of hM χ hm2 hst hA ha hw h h4 h5)
    obtain ⟨z1, z2⟩ := (mir_wL w z).1 hz
    constructor
    · rw [map_smul, LinearMap.smul_apply, (ref_fix h4 h5 _).1 z1, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, (ref_fix h4 h5 _).1 z2, smul_zero]
  refine ⟨fun A h a ha h0 hi b hb => ?_, fun h => (fl.2.2.2.2.1 z).1 (hOn h), fun A' h a ha h0 hi b hb => ?_, fun h => (fl.2.2.2.2.2 z).1 (hOn h)⟩
  · obtain ⟨hA, w, h1, h2, h3⟩ := mirA hM χ hm2 hst h ha h0 hi
    exact key A hA a ha w h1 h2 h3 b hb
  · obtain ⟨hA, w, h1, h2, h3⟩ := mirB hM χ hm2 hst h ha h0 hi
    exact key A' hA a ha w h1 h2 h3 b hb

end PLZ5
