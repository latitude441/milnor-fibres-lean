/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.SmallDimensions

/-!
# Theorem 10.2 for a family of subgroups, from the dimension 3 on

SOURCE. Theorem 10.2 of the paper on parking complexes and Milnor fibres, and a form of it for a family of subgroups, which the paper does not print.

STATEMENT. Let `q` be a polytope of dimension `d_0 ≥ 3` whose group `G = Aut(q)` is isomorphic to a subgroup of `O(d_0)`. Let `F` be a set of subgroups `H ≠ 1` of `G` with `M(q)^H` not empty, stable under conjugation by `G`.
For `H` in `F` let `l_F(H)` be the largest length `s` of a chain `1 = H_0 < H_1 < ... < H_s = H` with `H_1, ..., H_s` in `F`. Then the polytopes `P_H`, `H ∈ F`, of Theorem 10.2 exist in the dimensions
`d_0 + l_F(H) ≤ d_0 + ⌊log_2 |H|⌋`, with the marked faces for the pairs `(K, g)`, `K ∈ F`, `gKg^{-1} < H` proper.

HAND PROOF. Use the construction of the printed proof with `δ(H) = l_F(H)` (`CONN.Small.nodes`); it needs `δ ≥ 1` and that `δ` grows along the pairs. The chain `1 < H` gives `δ(H) ≥ 1`. If `gKg^{-1} < H` is proper, conjugation
by `g` takes a chain in `F` for `K` to a chain in `F` for `gKg^{-1}`, because `F` is stable, and `H` continues it. So `δ(K) < δ(H)`. All marked faces have a dimension less than `d = d_0 + δ(H)`, and `d ≥ 4`. The map
`diag(σ, det σ, 1, ...)` embeds `G` in `O(d)` with no reflection in the image. The orders in a strict chain at least double, so `2^δ(H) ≤ |H|`.

FIDELITY STATEMENT. `Sb q` is the type of the subgroups `K ≠ 1` of `Aut(q)` with `M(q)^K` not empty; `F` is a set of subgroups, all of this type (`hF`). `Nod N δ K` is a polytope of dimension `r + δ K` with more than `N` vertices, its closed
embedding in `M(q)` with the image `M(q)^K`, and its group `N(K)`; `Fcs` lists the marked faces with their restriction maps, disjointness and the action of `N(K)`, only for subgroups in `F`. These are the definitions of
`CONN.Small.marked_small`. `family_marked` is the statement; `marked_three` is Theorem 10.2 itself, all subgroups, for `d_0 ≥ 3`. No cited hypothesis.
Reader verdicts:
- `CONN.Small.Family.marked_three`: STRONGER, Theorem 10.2: All of the printed theorem, and from d_0 = 3 on (printed: d_0 >= 4). It adds a clause on the regularity of the closed embeddings.
- `family_marked`: SAME as the form for a family.
The statements and their definitions were read alone, without the proof, and then compared with the text. CLAIMS.tsv has no row for `family_marked`, because the paper does not print that form.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
open Module Set
open PU6 (IsPolytope)
open PT4.Syd (Ed IsMirror)
open PT4.Grp (combAut)
namespace CONN.Small.Family

section Len
variable {G : Type} [Group G]

/-- `s` is the length of a strict chain `1 = H_0 < H_1 < ... < H_s = H` with `H_1, ..., H_s` in `F` -/
def IsLen (F : Set (Subgroup G)) (H : Subgroup G) (s : ℕ) : Prop := ∃ c : Fin (s + 1) → Subgroup G, StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last s) = H ∧ ∀ i, i ≠ 0 → c i ∈ F

/-- `l_F(H)`: the largest length of such a chain -/
def lenIn (F : Set (Subgroup G)) (H : Subgroup G) : ℕ := sSup {s | IsLen F H s}

variable [Finite G] {F : Set (Subgroup G)}

theorem isLen_log {H : Subgroup G} {s : ℕ} (h : IsLen F H s) : s ≤ Nat.log 2 (Nat.card H) := by
  obtain ⟨c, h1, h2, h3, -⟩ := h
  exact le_log ⟨c, h1, h2, h3⟩

theorem lenIn_le_log (F : Set (Subgroup G)) (H : Subgroup G) : lenIn F H ≤ Nat.log 2 (Nat.card H) := csSup_le' fun _ h => isLen_log h

theorem le_lenIn {H : Subgroup G} {s : ℕ} (h : IsLen F H s) : s ≤ lenIn F H := le_csSup ⟨_, fun _ h => isLen_log h⟩ h

theorem isLen_one {H : Subgroup G} (h0 : H ≠ ⊥) (hH : H ∈ F) : IsLen F H 1 := by
  refine ⟨![⊥, H], Fin.strictMono_iff_lt_succ.mpr fun i => ?_, rfl, rfl, fun i hi => ?_⟩
  · obtain rfl := Subsingleton.elim i 0
    exact bot_lt_iff_ne_bot.mpr h0
  · fin_cases i
    · exact absurd rfl hi
    · exact hH

theorem lenIn_mem {H : Subgroup G} (h0 : H ≠ ⊥) (hH : H ∈ F) : IsLen F H (lenIn F H) :=
  Nat.sSup_mem (s := {s | IsLen F H s}) ⟨1, isLen_one h0 hH⟩ ⟨_, fun _ h => isLen_log h⟩

/-- the length grows if a conjugate of `K` is a proper subgroup of `H` -/
theorem lenIn_lt (hs : ∀ g : G, ∀ K ∈ F, K.map (MulAut.conj g).toMonoidHom ∈ F) {K H : Subgroup G} (h0 : K ≠ ⊥) (hK : K ∈ F) (hH : H ∈ F) (g : G) (h : K.map (MulAut.conj g).toMonoidHom < H) : lenIn F K < lenIn F H := by
  obtain ⟨c, h1, h2, h3, h4⟩ := lenIn_mem h0 hK
  have hi : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  let c' : Fin (lenIn F K + 1) → Subgroup G := fun i => (c i).map (MulAut.conj g).toMonoidHom
  have hc' : StrictMono c' := ((show Monotone (Subgroup.map (MulAut.conj g).toMonoidHom) from fun _ _ h => Subgroup.map_mono h).strictMono_of_injective (Subgroup.map_injective hi)).comp h1
  refine le_lenIn (s := lenIn F K + 1) ⟨Fin.snoc c' H, Fin.strictMono_iff_lt_succ.mpr fun i => ?_, ?_, Fin.snoc_last _ _, fun i => ?_⟩
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last]
      show (c (Fin.last _)).map _ < H
      rw [h3]; exact h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]; exact hc' (Fin.castSucc_lt_succ)
  · have e : (0 : Fin (lenIn F K + 1 + 1)) = Fin.castSucc 0 := rfl
    rw [e, Fin.snoc_castSucc]
    show (c 0).map _ = ⊥
    rw [h2, Subgroup.map_bot]
  · refine Fin.lastCases (fun _ => ?_) (fun i hi0 => ?_) i
    · rw [Fin.snoc_last]; exact hH
    · rw [Fin.snoc_castSucc]
      exact hs g _ (h4 i fun h => hi0 (by rw [h]; rfl))
end Len

variable {I : Type} {r : ℕ} {q : I → Fin r → ℝ}

theorem lenIn_arr [Finite I] {F : Set (Subgroup (combAut q))} (hs : ∀ g : combAut q, ∀ K ∈ F, K.map (MulAut.conj g).toMonoidHom ∈ F) {H K : Sb q} (hH : H.1 ∈ F) (hK : K.1 ∈ F) (a : Arr H K) : lenIn F H.1 < lenIn F K.1 := by
  have : Finite (combAut q) := inferInstance
  have hi : Function.Injective (MulAut.conj a.1).toMonoidHom := (MulAut.conj a.1).injective
  refine lenIn_lt hs H.2.1 hH hK a.1 (lt_of_le_of_ne ?_ fun h => ?_)
  · rintro _ ⟨h, hh, rfl⟩; exact a.2.2 h hh
  · have h1 := a.2.1
    rw [← h, Subgroup.card_map_of_injective hi] at h1
    exact lt_irrefl _ h1

/-- **Theorem 10.2 for a family `F` of subgroups that is stable under conjugation, in the dimension `d_0 + l_F(H)`, from `d_0 = 3` on.** Hand proof and fidelity: the head of the file. -/
theorem family_marked [Finite I] (hr : 3 ≤ r) (hq : IsPolytope q) (h : ∃ ρ : combAut q →* (Ed r ≃ₗᵢ[ℝ] Ed r), Function.Injective ρ) (F : Set (Subgroup (combAut q)))
    (hF : ∀ H ∈ F, ∃ K : Sb q, K.1 = H) (hs : ∀ g : combAut q, ∀ K ∈ F, K.map (MulAut.conj g).toMonoidHom ∈ F) (N : ℕ) :
    (∃ x : ∀ K : Q (fun K : Sb q => K.1 ∈ F), Nod N (fun K => lenIn F K.1) K.1, ∀ K, Nonempty (Fcs N (fun K => lenIn F K.1) K (fun H _ => x H) (x K))) ∧
    ∀ H ∈ F, 1 ≤ lenIn F H ∧ r + lenIn F H ≤ r + Nat.log 2 (Nat.card H) := by
  have : Finite (combAut q) := inferInstance
  have h1 : ∀ H ∈ F, 1 ≤ lenIn F H := fun H hH => by
    obtain ⟨K, rfl⟩ := hF H hH
    exact le_lenIn (isLen_one K.2.1 hH)
  exact ⟨nodes N _ hr hq (lift_iso h) (fun K hK => h1 K.1 hK) fun H K hH hK a => lenIn_arr hs hH hK a, fun H hH => ⟨h1 H hH, Nat.add_le_add_left (lenIn_le_log _ _) _⟩⟩

/-- **Theorem 10.2 from `d_0 = 3` on**: all subgroups `K ≠ 1` with `M(q)^K` not empty, `dim P_K = d_0 + l(K)`. Hand proof and fidelity: the head of the file. -/
theorem marked_three [Finite I] (hr : 3 ≤ r) (hq : IsPolytope q) (h : ∃ ρ : combAut q →* (Ed r ≃ₗᵢ[ℝ] Ed r), Function.Injective ρ) (N : ℕ) :
    (∃ x : ∀ K : Q (fun _ : Sb q => True), Nod N (fun K => len K.1) K.1, ∀ K, Nonempty (Fcs N (fun K => len K.1) K (fun H _ => x H) (x K))) ∧
    ∀ K : Sb q, 1 ≤ len K.1 ∧ r + len K.1 ≤ r + Nat.log 2 (Nat.card K.1) := by
  have : Finite (combAut q) := inferInstance
  have h1 : ∀ K : Sb q, 1 ≤ len K.1 := fun K => (Nat.zero_le _).trans_lt (len_lt (bot_lt_iff_ne_bot.mpr K.2.1))
  exact ⟨nodes N _ hr hq (lift_iso h) (fun K _ => h1 K) fun H K _ _ a => len_arr a, fun K => ⟨h1 K, Nat.add_le_add_left (len_le_log _) _⟩⟩

end CONN.Small.Family
end
#print axioms CONN.Small.Family.family_marked
#print axioms CONN.Small.Family.marked_three
