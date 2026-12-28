/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.ChainsInFamily

/-!
# The chain length of a parabolic subgroup is the codimension

SOURCE. The step "ℓ(W_X × 1) = codim X" of a proof of Corollary 10.3 from the form of Theorem 10.2 for a family of subgroups. The paper does not print this proof.

STATEMENT. Let `F` be the set of the subgroups `W_X × 1` of `Aut(q) = W × μ_D` for the intersections `X ≠ 0, V` of mirrors. Then `l_F(W_X × 1) = codim X` (`parabolic_length`), and `F` is stable under conjugation (`parabolic_stable`).

HAND PROOF. For intersections `X`, `Y` of mirrors `W_X ⊆ W_Y` if and only if `Y ⊆ X`, because `X` is the space that `W_X` fixes. So a strict chain in `F` from `1` to `W_X × 1` is a strict chain `V > X_1 > ... > X_s = X`, and
`s ≤ codim X`. For the converse let `X ≠ V` and let `Y` be an intersection of mirrors of least dimension with `Y > X`. There is a mirror `H` that contains `X` and not `Y`. Then `X ⊆ Y ∩ H < Y`, so `X = Y ∩ H` because the dimension of
`Y` is the least, and `dim X = dim Y - 1`. Induction gives a chain of length `codim X`. Finally `g W_X g^{-1} = W_{gX}`, and the second factor does not change.

FIDELITY STATEMENT. `Fl cs` is the type of the intersections `X ≠ 0, V` of mirrors, `kX s₁ X` is `W_X × 1` carried to `Aut(q)` by the isomorphism `s₁ : W × μ_D ≃ Aut(q)`, `parFam s₁` is `F`, and `card B - finrank X` is the
codimension. `lenIn` is `l_F` of `ChainsInFamily`. No cited hypothesis.
Reader verdicts:
- `parabolic_length`, `parabolic_stable`: STRONGER than the two steps; W can be any finite Coxeter group.
The statements and their definitions were read alone, without the proof, and then compared with the text. CLAIMS.tsv has no row for them, because the paper does not print that proof.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
open Module Set
open PT4.Grp (combAut)
namespace CONN.Small.Family
open F1 F16

section Gen
variable {G : Type} [Group G] [Finite G] {F : Set (Subgroup G)}

theorem isLen_snoc {K H : Subgroup G} {s : ℕ} (h : IsLen F K s) (hH : H ∈ F) (hKH : K < H) : IsLen F H (s + 1) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  refine ⟨Fin.snoc c H, Fin.strictMono_iff_lt_succ.mpr fun i => ?_, ?_, Fin.snoc_last _ _, fun i => ?_⟩
  · rw [Fin.snoc_castSucc]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.succ_last, Fin.snoc_last, h3]; exact hKH
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc]; exact h1 (Fin.castSucc_lt_succ)
  · have e : (0 : Fin (s + 1 + 1)) = Fin.castSucc 0 := rfl
    rw [e, Fin.snoc_castSucc, h2]
  · refine Fin.lastCases (fun _ => ?_) (fun i hi0 => ?_) i
    · rw [Fin.snoc_last]; exact hH
    · rw [Fin.snoc_castSucc]
      exact h4 i fun h => hi0 (by rw [h]; rfl)
end Gen

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

theorem flat_top : IsFlatX cs ⊤ := ⟨∅, Set.empty_subset _, fun x => by simp⟩

/-- an intersection `X ≠ V` of mirrors is a hyperplane in another one -/
theorem flat_up {X : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (h : X ≠ ⊤) : ∃ Y, IsFlatX cs Y ∧ X < Y ∧ finrank ℝ Y = finrank ℝ X + 1 := by
  classical
  have hex : ∃ n, ∃ Y, IsFlatX cs Y ∧ X < Y ∧ finrank ℝ Y = n := ⟨_, ⊤, flat_top, lt_top_iff_ne_top.2 h, rfl⟩
  obtain ⟨Y, hY, hXY, hn⟩ := Nat.find_spec hex
  have hmin : ∀ Z, IsFlatX cs Z → X < Z → finrank ℝ Y ≤ finrank ℝ Z := fun Z hZ hXZ => by
    rw [hn]; exact Nat.find_min' hex ⟨Z, hZ, hXZ, rfl⟩
  obtain ⟨y, hyY, hyX⟩ := SetLike.exists_of_lt hXY
  obtain ⟨S, hS, h1⟩ := hX
  obtain ⟨S', hS', h1'⟩ := hY
  obtain ⟨β, hβ, hy⟩ : ∃ β ∈ S, F16.CoxeterMatrix.geometricForm M β y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hyX ((h1 y).2 hc)
  let φ : (B →₀ ℝ) →ₗ[ℝ] ℝ := { toFun := fun x => F16.CoxeterMatrix.geometricForm M β x, map_add' := fun x y => map_add _ _ _, map_smul' := fun t x => map_smul _ _ _ }
  have hy' : φ y ≠ 0 := hy
  let Z : Submodule ℝ (B →₀ ℝ) := Y ⊓ LinearMap.ker φ
  have hZ : IsFlatX cs Z := ⟨insert β S', Set.insert_subset (hS hβ) hS', fun x => by
    rw [Set.forall_mem_insert, ← h1' x, and_comm]
    exact Iff.rfl⟩
  have hXZ : X ≤ Z := fun x hx => ⟨hXY.le hx, (h1 x).1 hx β hβ⟩
  have hZY : Z < Y := lt_of_le_of_ne inf_le_left fun e => hy (by
    have : y ∈ Z := by rw [e]; exact hyY
    exact this.2)
  have e : X = Z := by
    by_contra hne
    exact absurd (hmin Z hZ (lt_of_le_of_ne hXZ hne)) (not_le.2 (Submodule.finrank_lt_finrank_of_lt hZY))
  refine ⟨Y, ⟨S', hS', h1'⟩, hXY, le_antisymm ?_ (Submodule.finrank_lt_finrank_of_lt hXY)⟩
  have hle : Y ≤ X ⊔ Submodule.span ℝ {y} := fun v hv => by
    have h2 : v - (φ v * (φ y)⁻¹) • y ∈ X := by
      rw [e]
      refine ⟨Y.sub_mem hv (Y.smul_mem _ hyY), ?_⟩
      change φ (v - (φ v * (φ y)⁻¹) • y) = 0
      rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy', mul_one, sub_self]
    rw [show v = (v - (φ v * (φ y)⁻¹) • y) + (φ v * (φ y)⁻¹) • y by rw [sub_add_cancel]]
    exact Submodule.add_mem_sup h2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  have r1 := Submodule.finrank_mono hle
  have r2 := Submodule.finrank_add_le_finrank_add_finrank X (Submodule.span ℝ {y})
  have r3 := finrank_span_le_card (R := ℝ) ({y} : Set (B →₀ ℝ))
  rw [Set.toFinset_singleton, Finset.card_singleton] at r3
  omega

section Codim
variable {G : Type} [Group G] [Finite G] (f : Submodule ℝ (B →₀ ℝ) → Subgroup G)

theorem isLen_codim (h0 : f ⊤ = ⊥) (hf : ∀ X Y, IsFlatX cs X → IsFlatX cs Y → (f X ≤ f Y ↔ Y ≤ X)) :
    ∀ (k : ℕ) (X : Submodule ℝ (B →₀ ℝ)), IsFlatX cs X → X ≠ ⊥ → finrank ℝ X + k = Fintype.card B → IsLen {H | ∃ X : Fl cs, f X.1 = H} (f X) k
  | 0, X, hX, _, hk => by
    have e : X = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_finsupp_self]; exact hk)
    subst e
    exact ⟨fun _ => ⊥, Fin.strictMono_iff_lt_succ.mpr fun i => i.elim0, rfl, h0.symm, fun i hi => absurd (Subsingleton.elim (α := Fin 1) i 0) hi⟩
  | k + 1, X, hX, hb, hk => by
    have ht : X ≠ ⊤ := fun h => by
      have : finrank ℝ X = Fintype.card B := by rw [h, finrank_top, finrank_finsupp_self]
      omega
    obtain ⟨Y, hY, hXY, hd⟩ := flat_up hX ht
    refine isLen_snoc (isLen_codim h0 hf k Y hY (fun h => not_lt_bot (h ▸ hXY)) (by omega)) ⟨⟨X, hX, hb, ht⟩, rfl⟩ ?_
    exact lt_of_le_not_ge ((hf Y X hY hX).2 hXY.le) fun h => hXY.not_ge ((hf X Y hX hY).1 h)

theorem lenIn_codim (h0 : f ⊤ = ⊥) (hf : ∀ X Y, IsFlatX cs X → IsFlatX cs Y → (f X ≤ f Y ↔ Y ≤ X)) (X : Fl cs) :
    lenIn {H | ∃ X : Fl cs, f X.1 = H} (f X.1) = Fintype.card B - finrank ℝ X.1 := by
  have hle : ∀ Y : Submodule ℝ (B →₀ ℝ), finrank ℝ Y ≤ Fintype.card B := fun Y => by
    have := Submodule.finrank_le Y
    rwa [finrank_finsupp_self] at this
  refine le_antisymm (csSup_le' ?_) (le_lenIn (isLen_codim f h0 hf _ X.1 X.2.1 X.2.2.1 (by have := hle X.1; omega)))
  rintro s ⟨c, h1, h2, h3, h4⟩
  have key : ∀ (i : ℕ) (hi : i < s + 1), ∃ Y, IsFlatX cs Y ∧ c ⟨i, hi⟩ = f Y ∧ i + finrank ℝ Y ≤ Fintype.card B := fun i => by
    induction i with
    | zero => exact fun _ => ⟨⊤, flat_top, h2.trans h0.symm, by have := hle ⊤; omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨Y, hY, e, hd⟩ := ih (by omega)
      obtain ⟨Z, hZ⟩ := h4 ⟨i + 1, hi⟩ (by simp [Fin.ext_iff])
      have hlt : f Y < f Z.1 := by rw [← e, hZ]; exact h1 (Nat.lt_succ_self i)
      have hZY : Z.1 < Y := lt_of_le_not_ge ((hf Y Z.1 hY Z.2.1).1 hlt.le) fun h => hlt.not_ge ((hf Z.1 Y Z.2.1 hY).2 h)
      have := Submodule.finrank_lt_finrank_of_lt hZY
      exact ⟨Z.1, Z.2.1, hZ.symm, by omega⟩
  obtain ⟨Y, hY, e, hd⟩ := key s (Nat.lt_succ_self s)
  have e2 : f Y = f X.1 := e.symm.trans h3
  have e3 : Y = X.1 := le_antisymm ((hf X.1 Y X.2.1 hY).1 e2.ge) ((hf Y X.1 hY X.2.1).1 e2.le)
  rw [e3] at hd; omega
end Codim

variable {D d₁ : ℕ} {I : Type} {q : I → Fin d₁ → ℝ} (s₁ : MILROT.GG cs D ≃* combAut q)

/-- the subgroups `W_X × 1` of `Aut(q)`, `X ≠ 0, V` an intersection of mirrors -/
def parFam : Set (Subgroup (combAut q)) := {H | ∃ X : Fl cs, kX s₁ X.1 = H}

theorem kX_le {X Y : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (hY : IsFlatX cs Y) : kX s₁ X ≤ kX s₁ Y ↔ Y ≤ X := by
  constructor
  · intro h x hx
    refine (mem_flat cs hX x).2 fun w hw => ?_
    have h1 : s₁ (gw cs D w 1) ∈ kX s₁ X := (mem_kX s₁).2 (by rw [MulEquiv.symm_apply_apply]; exact ⟨hw, rfl⟩)
    have h2 := (mem_kX s₁).1 (h h1)
    rw [MulEquiv.symm_apply_apply] at h2
    exact h2.1 x hx
  · intro h k hk
    rw [mem_kX] at hk ⊢
    exact ⟨fun x hx => hk.1 x (h hx), hk.2⟩

theorem kX_top : kX s₁ (⊤ : Submodule ℝ (B →₀ ℝ)) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun k hk => ?_
  rw [mem_kX] at hk
  have h1 : (s₁.symm k).1 = 1 := F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun x => by rw [map_one]; exact hk.1 x trivial)
  exact s₁.symm.injective (by rw [map_one]; exact Prod.ext h1 hk.2)

/-- **`l_F(W_X × 1) = codim X`.** Hand proof and fidelity: the head of the file. -/
theorem parabolic_length [Finite I] (X : Fl cs) : lenIn (parFam s₁) (kX s₁ X.1) = Fintype.card B - finrank ℝ X.1 := by
  have : Finite (combAut q) := inferInstance
  exact lenIn_codim (cs := cs) (kX s₁) (kX_top s₁) (fun X Y hX hY => kX_le s₁ hX hY) X

/-- **the family of the `W_X × 1` is stable under conjugation**: `g W_X g⁻¹ = W_{gX}`. Hand proof and fidelity: the head of the file. -/
theorem parabolic_stable (g : combAut q) (K : Subgroup (combAut q)) (hK : K ∈ parFam s₁) : K.map (MulAut.conj g).toMonoidHom ∈ parFam s₁ := by
  obtain ⟨X, rfl⟩ := hK
  let ρ := F16.CoxeterSystem.geometricRepresentation cs
  let u : W := (s₁.symm g).1
  have h1 : ∀ x, ρ u (ρ u⁻¹ x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have h2 : ∀ x, ρ u⁻¹ (ρ u x) = x := fun x => by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  obtain ⟨X, ⟨S, hS, hX⟩, h0, ht⟩ := X
  let Z : Submodule ℝ (B →₀ ℝ) := X.comap (ρ u⁻¹)
  have hu : ∀ x ∈ X, ρ u x ∈ Z := fun x hx => by
    change ρ u⁻¹ (ρ u x) ∈ X
    rw [h2]; exact hx
  have hZ : IsFlatX cs Z := ⟨(ρ u) '' S, by rintro _ ⟨β, hβ, rfl⟩; exact F19.Glue.geometricRepresentation_mem_roots cs u (hS hβ), fun x => by
    rw [Set.forall_mem_image]
    change ρ u⁻¹ x ∈ X ↔ _
    rw [hX]
    refine forall₂_congr fun β _ => ?_
    rw [← F16.Glue.geometricForm_geometricRepresentation cs u β (ρ u⁻¹ x)]
    change F16.CoxeterMatrix.geometricForm M (ρ u β) (ρ u (ρ u⁻¹ x)) = 0 ↔ _
    rw [h1]⟩
  have hZ0 : Z ≠ ⊥ := fun h => h0 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have h3 := hu x hx
    rw [h, Submodule.mem_bot] at h3
    rw [← h2 x, h3, map_zero])
  have hZt : Z ≠ ⊤ := fun h => ht (eq_top_iff.2 fun x _ => by
    have h3 : ρ u x ∈ Z := by rw [h]; trivial
    have h4 : ρ u⁻¹ (ρ u x) ∈ X := h3
    rwa [h2] at h4)
  refine ⟨⟨Z, hZ, hZ0, hZt⟩, ?_⟩
  ext k
  constructor
  · intro hk
    change k ∈ kX s₁ Z at hk
    rw [mem_kX] at hk
    refine ⟨g⁻¹ * k * g, ?_, by change g * (g⁻¹ * k * g) * g⁻¹ = k; group⟩
    change g⁻¹ * k * g ∈ kX s₁ X
    rw [mem_kX, map_mul, map_mul, map_inv]
    refine ⟨fun x hx => ?_, ?_⟩
    · change ρ (u⁻¹ * (s₁.symm k).1 * u) x = x
      rw [map_mul, map_mul]
      change ρ u⁻¹ (ρ (s₁.symm k).1 (ρ u x)) = x
      rw [show ρ (s₁.symm k).1 (ρ u x) = ρ u x from hk.1 _ (hu x hx), h2]
    · change (s₁.symm g).2⁻¹ * (s₁.symm k).2 * (s₁.symm g).2 = 1
      rw [hk.2, mul_one, inv_mul_cancel]
  · rintro ⟨k, hk, rfl⟩
    change k ∈ kX s₁ X at hk
    change g * k * g⁻¹ ∈ kX s₁ Z
    rw [mem_kX] at hk ⊢
    rw [map_mul, map_mul, map_inv]
    refine ⟨fun x hx => ?_, ?_⟩
    · change ρ (u * (s₁.symm k).1 * u⁻¹) x = x
      rw [map_mul, map_mul]
      change ρ u (ρ (s₁.symm k).1 (ρ u⁻¹ x)) = x
      rw [show ρ (s₁.symm k).1 (ρ u⁻¹ x) = ρ u⁻¹ x from hk.1 _ hx, h1]
    · change (s₁.symm g).2 * (s₁.symm k).2 * (s₁.symm g).2⁻¹ = 1
      rw [hk.2, mul_one, mul_inv_cancel]

end CONN.Small.Family
end
#print axioms CONN.Small.Family.parabolic_length
#print axioms CONN.Small.Family.parabolic_stable
