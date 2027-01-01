/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.GoodForm

@[expose] public section

/-!
# Odd levels in the ranks 3, 4 and 5

HAND PROOF. (1) `semi_le`: an injective conjugate-linear map from `S` to `T` is an injective real linear map, so `dim S ≤ dim T`. (2) `two_eig`: let `c` be a number that is not real. The conjugation of `V_ℂ` maps the eigenspace of `w ∈ W` for `c` into the eigenspace for the conjugate of `c`. These two spaces have the intersection `0`, so `2 dim ≤ dim V_ℂ`, the rank of `W`. (3) `two_dim`: a fixed space
that is not the complexification of a real space is in an eigenspace of an element of `W` for a number that is not real; so its dimension is at most half the rank.
(4) `row_eig`: assume that no such eigenspace has a dimension larger than 2. Then each fixed space of dimension `≥ 3` is real. The theorem `oddequivred_trace` then gives the equivariant homotopy equivalence from the statements on the fixed planes and on the real fixed spaces, which are proved in other files.
(5) `row_low`: in rank `≤ 5` the hypothesis of (4) follows from (2), as `2 dim ≤ 5`. (6) If `h ≥ 10` and `m ≥ 3`, then `m h + 2 ≥ 32` is larger than all the numbers of the list of excluded degrees. So the result holds for all odd `m ≥ 3`; the types `F₄` (`h = 12`) and `H₄` (`h = 30`) are examples.

FIDELITY. This is a support file. It states no printed result of the paper.  The theorem of Jacobinski (`JacobinskiSFC`) is a named hypothesis and is not proved here.
-/

set_option autoImplicit false


noncomputable section

namespace OddLow

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY N3Cor Topology Set N3REC N3RATL N3CANC N3LAT Fr1G3

open scoped TensorProduct

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

section real

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}

theorem cj_cj (x : ROTHOM.VC B) : L101EIG.cj B (L101EIG.cj B x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul z v => simp [L101EIG.cj]

/-- an injective conjugate-linear map does not raise the complex dimension of a subspace -/
theorem semi_le {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] (j : U →+ U) (hj : ∀ (c : ℂ) x, j (c • x) = (starRingEnd ℂ) c • j x) (hi : Function.Injective j)
    (S T : Submodule ℂ U) (h : ∀ x ∈ S, j x ∈ T) : Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  let J : S →ₗ[ℝ] T :=
    { toFun := fun x => ⟨j x.1, h x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add j x.1 y.1)
      map_smul' := fun r x => Subtype.ext (by
        change j ((r : ℂ) • x.1) = (r : ℂ) • j x.1
        rw [hj, Complex.conj_ofReal]) }
  have h1 := LinearMap.finrank_le_finrank_of_injective (f := J) fun x y e => Subtype.ext (hi (congrArg Subtype.val e))
  rw [finrank_real_of_complex, finrank_real_of_complex] at h1
  omega

/-- an eigenspace for a number that is not real has at most half the dimension -/
theorem two_eig (cs : CoxeterSystem M W) (w : W) (c : ℂ) (hc : (starRingEnd ℂ) c ≠ c) :
    2 * Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) c) ≤ Fintype.card B := by
  set T := LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w) with hT
  have hmem : ∀ x ∈ Module.End.eigenspace T c, L101EIG.cj B x ∈ Module.End.eigenspace T ((starRingEnd ℂ) c) := fun x hx => by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hT, ← L101EIG.cj_base, ← hT, hx, L101EIG.cj_smul]
  have hdis : Disjoint (Module.End.eigenspace T c) (Module.End.eigenspace T ((starRingEnd ℂ) c)) := by
    rw [Submodule.disjoint_def]
    intro x h1 h2
    rw [Module.End.mem_eigenspace_iff] at h1 h2
    have h3 : (c - (starRingEnd ℂ) c) • x = 0 := by rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm hc))
  have h1 := semi_le (L101EIG.cj B).toAddMonoidHom (fun c x => L101EIG.cj_smul c x) (fun x y (h : L101EIG.cj B x = L101EIG.cj B y) => by rw [← cj_cj x, h, cj_cj]) _ _ hmem
  have h2 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  have h3 : Module.finrank ℂ (ROTHOM.VC B) = Fintype.card B := by
    rw [Module.finrank_baseChange, Module.finrank_finsupp_self]
  rw [two_mul]
  exact (Nat.add_le_add_left h1 _).trans (h2.trans h3.le)

/-- **a fixed space that is not real has at most half the rank as dimension**, every finite `W`, every `m` -/
theorem two_dim {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (D : Set W) (H : Set (ℕ × W)) (h : ¬ L101EIG.IsRealSp (ROTLEV.EM cs χ m D H)) :
    2 * Module.finrank ℂ (ROTLEV.EM cs χ m D H) ≤ Fintype.card B := by
  obtain ⟨p, -, hc, hle⟩ := L101EIG.not_real cs χ m h
  exact (Nat.mul_le_mul_left 2 (Submodule.finrank_mono hle)).trans (two_eig cs p.2 _ hc)

end real

section rows

variable {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}

/-- **The reduction to eigenspaces**, every irreducible `W` of rank at least 3, odd `m ≥ 3`, `D = m h + 2` not in the list: if no element of `W` has an eigenspace of dimension 3 or more for a number `c` that is not real, `c^D = 1`,
then `CPF^(m)(W)` is `W × ℤ/D`-homotopy equivalent to `{f = 1}` for every good form `f` -/
theorem row_eig (hJac : JacobinskiSFC.{0}) (hI : IsIrreducible M) (h3 : 3 ≤ Fintype.card B)
    (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) (hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ))
    (he : ∀ (w : W) (c : ℂ), c ^ (m * χ.order + 2) = 1 → (starRingEnd ℂ) c ≠ c → Module.finrank ℂ (Module.End.eigenspace (LinearMap.baseChange ℂ (F16.CoxeterSystem.geometricRepresentation cs w)) c) ≤ 2)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E) (hL : IsVC (χ := χ) (m := m) L) (f : E → ℂ) [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) :
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) := by
  have hre : ∀ H : Subgroup (GD χ m), 3 ≤ ds H → L101EIG.IsRealSp (FS H) := fun H hd => by
    by_contra h
    obtain ⟨p, -, hc, hle⟩ := L101EIG.not_real cs χ m h
    have h1 : ds H ≤ 2 := (Submodule.finrank_mono hle).trans (he p.2 _ (L101EIG.val_pow cs χ m p.1) hc)
    omega
  exact oddequivred_trace A hJac hA hI (by omega) hL hf nd
    (fun H hc hd => Fr1Pr.oddplanes B W M cs hI χ m (by omega) ho A hA E L hL f hf nd H hc hd (o1planes E8SphFree.springerEigen B W M cs hI h3 χ m hm ho hD E L hL f hf nd H hc hd))
    (fun H hc hd => Fr1Norm.oddeichall_true B W M cs hI h3 χ m hm ho A hA H hc (hre H hd) hd)
    fun H hc hd => Fr1Eich.tracereal_true B W M cs hI χ m hm ho A hA H hc (hre H hd) hd

/-- **The row in rank 3, 4, 5**, one argument for every type: odd `m ≥ 3`, `D = m h + 2` not in the list (for these ranks: not 20 and not 30) -/
theorem row_low (hJac : JacobinskiSFC.{0}) (hI : IsIrreducible M) (h3 : 3 ≤ Fintype.card B) (h5 : Fintype.card B ≤ 5)
    (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) (hD : m * χ.order + 2 ∉ ({2, 4, 6, 8, 12, 20, 30} : Finset ℕ))
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A) [GInv (GD χ m) (KA A)] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
    (L : ROTHOM.VC B ≃ₗ[ℂ] E) (hL : IsVC (χ := χ) (m := m) L) (f : E → ℂ) [Iv (GD χ m) f] (hf : PolF (m * χ.order + 2) f) (nd : ∀ x, x ≠ 0 → fderiv ℂ f x ≠ 0) :
    GEquiv (GD χ m) (HXP3T95HT.R (KA A)) (Lv f) :=
  row_eig hJac hI h3 W cs χ m hm ho hD (fun w c _ hc => by have := two_eig cs w c hc; omega) A hA E L hL f hf nd

/-- ODDEQ in rank 3, 4, 5 if `h ≥ 10` (then `D ≥ 32`) -/
theorem oddeq_low (hJac : JacobinskiSFC.{0}) (hI : IsIrreducible M) (h3 : 3 ≤ Fintype.card B) (h5 : Fintype.card B ≤ 5)
    (hh : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), 10 ≤ χ.order) : ODDEQ M := by
  intro W _ _ cs χ m hm ho A hA _ E _ _ _ _ _ L hL f _ hf nd
  have h1 := Nat.mul_le_mul hm (hh W cs χ)
  exact row_low hJac hI h3 h5 W cs χ m hm ho (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) A hA E L hL f hf nd

/-- **The full row in rank 3, 4, 5 if `h ≥ 10`**: the action, the unitary model and the good form exist -/
theorem full_low (hJac : JacobinskiSFC.{0}) (hI : IsIrreducible M) (h3 : 3 ≤ Fintype.card B) (h5 : Fintype.card B ≤ 5)
    (hh : ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs), 10 ≤ χ.order) : Fr1Oj.ODDEQFULL M := Fr1Oj.full_of hI (oddeq_low hJac hI h3 h5 hh)

/-- **The full row for `F₄`**, one cited theorem: Jacobinski -/
theorem full_f4 (hJac : JacobinskiSFC.{0}) : Fr1Oj.ODDEQFULL CoxeterMatrix.F₄ :=
  full_low hJac L85Row.TF4.irr (by simp) (by simp) fun W _ _ cs χ => by rw [L85Row.TF4.order cs χ]; norm_num

/-- **The full row for `H₄`**, one cited theorem: Jacobinski -/
theorem full_h4 (hJac : JacobinskiSFC.{0}) : Fr1Oj.ODDEQFULL CoxeterMatrix.H₄ :=
  full_low hJac L85Row.TH4.irr (by simp) (by simp) fun W _ _ cs χ => by rw [L85Row.TH4.order cs χ]; norm_num

end rows

end OddLow

end
