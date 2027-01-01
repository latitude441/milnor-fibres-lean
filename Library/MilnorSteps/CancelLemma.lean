/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorSteps.TwoFreeSummands

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Lemma 7.9.

HAND PROOF

Lemma 7.9. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

Let $q\ge1$ and let $e$ be the last basis vector of $\Lambda^q$. The last coordinate of $\Phi^{-1}$ is a $\Lambda$-map $K'\oplus\Lambda^q\to\Lambda$ with the value $1$ at $\Phi(e)$. We apply Lemma 7.8 to $\Phi(e)$, where the three copies of $\Lambda$ are the two in $K'$ and the last one in $\Lambda^q$. So there is a product $\Theta$ of shears of $K'\oplus\Lambda^q$ with $\Theta\Phi(e)=e$. We divide by $\Lambda e$ on both sides and get an isomorphism $K\oplus\Lambda^{q-1}\to K'\oplus\Lambda^{q-1}$. Its component $K\to K'$ differs from $\varphi$ by a component of $(\Theta-1)\Phi$, so by a map that factors through a free module of finite rank. After $q$ steps we have an isomorphism $\varphi+\beta\alpha$ with $\alpha\colon K\to\Lambda^r$ and $\beta\colon\Lambda^r\to K'$. We extend each component $\alpha_i$ of $\alpha$ to $F$. The coefficient of $1$ in $\alpha_i$ is an additive map $K\to\Z$. As $F/K$ is free over $\Z$, it extends to an additive map $\lambda_i\colon F\to\Z$. The map $y\mapsto\sum_\nu\lambda_i(\nu^{-1}y)\nu$ is a $\Lambda$-map that extends $\alpha_i$. With the extension $\widetilde\alpha$ of $\alpha$ put $\vartheta=\beta\widetilde\alpha$.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLUNI.cancel_target` (Lemma 7.9). "`F/K` is torsion free" is written out. The first pivot of the proof is that of Lemma 7.8.
  AI reader verdict: SAME as the printed statement 7.9: The same hypotheses and the same map theta from F to K'. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

set_option autoImplicit false

set_option maxHeartbeats 1000000

noncomputable section

namespace PLUNI

open Function PLZ4

open scoped MonoidAlgebra

section reach

variable {R K F D : Type} [Ring R] [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [AddCommGroup D] [Module R D] {j : K →ₗ[R] F}

/-- `NoJac.Reach j v w`: an automorphism `T` of `D` with `T w = v` such that `T i - i` extends along `j` for each `i : K → D`. The inverse has the same property:
`T⁻¹ i - i = -(T - 1)(T⁻¹ i)`. -/
theorem reach_symm {v w : D} (h : NoJac.Reach j v w) : NoJac.Reach j w v := by
  obtain ⟨T, ht, H⟩ := h
  refine ⟨T.symm, by rw [← ht, LinearEquiv.symm_apply_apply], fun i => ?_⟩
  obtain ⟨d, hd⟩ := H (T.symm.toLinearMap ∘ₗ i)
  refine ⟨-d, fun x => ?_⟩
  have h1 : T (T.symm (i x)) = T.symm (i x) + d (j x) := hd x
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [LinearMap.neg_apply]
  exact eq_add_neg_of_add_eq h1.symm

end reach

section step

variable {R K F Y : Type} [Ring R] [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [AddCommGroup Y] [Module R Y] {j : K →ₗ[R] F}

/-- division by the last basis vector: an isomorphism `H : A ⊕ R → B ⊕ R` with `H(0,1) = (0,1)` induces `A → B`, `a ↦ (H(a,0)).1`, and this is an isomorphism -/
theorem corner_equiv {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (H : (A × R) ≃ₗ[R] (B × R)) (h : H (0, 1) = (0, 1)) :
    ∃ E : A ≃ₗ[R] B, ∀ a, E a = (H (a, 0)).1 := by
  have key : ∀ {A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (H : (A × R) ≃ₗ[R] (B × R)), H (0, 1) = (0, 1) →
      ∀ x : A × R, (H (x.1, 0)).1 = (H x).1 := by
    intro A B _ _ _ _ H h x
    have e : x = (x.1, 0) + x.2 • ((0, 1) : A × R) := Prod.ext (by simp) (by simp)
    conv_rhs => rw [e, map_add, map_smul, h]
    simp
  have hs : H.symm (0, 1) = (0, 1) := by rw [← h, H.symm_apply_apply]
  let c : A →ₗ[R] B := LinearMap.fst R B R ∘ₗ H.toLinearMap ∘ₗ LinearMap.inl R A R
  let c' : B →ₗ[R] A := LinearMap.fst R A R ∘ₗ H.symm.toLinearMap ∘ₗ LinearMap.inl R B R
  have hl : LeftInverse c' c := fun a => by
    change (H.symm ((H (a, 0)).1, 0)).1 = a
    rw [key H.symm hs, H.symm_apply_apply]
  have hr : RightInverse c' c := fun b => by
    change (H ((H.symm (b, 0)).1, 0)).1 = b
    rw [key H h, H.apply_symm_apply]
  exact ⟨LinearEquiv.ofBijective c ⟨hl.injective, hr.surjective⟩, fun _ => rfl⟩

/-- `A ⊕ R^(b+1) = (A ⊕ R^b) ⊕ R`, the last copy apart -/
def unpack (R A : Type) [Ring R] [AddCommGroup A] [Module R A] (b : ℕ) : (A × (Fin (b + 1) → R)) ≃ₗ[R] ((A × (Fin b → R)) × R) :=
  ((LinearEquiv.refl R A).prodCongr ((N3LAT.finAdd R b 1).symm.trans ((LinearEquiv.refl R (Fin b → R)).prodCongr (LinearEquiv.funUnique (Fin 1) R R)))).trans
    (LinearEquiv.prodAssoc R A (Fin b → R) R).symm

theorem unpack_zero (b : ℕ) (x : K) : unpack R K b (x, 0) = ((x, 0), 0) := by
  have h : ((N3LAT.finAdd R b 1).symm.trans ((LinearEquiv.refl R (Fin b → R)).prodCongr (LinearEquiv.funUnique (Fin 1) R R))) 0 = 0 := map_zero _
  exact congrArg (fun z : (Fin b → R) × R => ((x, z.1), z.2)) h

/-- **one step of the cancellation, with the summand on the target side**: from `Φ : K ⊕ R^(b+1) ≅ Y ⊕ R^(b+1)` to `E : K ⊕ R^b ≅ Y ⊕ R^b`; the component `K → Y` changes by the restriction of a map on `F` -/
theorem peel_target (b : ℕ) (hs : NoJac.Short R) (hj : NoJac.Extends j) (h : NoJac.Two R Y) (Φ : (K × (Fin (b + 1) → R)) ≃ₗ[R] (Y × (Fin (b + 1) → R))) :
    ∃ (E : (K × (Fin b → R)) ≃ₗ[R] (Y × (Fin b → R))) (d : F →ₗ[R] Y), ∀ x : K, (E (x, 0)).1 = (Φ (x, 0)).1 + d (j x) := by
  let A := K × (Fin b → R)
  let B := Y × (Fin b → R)
  let Ψ : (A × R) ≃ₗ[R] (B × R) := (unpack R K b).symm.trans (Φ.trans (unpack R Y b))
  let L : (B × R) →ₗ[R] Y := LinearMap.fst R Y (Fin b → R) ∘ₗ LinearMap.fst R B R
  let i : K →ₗ[R] (B × R) := Ψ.toLinearMap ∘ₗ LinearMap.inl R A R ∘ₗ LinearMap.inl R K (Fin b → R)
  have hi : ∀ x, L (i x) = (Φ (x, 0)).1 := fun x => by
    change (unpack R Y b (Φ ((unpack R K b).symm ((x, 0), 0)))).1.1 = (Φ (x, 0)).1
    rw [← unpack_zero (R := R) b x, LinearEquiv.symm_apply_apply]; rfl
  let f : (B × R) →ₗ[R] R := LinearMap.snd R A R ∘ₗ Ψ.symm.toLinearMap
  have hf : f (Ψ (0, 1)) = 1 := by
    change (Ψ.symm (Ψ (0, 1))).2 = 1
    rw [LinearEquiv.symm_apply_apply]
  obtain ⟨T, ht, hc⟩ := reach_symm (NoJac.straighten hs hj (h.prod (Fin b → R)) (Ψ (0, 1)) f hf)
  obtain ⟨E, he⟩ := corner_equiv (Ψ.trans T) ht
  obtain ⟨d, hd⟩ := hc i
  refine ⟨E, L ∘ₗ d, fun x => ?_⟩
  rw [he]
  change L (T (i x)) = (Φ (x, 0)).1 + L (d (j x))
  rw [hd, map_add, hi]

/-- the cancellation for a ring with the two pivots and an inclusion `j : K → F` along which linear forms extend -/
theorem destab_target (hs : NoJac.Short R) (hj : NoJac.Extends j) (h : NoJac.Two R Y) (b : ℕ) (Φ : (K × (Fin b → R)) ≃ₗ[R] (Y × (Fin b → R))) :
    ∃ δ : F →ₗ[R] Y, Bijective fun x : K => (Φ (x, 0)).1 + δ (j x) := by
  induction b with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [LinearMap.zero_apply, add_zero]
    constructor
    · intro x y h
      exact congrArg Prod.fst (Φ.injective (Prod.ext h (funext fun i => Fin.elim0 i) : Φ (x, 0) = Φ (y, 0)))
    · intro y
      obtain ⟨⟨x, r⟩, he⟩ := Φ.surjective (y, 0)
      obtain rfl : r = 0 := funext fun i => Fin.elim0 i
      exact ⟨x, congrArg Prod.fst he⟩
  | succ b ih =>
    obtain ⟨E, d, he⟩ := peel_target b hs hj h Φ
    obtain ⟨δ, hδ⟩ := ih E
    refine ⟨d + δ, ?_⟩
    convert hδ using 2 with x
    rw [he, LinearMap.add_apply, add_assoc]

end step

section group

variable {Γ : Type} [Group Γ] [Finite Γ]

theorem cancel_target {F K' : Type} [AddCommGroup F] [Module ℤ[Γ] F] [Module.Free ℤ[Γ] F] [Module.Finite ℤ[Γ] F] [AddCommGroup K'] [Module ℤ[Γ] K']
    (K : Submodule ℤ[Γ] F) (hFK : ∀ (n : ℤ) (z : F ⧸ K), n ≠ 0 → n • z = 0 → z = 0)
    (_hK : Module.Free ℤ K ∧ Module.Finite ℤ K) (_hK' : Module.Free ℤ K' ∧ Module.Finite ℤ K') (_hr : Module.finrank ℤ K = Module.finrank ℤ K')
    (q : ℕ) (Φ : (K × (Fin q → ℤ[Γ])) ≃ₗ[ℤ[Γ]] (K' × (Fin q → ℤ[Γ]))) (h2 : TwoFree ℤ[Γ] K') :
    ∃ ϑ : F →ₗ[ℤ[Γ]] K', ∃ e : K ≃ₗ[ℤ[Γ]] K', ∀ x : K, e x = (Φ (x, 0)).1 + ϑ x := by
  classical
  have := Fintype.ofFinite Γ
  have : Module.Finite ℤ F := by
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' ℤ[Γ] F
    exact Module.Finite.of_surjective g.toAddMonoidHom.toIntLinearMap hg
  have hj : Injective (K.subtype : K →ₗ[ℤ[Γ]] F) := K.injective_subtype
  have hx : NoJac.Extends (K.subtype : K →ₗ[ℤ[Γ]] F) := NoJac.extends_primitive _ hj fun n hn z ⟨x, h⟩ => by
    have h3 : n • (Submodule.Quotient.mk z : F ⧸ K) = 0 := by
      rw [← Submodule.Quotient.mk_smul, ← h]; exact (Submodule.Quotient.mk_eq_zero K).2 x.2
    exact ⟨⟨z, (Submodule.Quotient.mk_eq_zero K).1 (hFK n _ hn h3)⟩, rfl⟩
  obtain ⟨δ, hδ⟩ := destab_target (NoJac.short_integral Γ) hx ((twoFree_iff_two _ _).1 h2) q Φ
  let g : K →ₗ[ℤ[Γ]] K' := (LinearMap.fst _ _ _).comp (Φ.toLinearMap.comp (LinearMap.inl _ _ _)) + δ.comp K.subtype
  exact ⟨δ, LinearEquiv.ofBijective g hδ, fun x => rfl⟩

theorem twoFree_of_pairing {M : Type} [AddCommGroup M] [Module ℤ[Γ] M] (w₁ w₂ : M) (t₁ t₂ : M →+ ℤ) (r₁ r₂ : Γ) (ε₁ ε₂ : ℤˣ)
    (h₁ : ∀ ν : Γ, t₁ ((MonoidAlgebra.single ν 1 : ℤ[Γ]) • w₁) = open Classical in if ν = r₁ then (ε₁ : ℤ) else 0)
    (h₂ : ∀ ν : Γ, t₂ ((MonoidAlgebra.single ν 1 : ℤ[Γ]) • w₂) = open Classical in if ν = r₂ then (ε₂ : ℤ) else 0)
    (h₀ : ∀ ν : Γ, t₂ ((MonoidAlgebra.single ν 1 : ℤ[Γ]) • w₁) = 0) : TwoFree ℤ[Γ] M := by
  classical
  have := Fintype.ofFinite Γ
  let σ : Γ → ℤ[Γ] := fun ν => MonoidAlgebra.single ν 1
  have σm : ∀ (μ ν : Γ) (x : M), σ μ • σ ν • x = σ (μ * ν) • x := fun μ ν x => by
    rw [smul_smul]; exact congrArg (· • x) ((MonoidAlgebra.single_mul_single ..).trans (by rw [one_mul]))
  have σz : ∀ (μ : Γ) (n : ℤ) (x : M), σ μ • n • x = n • σ μ • x := fun μ n x => smul_comm _ _ _
  have sq : ∀ ε : ℤˣ, (ε : ℤ) * ε = 1 := fun ε => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have ev : ∀ (t : M →+ ℤ) (w : M) (r : Γ) (ε : ℤˣ), (∀ ν : Γ, t (σ ν • w) = if ν = r then (ε : ℤ) else 0) → ∀ ν : Γ, t (σ ν • (ε : ℤ) • σ r • w) = if ν = 1 then 1 else 0 := by
    intro t w r ε h ν
    rw [σz, σm, map_zsmul, h, smul_eq_mul]
    by_cases hν : ν = 1
    · subst hν; simp [sq]
    · rw [ite_eq_right hν, ite_eq_right (fun e => hν (mul_eq_right.1 e)), mul_zero]
  let a : M := (ε₁ : ℤ) • σ r₁ • w₁
  let b₀ : M := (ε₂ : ℤ) • σ r₂ • w₂
  have a1 : ∀ ν, t₁ (σ ν • a) = if ν = 1 then 1 else 0 := ev t₁ w₁ r₁ ε₁ h₁
  have a2 : ∀ ν, t₂ (σ ν • a) = 0 := fun ν => by
    change t₂ (σ ν • (ε₁ : ℤ) • σ r₁ • w₁) = 0
    rw [σz, σm, map_zsmul, h₀, smul_zero]
  have b2 : ∀ ν, t₂ (σ ν • b₀) = if ν = 1 then 1 else 0 := ev t₂ w₂ r₂ ε₂ h₂
  let b : M := b₀ - ∑ μ : Γ, t₁ (σ μ⁻¹ • b₀) • σ μ • a
  have bs : ∀ (t : M →+ ℤ) ν, t (σ ν • b) = t (σ ν • b₀) - ∑ μ : Γ, t₁ (σ μ⁻¹ • b₀) * t (σ (ν * μ) • a) := fun t ν => by
    change t (σ ν • (b₀ - ∑ μ : Γ, t₁ (σ μ⁻¹ • b₀) • σ μ • a)) = _
    rw [smul_sub, map_sub, Finset.smul_sum, map_sum]
    refine congrArg (t (σ ν • b₀) - ·) (Finset.sum_congr rfl fun μ _ => ?_)
    rw [σz, σm, map_zsmul, smul_eq_mul]
  have b1' : ∀ ν, t₁ (σ ν • b) = 0 := fun ν => by
    rw [bs, Finset.sum_eq_single ν⁻¹, a1, ite_eq_left (mul_inv_cancel ν), mul_one, inv_inv, sub_self]
    · intro μ _ hμ
      rw [a1, ite_eq_right (fun e => hμ (eq_inv_of_mul_eq_one_right e)), mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have b2' : ∀ ν, t₂ (σ ν • b) = if ν = 1 then 1 else 0 := fun ν => by
    rw [bs, Finset.sum_eq_zero fun μ _ => by rw [a2, mul_zero], sub_zero, b2]
  refine twoFree_iff.2 ⟨![a, b], ![t₁, t₂], fun i j n => ?_⟩
  fin_cases i <;> fin_cases j
  · refine (a1 n).trans ?_; simp
  · refine (b1' n).trans ?_; simp
  · refine (a2 n).trans ?_; simp
  · refine (b2' n).trans ?_; simp

/-- **The free-summand statement of line-3, Lemma 2, as algebra.** `C ≤ Γ` is the group of the scalars (`μ_D` in the text). The named hypotheses are the topological input:
* `hdisj` (the translates of the small ball by the elements outside `C` are disjoint from it): `t_i(ν w_j) = 0` for all `ν ∉ C`, all `i, j`;
* `hT2`, `hT3` (condition (1) of the text): there is exactly one `r` in `C` with `t₁(r w₁) = ±1`, and `t₁(r' w₁) = 0` for the other `r'` in `C`; the same for `t₂`, `w₂`;
* `hT31` (condition (1)): `t₂(r w₁) = 0` for all `r` in `C`.
Conclusion: `M` has a direct summand isomorphic to `(ℤΓ)²`.
HAND PROOF. For `ν ∉ C` all values are `0` by `hdisj`, so the hypotheses of `twoFree_of_pairing` hold for all `ν` in `Γ`. QED
FIDELITY. `M` is `K_Y = H_{s-1}(Y_E; ℤ)` in the text, `t₁, t₂` the intersection numbers with the closed oriented submanifolds `T_2, T_3`. The text asks (1) for `<T, r w>` with `r` in `μ_D`, as here.
What is not in Lean: that such submanifolds and spheres exist at an A₃ point (parts (a) to (e) of the text). -/
theorem twoFree_of_local {M : Type} [AddCommGroup M] [Module ℤ[Γ] M] (C : Subgroup Γ) (w : Fin 2 → M) (t : Fin 2 → (M →+ ℤ))
    (hdisj : ∀ ν ∉ C, ∀ i j, t i ((MonoidAlgebra.single ν 1 : ℤ[Γ]) • w j) = 0)
    (hT2 : ∃ r ∈ C, (t 0 ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w 0) = 1 ∨ t 0 ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w 0) = -1) ∧
      ∀ r' ∈ C, r' ≠ r → t 0 ((MonoidAlgebra.single r' 1 : ℤ[Γ]) • w 0) = 0)
    (hT3 : ∃ r ∈ C, (t 1 ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w 1) = 1 ∨ t 1 ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w 1) = -1) ∧
      ∀ r' ∈ C, r' ≠ r → t 1 ((MonoidAlgebra.single r' 1 : ℤ[Γ]) • w 1) = 0)
    (hT31 : ∀ r ∈ C, t 1 ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w 0) = 0) : TwoFree ℤ[Γ] M := by
  classical
  have key : ∀ i : Fin 2, (∃ r ∈ C, (t i ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w i) = 1 ∨ t i ((MonoidAlgebra.single r 1 : ℤ[Γ]) • w i) = -1) ∧
      ∀ r' ∈ C, r' ≠ r → t i ((MonoidAlgebra.single r' 1 : ℤ[Γ]) • w i) = 0) →
      ∃ (r : Γ) (ε : ℤˣ), ∀ ν : Γ, t i ((MonoidAlgebra.single ν 1 : ℤ[Γ]) • w i) = if ν = r then (ε : ℤ) else 0 := by
    rintro i ⟨r, _, h1, h2⟩
    have h3 : ∀ ν, ν ≠ r → t i ((MonoidAlgebra.single ν 1 : ℤ[Γ]) • w i) = 0 := fun ν hν => by
      by_cases hC : ν ∈ C
      · exact h2 ν hC hν
      · exact hdisj ν hC i i
    rcases h1 with h1 | h1
    · refine ⟨r, 1, fun ν => ?_⟩
      by_cases hν : ν = r
      · subst hν; simpa using h1
      · rw [ite_eq_right hν, h3 ν hν]
    · refine ⟨r, -1, fun ν => ?_⟩
      by_cases hν : ν = r
      · subst hν; simpa using h1
      · rw [ite_eq_right hν, h3 ν hν]
  obtain ⟨r₁, ε₁, k1⟩ := key 0 hT2
  obtain ⟨r₂, ε₂, k2⟩ := key 1 hT3
  refine twoFree_of_pairing (w 0) (w 1) (t 0) (t 1) r₁ r₂ ε₁ ε₂ (fun ν => ?_) (fun ν => ?_) fun ν => ?_
  · convert k1 ν
  · convert k2 ν
  · by_cases hC : ν ∈ C
    · exact hT31 ν hC
    · exact hdisj ν hC 1 0

end group

section top

open N3LAT

variable {N : Type} [Group N] [Fintype N]

/-- **The correction on the top cells, with two regular summands on the target side**: `NoJac.top_alg_2` with `Reg2` for `KY` in place of `KX`. `F` is free over `ℤN` of rank `t`, `jX : KX → F` is injective with
a pure image, `KY` is torsion free and finitely generated, `Φ : KX ⊕ (ℤN)^b ≅ KY ⊕ (ℤN)^c` has the component `fK`, and `KX`, `KY` have the same rank. If `KY` has two free summands, then
`fK + δ jX` is bijective for some `δ : F → KY`.
HAND PROOF. By the ranks over `ℤ`, `b = c`. A linear form on `KX` extends to `F`, because `F / jX(KX)` is torsion free. So `destab_target` applies. QED
FIDELITY. It is lem:cancel for an injective map `jX` in place of an inclusion, with the summand on the side of `KY`; the ranks `b`, `c` of the two free parts may be different letters. -/
theorem top_alg_target {F KX KY : Type} [AddCommGroup F] [Module ℤ[N] F] [AddCommGroup KX] [Module ℤ[N] KX] [AddCommGroup KY]
    [Module ℤ[N] KY] (t : ℕ) (eF : F ≃ₗ[ℤ[N]] (Fin t → ℤ[N])) (jX : KX →ₗ[ℤ[N]] F) (hj : Injective jX)
    (hprim : ∀ n : ℤ, n ≠ 0 → ∀ z, (∃ x, jX x = n • z) → ∃ x, jX x = z) (hKY : TF KY) [Module.Finite ℤ KY] (fK : KX →ₗ[ℤ[N]] KY) {b c : ℕ}
    (Φ : (KX × (Fin b → ℤ[N])) ≃ₗ[ℤ[N]] (KY × (Fin c → ℤ[N]))) (hΦ : ∀ x, (Φ (x, 0)).1 = fK x) (hrank : Module.finrank ℤ KX = Module.finrank ℤ KY)
    (h2 : Fr1Eich.Reg2 N KY) : ∃ δ : F →ₗ[ℤ[N]] KY, Bijective fun x => fK x + δ (jX x) := by
  classical
  have : Module.Finite ℤ F := Module.Finite.equiv eF.symm.toAddEquiv.toIntLinearEquiv
  have : Module.Free ℤ F := Module.Free.of_equiv eF.symm.toAddEquiv.toIntLinearEquiv
  have hbc : b = c := by
    have hKXf : Module.Finite ℤ KX := Module.Finite.of_injective jX.toAddMonoidHom.toIntLinearMap hj
    have hKXt : TF KX := fun n z hn hz => hj (by
      rw [map_zero]
      have h1 : n • jX z = 0 := by rw [← map_zsmul, hz, map_zero]
      exact (smul_eq_zero.1 h1).resolve_left hn)
    have := hKXt.free
    have := hKY.free
    have e1 := Φ.toAddEquiv.toIntLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, hrank, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at e1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at e1
    exact Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := ℤ) (M := ℤ[N])) (Nat.add_left_cancel e1)
  subst hbc
  obtain ⟨δ, hd⟩ := destab_target (NoJac.short_integral N) (NoJac.extends_primitive jX hj hprim) (NoJac.two_of_reg2 h2) b Φ
  exact ⟨δ, by simpa only [hΦ] using hd⟩

end top

end PLUNI

end
