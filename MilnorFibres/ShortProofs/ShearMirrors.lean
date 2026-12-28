/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorSteps.Tilt

/-!
# The text before Lemma A.11: the shears keep the mirrors, and the group of rotations

PRINTED TEXT. "For $t\in\R$ let $\sigma'_t(z)$ be the point of $\St(A)$, for $A$ at $z$, with $Q^A(\sigma'_tz)=Q^A(z)+\ii t\Re Q^A(z)$. [...] Let $\sigma_t=\zeta^{-1}\sigma'_{-t}\zeta$. [...] Both are one-parameter groups of homeomorphisms of $\cM$, and by Lemma A.9 they keep each mirror. [...]
This defines a one-parameter group $\varrho_t$, $t\in\R$, of homeomorphisms of $\cM$ that is holomorphic on $\cM^\circ$, keeps the mirrors, and commutes with $W$ and with scaling, and $\overline{\varrho_t(\overline z)}=\varrho_{-t}(z)$. By the same uniqueness of paths, and a limit argument at the boundary, (rotstar) if $e^{\ii t'}Q^A(z)\in(\R_{\ge0}+\ii\R)^A$ for all $t'$ between $0$ and $t$, $|t|<\pi/2$,
then $\varrho_tz\in\St(A)$ and $Q^A(\varrho_tz)=e^{\ii t}Q^A(z)$. We have $\varrho_{\pi/2}=\zeta$."

HAND PROOF. (1) Shears. Let `σ'` have the printed property. For `w ∈ W` and `z ∈ St(A)` the point `wz` is in `St(wA)` with `Q^(wA)(wz) = Q^A(z)`. So `w σ'_t(z)` and `σ'_t(wz)` are two points of `St(wA)` with the same coordinates, and they are equal: `σ'_t` commutes with `W`. A mirror is the fixed set of the reflection `w` in its root.
If `wz = z`, then `w σ'_t(z) = σ'_t(z)`, and the converse holds because `σ'_t` is one-to-one. The multiplication by `ζ` commutes with `W`, so `σ_t = ζ⁻¹σ'_(-t)ζ` commutes with `W`, and it keeps the mirrors for the same reason. This replaces the use of Lemma A.9 in the print.
(2) Rotations. The library has the group `ϱ` with all listed properties but the holomorphy (`PLZ5.rotation`). It is built from a period map `Φ : V_C → 𝓜`: `ϱ_t = Φ ∘ e^(it/κ) ∘ Φ⁻¹`, `κ = D/2`. Let `z₀` be regular, `z₁ = ϱ_t(z₀)`, `x₀ = Φ⁻¹(z₀)`. There are flat charts `c` at `z₀` and `c'` at `z₁` such that the components of `G = c ∘ Φ` near `x₀` and of `G' = c' ∘ Φ`
near `e^(it/κ)x₀` are solutions of the system of the level `m`, and those of `G` span all solutions near `x₀`. The system is invariant under the multiplication by numbers, so the components of `x ↦ G'(e^(it/κ)x)` are solutions near `x₀`, and they are linear combinations of the components of `G`, with complex coefficients. So `c'(ϱ_t(z)) = L c(z)` near `z₀` with a complex linear map `L`.

FIDELITY. `𝓜` is written as the pairs (real part, imaginary part) of vectors of `V`. `Stc A` is `St(A)`, `QU A z` is `Q^A(z)`, `ze` is the multiplication by `ζ`, `OnM M b z` says that `z` is on the mirror of the root `b`, `OnMir cs z` that it is on some mirror, `wL cs w` is the action of `w`.
`shears_keep`: `S` is any family of homeomorphisms with the printed property of `σ'`, `Sd` any family with `ζ σ_t = σ'_(-t) ζ`; both commute with `W` and keep each mirror. That such families exist, are unique and are continuous one-parameter groups is `ShearProduct.shear_product`; the existence is not repeated here.
`rotation_group`: there is exactly one group `ϱ` with the properties `IsRot` (one-parameter group of homeomorphisms, continuous in `(t, z)`, (rotstar), commutes with `W` and with the positive scaling, keeps each mirror, the rule for the conjugation, `ϱ_(π/2) = ζ`), and it is holomorphic on the regular part.
`FCh χ st m z₀ c`: `c` is a flat chart at `z₀`, a homeomorphism of a neighbourhood onto an open set of `C^n`, such that on each star `St(A)` the coordinates of `c` and the numbers `Q^A_a` are real linear combinations of one another. These charts give the complex structure of `𝓜°` (Lemma A.10).
"Holomorphic on `𝓜°`" is stated so: `ϱ_t` keeps the regular part, and for each `t` and each regular `z₀` there are flat charts at `z₀` and at `ϱ_t(z₀)` in which `ϱ_t` is near `z₀` a complex linear map. This is more than holomorphic. No other hypothesis; `W` is any finite irreducible Coxeter group and `m ≥ 2`.

Reader verdicts:
- `MilnorFibres.ShearMirrors.shears_keep`: SAME, Section A.6, the shears keep each mirror: Both shears keep each mirror, and they commute with W. The shears are premises; `MilnorFibres.ShearProduct.shear_product` gives their existence.
- `MilnorFibres.ShearMirrors.rotation_group`: WEAKER, Section A.6, the group of rotations: Missing: Q(rho_t z) = e^(it) Q(z) for every t along the continued chart (`MilnorFibres.FlatSymmetries.rotation_continued` gives it), and the product of shears that defines rho_t (`MilnorFibres.ShearProduct.shear_product` gives it). All other properties are there, and the uniqueness.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
open Topology Filter
namespace MilnorFibres.ShearMirrors
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN EXTENDM PLZ5
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec

/-- two points of one star with the same flat coordinates are equal -/
theorem star_ext (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    {A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {x y : (B →₀ ℝ) × (B →₀ ℝ)} (hx : x ∈ Stc χ st m A) (hy : y ∈ Stc χ st m A) (h : ∀ a ∈ A, QU χ st m A x a = QU χ st m A y a) : x = y := by
  obtain ⟨p, -, -, p3⟩ := pt_ex hM χ hm2 hst (stc_fac hM χ hm2 hst hx)
  have h0 : ∀ a : A, 0 ≤ (QU χ st m A y a).re := fun a => by rw [QU_re']; exact (MP hM χ hm2 hst).psi0 y a
  exact (p3 x hx ⟨fun a => QU χ st m A y a, h0⟩ fun a => h a a.2).trans (p3 y hy ⟨fun a => QU χ st m A y a, h0⟩ fun a => rfl).symm

/-- a one-to-one map that commutes with `W` keeps each mirror -/
theorem keep_of_comm {F : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)} (hF : Function.Injective F) (h : ∀ (w : W) z, F (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (F z)) {b : B →₀ ℝ} (hb : IsRoot cs b) (z) :
    OnM M b (F z) ↔ OnM M b z := by
  obtain ⟨w, -, -, h1⟩ := onM_fix hb
  rw [h1, h1, ← h, hF.eq_iff]

/-- **the shears commute with `W` and keep each mirror** -/
theorem shears_keep (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (S Sd : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)))
    -- `Q^A(σ'_t z) = Q^A(z) + i t Re Q^A(z)` for each facet `A` at `z`
    (hS : ∀ (t : ℝ) A z, z ∈ Stc χ st m A → S t z ∈ Stc χ st m A ∧ ∀ a ∈ A, QU χ st m A (S t z) a = QU χ st m A z a + Complex.I * t * (QU χ st m A z a).re)
    -- `ζ σ_t = σ'_(-t) ζ`
    (hSd : ∀ t z, ze χ m (Sd t z) = S (-t) (ze χ m z)) :
    ∀ t : ℝ, ((∀ (w : W) z, S t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (S t z)) ∧ ∀ b, IsRoot cs b → ∀ z, OnM M b (S t z) ↔ OnM M b z) ∧
      (∀ (w : W) z, Sd t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (Sd t z)) ∧ ∀ b, IsRoot cs b → ∀ z, OnM M b (Sd t z) ↔ OnM M b z := by
  classical
  obtain ⟨ro, hR, -⟩ := rotation cs hM χ m hm2 st hst
  have hz : ∀ (w : W) z, ze χ m (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (ze χ m z) := fun w z => by rw [← hR.zeta, hR.grp, hR.zeta]
  have hzi : Function.Injective (ze χ m : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) := fun x y h => by
    rw [← hR.zeta, ← hR.zeta] at h; exact (ro _).injective h
  have c1 : ∀ t (w : W) z, S t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (S t z) := fun t w z => by
    obtain ⟨A, hA⟩ := stc_ex hM χ hm2 hst z
    obtain ⟨a1, a2⟩ := ENDN.stc_W hM χ hm2 hst w hA
    obtain ⟨b1, b2⟩ := hS t A z hA
    obtain ⟨d1, d2⟩ := ENDN.stc_W hM χ hm2 hst w b1
    obtain ⟨e1, e2⟩ := hS t _ _ a1
    refine star_ext hM χ hm2 hst e1 d1 fun x hx => ?_
    have hx' := hx
    simp only [WF, Finset.mem_image] at hx'
    obtain ⟨a, ha, rfl⟩ := hx'
    rw [e2 _ hx, a2 a ha, d2 a ha, b2 a ha]
  have c2 : ∀ t (w : W) z, Sd t (FUSSRAY.wL cs w z) = FUSSRAY.wL cs w (Sd t z) := fun t w z => hzi (by rw [hSd, hz, c1, hz, hSd])
  exact fun t => ⟨⟨c1 t, fun b hb => keep_of_comm (S t).injective (c1 t) hb⟩, c2 t, fun b hb => keep_of_comm (Sd t).injective (c2 t) hb⟩

/-- **the group of rotations exists, is unique, and is holomorphic on the regular part** -/
theorem rotation_group (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    (∃! ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro) ∧
    ∀ ro : ℝ → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₜ ((B →₀ ℝ) × (B →₀ ℝ)), IsRot cs χ st m ro → ∀ (t : ℝ) z₀, ¬ OnMir cs z₀ →
      ¬ OnMir cs (ro t z₀) ∧ ∃ c c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ), FCh χ st m z₀ c ∧ FCh χ st m (ro t z₀) c' ∧
        ∃ L : (B → ℂ) →ₗ[ℂ] (B → ℂ), ∀ᶠ z in 𝓝 z₀, z ∈ c.source ∧ ro t z ∈ c'.source ∧ c' (ro t z) = L (c z) := by
  refine ⟨rotation cs hM χ m hm2 st hst, fun ro hR t z₀ hz => ?_⟩
  obtain ⟨Φ', hH⟩ := MPO.period B W M cs hM χ m hm2 st hst
  obtain ⟨Φ, hΦ, hP, -, -⟩ := restr hH
  have hro : ∀ z, ro t z = Rt χ m Φ' ((t : ℂ) * Complex.I) z := fun z => hR.uniq hM χ hm2 hst (rt_rot hM χ hm2 hst hH) t z
  have hk : (ka χ m : ℂ) ≠ 0 := by exact_mod_cast (ka_pos χ m).ne'
  set τ : ℂ := (t : ℂ) * Complex.I / ka χ m with hτ
  have hreg : tv cs z₀ ∈ Reg cs := (reg_mir _).1 (by
    have : (toVC cs).symm (tv cs z₀) = z₀ := (tv cs).symm_apply_apply _
    rw [this]; exact hz)
  let e₀ : Reg cs := Φ.symm ⟨_, hreg⟩
  have hTv : ∀ e : Reg cs, TT Φ 1 e = (tv cs).symm (Φ' e.1) := fun e => by
    rw [TT_eq, rm_val, ← hΦ, ← tv_smul, one_smul]; rfl
  have h0 : TT Φ 1 e₀ = z₀ := by
    rw [hTv, hΦ]; simp only [e₀, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  have hTT : ∀ e : Reg cs, TT Φ 1 (ex τ e) = ro t (TT Φ 1 e) := fun e => by
    rw [hro, Rt_apply, hTv, hTv, Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]; rfl
  have hoff : ¬ OnMir cs (ro t z₀) := by rw [← h0, ← hTT]; exact TT_off Φ _
  refine ⟨hoff, ?_⟩
  obtain ⟨c, h1, h2⟩ := ch_ex hM χ hm2 hst hz
  obtain ⟨c', h1', h2'⟩ := ch_ex hM χ hm2 hst hoff
  obtain ⟨G, ⟨g1, g2, g3⟩, g4⟩ := h2 Φ hP e₀ h0
  obtain ⟨G', ⟨g1', -, -⟩, g4'⟩ := h2' Φ hP (ex τ e₀) (by rw [hTT, h0])
  have hv : ∀ e : Reg cs, vc cs (ex τ e).1 = Complex.exp τ • vc cs e.1 := fun e => vc_mv cs τ e.1
  have h3 : ∀ i, ∃ a : B → ℂ, ∀ᶠ z in 𝓝 (vc cs e₀.1), G' (Complex.exp τ • z) i = ∑ k, a k * G z k := fun i =>
    g3 _ (GLUEM.sol_scale (f := fun z => G' z i) (Complex.exp τ) (by rw [← hv]; exact g1' i))
  choose a ha using h3
  let L : (B → ℂ) →ₗ[ℂ] (B → ℂ) := LinearMap.pi fun i => ∑ k, a i k • LinearMap.proj k
  have hex : Continuous fun e : Reg cs => ex τ e := ex_cont.comp (continuous_const.prodMk continuous_id)
  have hvc : Continuous fun e : Reg cs => vc cs e.1 := (vcH cs).continuous.comp continuous_subtype_val
  have key : ∀ᶠ e in 𝓝 e₀, c' (ro t (TT Φ 1 e)) = L (c (TT Φ 1 e)) := by
    filter_upwards [g4, (hex.tendsto e₀).eventually g4', (hvc.tendsto e₀).eventually (eventually_all.2 ha)] with e k1 k2 k3
    rw [← hTT, k2, k1, hv]
    funext i
    rw [k3 i]; simp [L]
  refine ⟨c, c', h1, h1', L, ?_⟩
  have hop := (TT_emb (cs := cs) Φ 1).map_nhds_eq e₀
  rw [h0] at hop
  have s1 : ∀ᶠ z in 𝓝 z₀, z ∈ c.source := c.open_source.mem_nhds h1.src
  have s2 : ∀ᶠ z in 𝓝 z₀, ro t z ∈ c'.source := (ro t).continuous.continuousAt.eventually (c'.open_source.mem_nhds h1'.src)
  have s3 : ∀ᶠ z in 𝓝 z₀, c' (ro t z) = L (c z) := by rw [← hop]; exact key
  filter_upwards [s1, s2, s3] with z a1 a2 a3 using ⟨a1, a2, a3⟩
end MilnorFibres.ShearMirrors
end
#print axioms MilnorFibres.ShearMirrors.shears_keep
#print axioms MilnorFibres.ShearMirrors.rotation_group
