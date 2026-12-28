/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.PeriodCone
import MilnorFibres.ShortProofs.PeriodExistence
import MilnorFibres.ShortProofs.FixedLine

/-!
# Section 7.1: the fixed sets of the complex as rays of the period cone, and the case `s = 1`

PRINTED TEXT (Section 7.1): "We embed $|\Delta|$ in $\Kper$ by $\sum t_vv\mapsto\Psi(\sum t_v\rho_1(v))$. It meets each ray of $\Kper$ in one point. [...] For closed $H$ put $E=E_H$, $s=\dim_\C E$, $\Gamma=N_G(H)/H$, $X_E=|\Delta|^H$, $Y_E=Y\cap E$. [...] If $s=1$, then $X'_E=\emptyset$, and $\Gamma$ acts on $E$ by scalars. So $\Gamma=\mu_D$, and $X_E$ and $Y_E$ are free transitive $\Gamma$-sets. This is the case $s=1$ of the condition."

HAND PROOF. By Proposition 3.7 (2) there is a `G`-homeomorphism `e` from `|Δ|` to the space of the rays of `K_per`. Let `e(x)` be the ray of `z`. If `g x = x`, then `g z = r z` with `r > 0`. As `g` has finite order, `r = 1`. So `x` is fixed by `H` if and only if `z` is in `E`: `X_E` is the set of the rays of `K_per ∩ E`.
Let `s = 1`. By the theorem `line` of the module on the fixed line (FixedLine), `K_per ∩ E` is not empty, an element `g` of `N_G(H)` acts on `E` as a scalar `u` with `u^D = 1`, and for `z`, `z'` in `K_per ∩ E` there is exactly one `u` in `μ_D` such that `z'` is on the ray of `u z`. With `e` these are statements on `X_E`. If `H` is closed and `g` in `N_G(H)` fixes a point of `X_E`, then its scalar `u` is `1` by the uniqueness, so `g` is the identity on `E` and is in `H`.

FIDELITY. `G = GG cs D = W × μ_D`, `D = mh + 2`; `HXP3T95HT.R (Kx χ m)` is `|Δ|`, with the action of `G` of Proposition 3.7 (`exp(2πi/D)` acts as the rotation `R`; `vtA`); `Fixd H` is `E_H`; `FixD H` is `|Δ|^H`, the points of the complex that each element of `H` fixes.
`fixed_rays`: there are a period map `Φ'` and a `G`-homeomorphism `e` from `|Δ|` to the rays of the period cone such that for each subgroup `H` (closed or not, each `s`) and each point `x` of `|Δ|` with `e(x)` the ray of `z`: `x` is in `|Δ|^H` if and only if `z` is in `E_H`.
`fixed_line`, for `dim E_H = 1`: (1) `X_E` is not empty; (2) `N_G(H)` keeps `X_E`; (3) for `x`, `y` in `X_E` there is exactly one `u` in `μ_D` with `y = u x`; (4) each `g` in `N_G(H)` acts on `E` and on `X_E` as one element `u` of `μ_D`; (5) if `H` is closed, `Γ = N_G(H)/H` acts on `X_E` transitively and freely: for `x`, `y` in `X_E` some `g` in `N_G(H)` has `g x = y`, and `g` in `N_G(H)` with `g x = x` is in `H`. So `X'_E` is empty. The period map is not in the statement of `fixed_line`. The part on `Y_E` is in `FixedLine.line`. The theorem is for the action by `R`; the paper reduces to it. `W` finite and irreducible, `m ≥ 2`. No cited theorem.

Reader verdicts:
- `MilnorFibres.FixedSetLine.fixed_rays`: SAME, Section 7.1 The stages: X_E=|Delta|^H inside K (with Proposition 3.7(2), second clause: K/R_{>0} is G-homeomorphic to |CPF|): A period homeomorphism exists with a G-homeomorphism from |Delta| to the rays of K, and the fixed points of each H correspond to the rays in E_H. The statement does not say if e^{2 pi i/D} acts as R or as its inverse.
- `MilnorFibres.FixedSetLine.fixed_line`: WEAKER, Section 7.1 The stages, case s=1: "Gamma=mu_D, and X_E and Y_E are free transitive Gamma-sets", X'_E empty: For closed H all of the X_E part (Gamma acts by the scalars mu_D, free and transitive, X'_E empty); missing: the same for Y_E={f=1} in E.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.FixedSetLine
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT MILROT Z3Flat Z3Per MilnorFibres.RealLocus MilnorFibres.PeriodCone
open MilnorFibres.FixedLine (Fixd mem_Fixd norm_keeps norm_one line)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : Bicolouring cs) {m : ℕ}
variable (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}

/-- the rotation and `W` keep the complex -/
theorem ginv : letI := vtA hM χ hm2; GInv (GG cs (m * χ.order + 2)) (Kx χ m) := by
  letI := vtA hM χ hm2
  exact ⟨fun g _ hs => mvx_kx hM χ hm2 g hs⟩

/-- the action of `G = W × μ_D` on `|Δ|` -/
@[reducible] def actD : MulAction (GG cs (m * χ.order + 2)) (R (Kx χ m)) := by
  letI := vtA hM χ hm2
  haveI := ginv χ hM hm2
  infer_instance

/-- the scalar `u` as an element of `G = W × μ_D` -/
def scal {D : ℕ} (u : rootsOfUnity D ℂ) : GG cs D := ((1 : W), u)

/-- `|Δ|^H` -/
def FixD (H : Subgroup (GG cs (m * χ.order + 2))) : Set (R (Kx χ m)) := letI := actD χ hM hm2; {x | ∀ g ∈ H, g • x = x}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hst in
/-- **the fixed set of the complex is the set of the rays in the fixed space** -/
theorem fixed_rays : letI := actD χ hM hm2
    ∃ (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ') (e : R (Kx χ m) ≃ₜ Ray (KK hM χ hm2 hst hH)), (∀ (g : GG cs (m * χ.order + 2)) x, e (g • x) = g • e x) ∧
      ∀ (H : Subgroup (GG cs (m * χ.order + 2))) (x : R (Kx χ m)) (z : KK hM χ hm2 hst hH), e x = Ray.mk z → (x ∈ FixD χ hM hm2 H ↔ z.1 ∈ Fixd H) := by
  letI := actD χ hM hm2
  obtain ⟨R', Ψ, -, hH, hP, -⟩ := MilnorFibres.PeriodExistence.period_map (m := m) hM χ hm2 hst
  obtain ⟨-, -, ⟨-, -, e, he⟩, -⟩ := period_cone χ hM hm2 hst hP
  refine ⟨Ψ.symm, hP.hol, e, he, fun H x z hz => ?_⟩
  have key : ∀ g : GG cs (m * χ.order + 2), g • x = x ↔ g • z.1 = z.1 := fun g => by
    have h1 : g • x = x ↔ Ray.mk (g • z) = Ray.mk z := by
      rw [← e.injective.eq_iff]
      have := he g x
      rw [this, hz, Ray.smul_mk]
    rw [h1, Ray.eq]
    constructor
    · rintro ⟨r, hr, h⟩
      have h2 : g • z.1 = ((r⁻¹ : ℝ) : ℂ) • z.1 := by
        have h3 : z.1 = r • (g • z.1) := h
        conv_rhs => rw [h3]
        rw [← algebraMap_smul ℂ r (g • z.1), smul_smul]
        change _ = (((r⁻¹ : ℝ) : ℂ) * (r : ℂ)) • _
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
      have h4 := norm_one (by omega) g z.2.1 h2
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr).le] at h4
      rw [h2, h4, Complex.ofReal_one, one_smul]
    · intro h
      exact ⟨1, one_pos, by rw [one_smul]; exact h.symm⟩
  exact forall₂_congr fun g _ => key g

include hst in
/-- **the case `s = 1` for the complex** -/
theorem fixed_line (H : Subgroup (GG cs (m * χ.order + 2))) (hE : Module.finrank ℂ (Fixd H) = 1) : letI := actD χ hM hm2
    (FixD χ hM hm2 H).Nonempty ∧
    (∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), ∀ x ∈ FixD χ hM hm2 H, g • x ∈ FixD χ hM hm2 H) ∧
    (∀ x ∈ FixD χ hM hm2 H, ∀ y ∈ FixD χ hM hm2 H, ∃! u : rootsOfUnity (m * χ.order + 2) ℂ, y = (scal u : GG cs (m * χ.order + 2)) • x) ∧
    (∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), ∃ u : rootsOfUnity (m * χ.order + 2) ℂ,
      (∀ z ∈ Fixd H, g • z = ((u : ℂˣ) : ℂ) • z) ∧ ∀ x ∈ FixD χ hM hm2 H, g • x = (scal u : GG cs (m * χ.order + 2)) • x) ∧
    ((∀ g : GG cs (m * χ.order + 2), (∀ z ∈ Fixd H, g • z = z) → g ∈ H) → ∀ x ∈ FixD χ hM hm2 H,
      (∀ y ∈ FixD χ hM hm2 H, ∃ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x = y) ∧
      ∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), g • x = x → g ∈ H) := by
  letI := actD χ hM hm2
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  obtain ⟨Φ', hH, e, he, hf⟩ := fixed_rays χ hM hm2 hst
  obtain ⟨l1, ⟨l2, l3⟩, -⟩ := line hM χ hm2 hst hH H hE
  have rep : ∀ x, ∃ z : KK hM χ hm2 hst hH, e x = Ray.mk z := fun x => by
    induction h : e x using Quotient.inductionOn with
    | _ z => exact ⟨z, rfl⟩
  have us : ∀ (u : rootsOfUnity (m * χ.order + 2) ℂ) (z : B → ℂ), (scal u : GG cs (m * χ.order + 2)) • z = ((u : ℂˣ) : ℂ) • z := fun u z => by
    change ((u : ℂˣ) : ℂ) • LINEZ.gC cs 1 z = _
    rw [LINEZ.gC_one]
  have up : ∀ u : rootsOfUnity (m * χ.order + 2) ℂ, ((u : ℂˣ) : ℂ) ^ (m * χ.order + 2) = 1 := fun u => by
    have := u.2; rw [mem_rootsOfUnity] at this
    simpa using congrArg Units.val this
  have rs : ∀ (r : ℝ) (z : B → ℂ), r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  -- the equality of rays
  have req : ∀ (x y : R (Kx χ m)) (z z' : KK hM χ hm2 hst hH) (g : GG cs (m * χ.order + 2)), e x = Ray.mk z → e y = Ray.mk z' → (y = g • x ↔ ∃ r : ℝ, 0 < r ∧ z'.1 = (r : ℂ) • g • z.1) := fun x y z z' g hx hy => by
    rw [← e.injective.eq_iff]
    have := he g x
    rw [this, hx, hy, Ray.smul_mk, eq_comm, Ray.eq]
    exact exists_congr fun r => and_congr_right fun _ => by rw [← rs]; rfl
  have c3 : ∀ x ∈ FixD χ hM hm2 H, ∀ y ∈ FixD χ hM hm2 H, ∃! u : rootsOfUnity (m * χ.order + 2) ℂ, y = (scal u : GG cs (m * χ.order + 2)) • x := fun x hx y hy => by
    obtain ⟨z, hz⟩ := rep x
    obtain ⟨z', hz'⟩ := rep y
    obtain ⟨u, ⟨hu, r, hr, h1⟩, h2⟩ := l3 z.1 z.2 ((hf H x z hz).1 hx) z'.1 z'.2 ((hf H y z' hz').1 hy)
    refine ⟨rootsOfUnity.mkOfPowEq u hu, (req x y z z' _ hz hz').2 ⟨r, hr, by rw [us]; exact h1⟩, fun v hv => ?_⟩
    obtain ⟨r', hr', h3⟩ := (req x y z z' _ hz hz').1 hv
    rw [us] at h3
    exact Subtype.ext (Units.ext (h2 _ ⟨up v, r', hr', h3⟩))
  have c4 : ∀ g ∈ Subgroup.normalizer (H : Set (GG cs (m * χ.order + 2))), ∃ u : rootsOfUnity (m * χ.order + 2) ℂ,
      (∀ z ∈ Fixd H, g • z = ((u : ℂˣ) : ℂ) • z) ∧ ∀ x ∈ FixD χ hM hm2 H, g • x = (scal u : GG cs (m * χ.order + 2)) • x := fun g hg => by
    obtain ⟨u, ⟨hu, h1⟩, -⟩ := l1 g hg
    refine ⟨rootsOfUnity.mkOfPowEq u hu, h1, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := rep x
    have h2 : e (g • x) = Ray.mk (g • z) := (he g x).trans (by rw [hz, Ray.smul_mk])
    refine (req x (g • x) z (g • z) _ hz h2).2 ⟨1, one_pos, ?_⟩
    rw [us, Complex.ofReal_one, one_smul]
    exact h1 z.1 ((hf H x z hz).1 hx)
  refine ⟨?_, fun g hg x hx => ?_, c3, c4, fun hc x hx => ⟨fun y hy => ?_, fun g hg h => ?_⟩⟩
  · obtain ⟨z, hz, hzE⟩ := l2
    exact ⟨e.symm (Ray.mk ⟨z, hz⟩), (hf H _ ⟨z, hz⟩ (e.apply_symm_apply _)).2 hzE⟩
  · obtain ⟨z, hz⟩ := rep x
    exact (hf H (g • x) (g • z) ((he g x).trans (by rw [hz, Ray.smul_mk]))).2 (norm_keeps hg ((hf H x z hz).1 hx))
  · obtain ⟨u, hu, -⟩ := c3 x hx y hy
    have h1 : (scal u : GG cs (m * χ.order + 2)) ∈ Subgroup.center (GG cs (m * χ.order + 2)) :=
      Subgroup.mem_center_iff.2 fun g => Prod.ext ((mul_one g.1).trans (one_mul g.1).symm) (mul_comm _ _)
    exact ⟨_, Subgroup.center_le_normalizer _ h1, hu.symm⟩
  · obtain ⟨u, hu, hu'⟩ := c4 g hg
    have h1 : u = 1 := (c3 x hx x hx).unique ((hu' x hx).symm.trans h).symm (one_smul (GG cs (m * χ.order + 2)) x).symm
    refine hc g fun z hz => ?_
    rw [hu z hz, h1]; simp
end MilnorFibres.FixedSetLine
end
#print axioms MilnorFibres.FixedSetLine.fixed_rays
#print axioms MilnorFibres.FixedSetLine.fixed_line
