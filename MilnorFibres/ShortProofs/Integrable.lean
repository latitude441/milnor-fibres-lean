/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.OmmNonneg
import Library.MilnorTools.BoxCompact
import Library.MilnorTools.InAApply
import Library.MilnorTools.ScalOfComm
import Library.MilnorTools.LiftOfFlat
import Library.MilnorTools.SmulRealNorm
import Library.MilnorSteps.LemSigclosed

/-!
# Section 3.1: the system is integrable, the sum of the projections, and the flat functions (3.1), (3.2)

PRINTED TEXT (Section 3.1): "For a root $b$ let $b(x)=\ip bx$, and let $\pi_b(w)=\ip bw\,b/2$ be the orthogonal projection onto the line of $b$. We choose one root from each pair $\pm b$, and all sums over roots are over these $nh/2$ roots. The system of level $m$ is
$dw=\Omega\,w,\ \Omega=m\sum_b\frac{db}{b}\,\pi_b$, for functions $w$ on $\Vreg$ with values in $\VC$. It is integrable: for a flat $X$ of codimension two the sum of the $\pi_b$ over the roots $b$ that vanish on $X$ is a scalar on each irreducible component of $X^\perp$ and $0$ on $X$, so it commutes with each of these $\pi_b$. [...] Put $\kappa=1+mh/2=D/2$.
As $\sum_b\pi_b$ commutes with $W$ and has trace $nh/2$, it is $h/2$ times the identity. For a flat vector $w$ let $f(x)=\ip x{w(x)}/\kappa$. Then $df=\ip w{dx}$, $f(e^tx)=e^{\kappa t}f(x)$ $(t\in\C)$, where the second equation is meant along the path $e^{ut}x$, $0\le u\le1$."

HAND PROOF.
(a) Let `S` be the set of the chosen roots that vanish on a set `X` of vectors. For `b` in `S` the reflection `s_b` permutes the pairs `±c`, `c` in `S`: `s_b c` is a root, and it vanishes on `X`. The projection `π_c` depends only on the pair `±c`, and `s_b π_c s_b = π_(s_b c)`. So `s_b` commutes with `A = ∑_(c in S) π_c`, and so does `π_b = (1 - s_b)/2`. Each `π_c` is `0` on `X`, so `A` is.
Let `U ≠ 0` be a subspace of `V` that the `s_b`, `b` in `S`, keep and that has no smaller subspace `≠ 0` with this property. `A` keeps `U`, since `π_c u = (u - s_c u)/2`, and it is self-adjoint. So it has an eigenvector in `U`. The eigenspace in `U` is kept by the `s_b`, so it is `U`.
(b) The sum over all chosen roots is `h/2` by Schur's lemma and the trace; this is `cas_half` in the library.
(c) The curvature. The coefficients of `Ω` are logarithmic forms, so `dΩ = 0`, that is `D_ξ Ω(η) = D_η Ω(ξ)`. The commutator `[Ω_x(ξ), Ω_x(η)]` is `0` by (a), summed over the flats of codimension two (`LF.RS.comm`). So through each vector there is a local solution: the covector `⟨w₀, ·⟩` is the differential at `x` of a solution `f` of the system of second order, and the vector `w` with `df = ⟨w, dx⟩` is flat (`TAU.sol_ex`, `BOUNDM.grad_ex`).
(d) `d⟨x, w⟩ = ⟨w, dx⟩ + m ∑_b db ⟨b, w⟩/2 = (1 + mh/2) ⟨w, dx⟩` by (b). With `dx = x` this is the equation of Euler `df(x) = κ f(x)`. Along `u ↦ e^(ut) x` the continued function `F(u)` satisfies `F' = t κ F`, so `F(1) = e^(κt) F(0)`.

FIDELITY. `V_ℂ = B → ℂ` in the coordinates of the simple roots. The roots have length `1` in Lean, so `π_u(x) = (u, x) u` is `pr M u x • cv u` (the paper has length `√2` and `⟨b, w⟩ b/2`); `PR cs` is the finite set of the positive roots, one from each pair. `Omm cs m z ξ x` is `Ω_z(ξ) x = m ∑_u ((u, ξ)/(u, z)) (u, x) u`. `IsFlatm cs m w U` says `dw = Ω w` on `U`. `h = χ.order`.
`commutes`: clause 1 the commutation with each `π_b`, clause 2 the value `0` on `X`, for each set `X` of vectors of `V` (so for flats of each codimension; the text has codimension two). `scalar_on_component`: `A` is a real scalar on each subspace `U` of `V` that the reflections `s_b`, `b` in `S`, keep and that is irreducible for them; an irreducible component of `X^⊥` is such a subspace.
`sum_projections` is the statement on `h/2`. `integrable`: at each regular point `z`, (1) the derivative of `Ω` is symmetric and (2) the endomorphisms `Ω_z(ξ)`, `Ω_z(η)` commute, so the curvature is `0`; (3) for each `w₀` there is a solution near `z` with the value `w₀` at `z`. `flat_function`: on each open set without mirror points, for `w` with `dw = Ω w` and `f = ⟨x, w⟩/κ`, `df = ⟨w, dx⟩`; the form in Lean is half of `⟨ , ⟩`, on both sides, and `2/(mh+2) = 1/κ`. The converse direction of `BOUNDM.of_flat` (each flat function comes from such a `w`) is `grad_ex`, `to_flat` in the library.
`homogeneous`: `IsCont cs χ m γ G` says that `G u` are the germs of a flat function continued along `γ`; here `γ(u) = e^(ut) x`. The value of the continued function at the end is `e^(κt)` times that at the start. The two systems are for `m ≥ 1` in (3), for each `m` elsewhere. `W` is finite irreducible. No cited theorem.

Reader verdicts:
- `MilnorFibres.Integrable.sum_projections`: SAME, Section 3.1, the sum of the projections: Lean roots have length 1, so (b,x)b is the printed pi_b and the sum is h/2 times x.
- `MilnorFibres.Integrable.flat_function`: SAME, Section 3.1, the first equation of (3.2): df = <w,dx> for f = <x,w>/kappa, kappa = D/2; the factor 2 between the two forms is on both sides.
- `MilnorFibres.Integrable.homogeneous`: WEAKER, Section 3.1, the second equation of (3.2): Missing: that f = <x,w>/kappa for a flat vector w is a solution in the sense of the hypothesis (which contains the Euler equation); for such solutions the printed equation along e^{ut}x is complete.
- `MilnorFibres.Integrable.scalar_on_component`: STRONGER, Section 3.1, the scalar on the components: For the roots orthogonal to any set X, so for flats of each codimension; scalar on each irreducible stable subspace.
- `MilnorFibres.Integrable.integrable`: SAME, Section 3.1, "It is integrable": Closed and commuting coefficients, and a local solution with each start value at each regular point.
- `MilnorFibres.Integrable.commutes`: STRONGER, Section 3.1, the commutation: For any set X, not only codimension two: the sum commutes with each pi_b and is 0 on X.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.Integrable
open Topology Filter Set
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open SOLM (IsSolm)
open BOUNDM (Omm IsFlatm)
open CLSOL (NoMirror)
open LOC6Z (bil)
open CLHREAL (PR mem_PR)
open CLSOL (RR)
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
local notation "bf" => F16.CoxeterMatrix.geometricForm M

/-- the chosen roots that vanish on `X` -/
def Van (X : Set (B →₀ ℝ)) : Finset (B →₀ ℝ) := by classical exact (PR cs).filter fun b => ∀ v ∈ X, bf b v = 0

theorem mem_Van {X : Set (B →₀ ℝ)} {b : B →₀ ℝ} : b ∈ Van cs X ↔ b ∈ PR cs ∧ ∀ v ∈ X, bf b v = 0 := by unfold Van; simp

/-- the real reflection in the root `b` -/
def rfl' (M : CoxeterMatrix B) (b v : B →₀ ℝ) : B →₀ ℝ := v - (2 * F16.CoxeterMatrix.geometricForm M b v) • b

/-- the sum of the projections over the chosen roots that vanish on `X`, on `V` -/
def Asum (X : Set (B →₀ ℝ)) : (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) := ∑ c ∈ Van cs X, (bf c).smulRight c

theorem Asum_apply (X : Set (B →₀ ℝ)) (v : B →₀ ℝ) : Asum cs X v = ∑ c ∈ Van cs X, bf c v • c := by
  unfold Asum; rw [LinearMap.sum_apply]; rfl

theorem bf1 {b : B →₀ ℝ} (hb : b ∈ PR cs) : bf b b = 1 := LINEZ.root_one cs ((mem_PR (cs := cs)).1 hb).1

/-- a sum of a function of the pairs `±c` over `Van` is not changed by `s_b` -/
theorem sum_refl {Y : Type} [AddCommMonoid Y] (X : Set (B →₀ ℝ)) {b : B →₀ ℝ} (hb : b ∈ Van cs X) (F : (B →₀ ℝ) → Y) (hF : ∀ c, F (-c) = F c) :
    ∑ c ∈ Van cs X, F (rfl' M b c) = ∑ c ∈ Van cs X, F c := by
  classical
  have hbr := ((mem_PR (cs := cs)).1 ((mem_Van cs).1 hb).1).1
  have h1 := bf1 cs ((mem_Van cs).1 hb).1
  obtain ⟨t, -, ht⟩ := LINEZ.refl_ex cs hbr
  have r1 : ∀ c, rfl' M b (rfl' M b c) = c := fun c => by
    unfold rfl'; rw [map_sub, map_smul, h1, smul_eq_mul]; module
  have r2 : ∀ c, rfl' M b (-c) = -rfl' M b c := fun c => by unfold rfl'; rw [map_neg]; module
  let N : (B →₀ ℝ) → (B →₀ ℝ) := fun c => if IsNonneg c then c else -c
  have hFN : ∀ c, F (N c) = F c := fun c => by dsimp only [N]; split_ifs; exacts [rfl, hF c]
  have hroot : ∀ c, c ∈ roots cs → rfl' M b c ∈ roots cs := fun c hc => by
    have : rfl' M b c = F16.CoxeterSystem.geometricRepresentation cs t c := (ht c).symm
    rw [this]; exact F16.Glue.geometricRepresentation_mem_roots cs t hc
  have hneg : ∀ c, c ∈ roots cs → -c ∈ roots cs := fun c hc => by
    obtain ⟨t', -, ht'⟩ := LINEZ.refl_ex cs hc
    have e : F16.CoxeterSystem.geometricRepresentation cs t' c = -c := by rw [ht', LINEZ.root_one cs hc]; module
    rw [← e]; exact F16.Glue.geometricRepresentation_mem_roots cs t' hc
  have hex : ∀ c, c ∈ roots cs → IsNonneg c ∨ IsNonneg (-c) := fun c hc => by
    obtain ⟨u, hu, h | h⟩ := LINEZ.root_sign cs hc
    · left; rw [h]; exact hu
    · right; rw [h, neg_neg]; exact hu
  have hnot : ∀ c, c ∈ roots cs → IsNonneg c → ¬ IsNonneg (-c) := fun c hc h h' => by
    refine LINEZ.root_ne cs hc (Finsupp.ext fun i => ?_)
    have a1 := h i; have a2 := h' i
    simp only [Finsupp.coe_neg, Pi.neg_apply] at a2
    simp only [Finsupp.coe_zero, Pi.zero_apply]; linarith
  have hmem : ∀ c ∈ Van cs X, N (rfl' M b c) ∈ Van cs X := fun c hc => by
    obtain ⟨c1, c2⟩ := (mem_Van cs).1 hc
    have c3 := hroot c ((mem_PR (cs := cs)).1 c1).1
    have c4 : ∀ v ∈ X, bf (rfl' M b c) v = 0 := fun v hv => by
      unfold rfl'; rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, c2 v hv, ((mem_Van cs).1 hb).2 v hv]; simp
    dsimp only [N]; split_ifs with h
    · exact (mem_Van cs).2 ⟨(mem_PR (cs := cs)).2 ⟨c3, h⟩, c4⟩
    · exact (mem_Van cs).2 ⟨(mem_PR (cs := cs)).2 ⟨hneg _ c3, (hex _ c3).resolve_left h⟩, fun v hv => by rw [map_neg, LinearMap.neg_apply, c4 v hv, neg_zero]⟩
  have hinv : ∀ c ∈ Van cs X, N (rfl' M b (N (rfl' M b c))) = c := fun c hc => by
    have c1 := (mem_PR (cs := cs)).1 ((mem_Van cs).1 hc).1
    have key : N (rfl' M b (N (rfl' M b c))) = N c := by
      by_cases h : IsNonneg (rfl' M b c)
      · rw [show N (rfl' M b c) = rfl' M b c from if_pos h, r1]
      · rw [show N (rfl' M b c) = -rfl' M b c from if_neg h, r2, r1]
        dsimp only [N]; rw [if_neg (hnot c c1.1 c1.2), if_pos c1.2, neg_neg]
    rw [key]; exact if_pos c1.2
  calc ∑ c ∈ Van cs X, F (rfl' M b c) = ∑ c ∈ Van cs X, F (N (rfl' M b c)) := Finset.sum_congr rfl fun c _ => (hFN _).symm
    _ = ∑ c ∈ Van cs X, F c := Finset.sum_nbij' (fun c => N (rfl' M b c)) (fun c => N (rfl' M b c)) hmem hmem hinv hinv fun c _ => rfl

theorem bf_comm (u v : B →₀ ℝ) : bf u v = bf v u := F16.Glue.geometricForm_comm u v

/-- the sum commutes with `s_b` -/
theorem Asum_refl (X : Set (B →₀ ℝ)) {b : B →₀ ℝ} (hb : b ∈ Van cs X) (v : B →₀ ℝ) : Asum cs X (rfl' M b v) = rfl' M b (Asum cs X v) := by
  have h1 := bf1 cs ((mem_Van cs).1 hb).1
  have h2 := sum_refl cs X hb (fun c => bf c (rfl' M b v) • c) fun c => by rw [map_neg, LinearMap.neg_apply]; module
  rw [Asum_apply, ← h2]
  have h3 : ∀ c, bf (rfl' M b c) (rfl' M b v) • rfl' M b c = bf c v • rfl' M b c := fun c => by
    congr 1; unfold rfl'
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1, bf_comm c b]; ring
  rw [Finset.sum_congr rfl fun c _ => h3 c, Asum_apply]
  unfold rfl'
  rw [map_sum, Finset.mul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, smul_eq_mul]; module

/-- **the sum over the roots of a flat commutes with each of its projections and is `0` on the flat** -/
theorem commutes (X : Set (B →₀ ℝ)) :
    (∀ b ∈ Van cs X, ∀ x : B → ℂ, ∑ c ∈ Van cs X, pr M c (pr M b x • cv b) • cv c = pr M b (∑ c ∈ Van cs X, pr M c x • cv c) • cv b) ∧
    ∀ v ∈ X, ∑ c ∈ Van cs X, pr M c (cv v) • (cv c : B → ℂ) = 0 := by
  refine ⟨fun b hb x => ?_, fun v hv => Finset.sum_eq_zero fun c hc => by rw [LINEZ.pr_cv, ((mem_Van cs).1 hc).2 v hv, Complex.ofReal_zero, zero_smul]⟩
  have h1 := bf1 cs ((mem_Van cs).1 hb).1
  -- the real statement: `A b = (b, A b) b`
  have h2 : Asum cs X b = bf b (Asum cs X b) • b := by
    have h3 := Asum_refl cs X hb b
    have h4 : rfl' M b b = -b := by unfold rfl'; rw [h1]; module
    rw [h4, map_neg] at h3
    unfold rfl' at h3
    have h5 : (2 : ℝ) • Asum cs X b = (2 : ℝ) • (bf b (Asum cs X b) • b) := by
      have e1 := eq_sub_iff_add_eq.1 h3
      calc (2 : ℝ) • Asum cs X b = Asum cs X b + Asum cs X b := two_smul _ _
        _ = Asum cs X b + (-Asum cs X b + (2 * bf b (Asum cs X b)) • b) := by rw [e1]
        _ = _ := by module
    exact smul_right_injective _ (two_ne_zero) h5
  have h6 : (cv (Asum cs X b) : B → ℂ) = ((bf b (Asum cs X b) : ℝ) : ℂ) • cv b := by
    conv_lhs => rw [h2]
    funext i; simp [cv]
  have h7 : ∑ c ∈ Van cs X, ((bf c b : ℝ) : ℂ) • (cv c : B → ℂ) = cv (Asum cs X b) := by
    rw [Asum_apply, RFJOINM.cv_sum']
    exact Finset.sum_congr rfl fun c _ => (CLHREAL.cv_smul _ _).symm
  have h8 : ∑ c ∈ Van cs X, pr M c (pr M b x • cv b) • (cv c : B → ℂ) = pr M b x • ∑ c ∈ Van cs X, ((bf c b : ℝ) : ℂ) • (cv c : B → ℂ) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_smul, LINEZ.pr_cv, smul_smul]; rfl
  have h9 : pr M b (∑ c ∈ Van cs X, pr M c x • (cv c : B → ℂ)) = bil M x (∑ c ∈ Van cs X, ((bf c b : ℝ) : ℂ) • (cv c : B → ℂ)) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [map_smul, map_smul, LINEZ.pr_cv, CLBOUND.bil_symm x, CLBOUND.bil_vec, bf_comm b c]; simp only [smul_eq_mul]; ring
  rw [h8, h9, h7, h6, map_smul, CLBOUND.bil_symm x, CLBOUND.bil_vec, smul_smul, smul_eq_mul, mul_comm]

/-- a self-adjoint map has an eigenvector -/
theorem eig {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (sy : ∀ x y, β x y = β y x) (po : ∀ x, x ≠ 0 → 0 < β x x)
    (T : E →ₗ[ℝ] E) (hT : ∀ x y, β (T x) y = β x (T y)) : ∃ (c : ℝ) (x : E), x ≠ 0 ∧ T x = c • x := by
  let C : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => β x y
      conj_inner_symm := fun x y => sy y x
      re_inner_nonneg := fun x => by
        by_cases h : x = 0
        · subst h; simp
        · exact (po x h).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by by_contra h; exact (po x h).ne' hx }
  letI : NormedAddCommGroup E := C.toNormedAddCommGroup
  letI : InnerProductSpace ℝ E := InnerProductSpace.ofCore C.toCore
  have h1 := LinearMap.IsSymmetric.hasEigenvalue_iSup_of_finiteDimensional (𝕜 := ℝ) (T := T) hT
  obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
  exact ⟨_, x, hx.2, Module.End.mem_eigenspace_iff.1 hx.1⟩

/-- **the sum is a scalar on each irreducible component** -/
theorem scalar_on_component (X : Set (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) (hU0 : U ≠ ⊥) (hU : ∀ b ∈ Van cs X, ∀ u ∈ U, rfl' M b u ∈ U)
    (irr : ∀ U' : Submodule ℝ (B →₀ ℝ), U' ≤ U → (∀ b ∈ Van cs X, ∀ u ∈ U', rfl' M b u ∈ U') → U' = ⊥ ∨ U' = U) :
    ∃ c : ℝ, ∀ u ∈ U, ∑ b ∈ Van cs X, bf b u • b = c • u := by
  have hA : ∀ u ∈ U, Asum cs X u ∈ U := fun u hu => by
    rw [Asum_apply]
    refine U.sum_mem fun b hb => ?_
    have h1 : bf b u • b = (1 / 2 : ℝ) • (u - rfl' M b u) := by unfold rfl'; module
    rw [h1]; exact U.smul_mem _ (U.sub_mem hu (hU b hb u hu))
  haveI : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU0
  obtain ⟨c, x, x0, hx⟩ := eig (E := U) ((bf).domRestrict₁₂ U U) (fun x y => bf_comm _ _) (fun x h => F16.Glue.geometricForm_pos cs x.1 fun h0 => h (Subtype.ext h0)) ((Asum cs X).restrict hA) (fun x y => by
    change bf (Asum cs X x.1) y.1 = bf x.1 (Asum cs X y.1)
    rw [Asum_apply, Asum_apply, map_sum, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, bf_comm x.1 b]; ring)
  let U' : Submodule ℝ (B →₀ ℝ) := U ⊓ LinearMap.ker (Asum cs X - c • LinearMap.id)
  have hm : ∀ u, u ∈ U' ↔ u ∈ U ∧ Asum cs X u = c • u := fun u => by
    simp only [U', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have h1 : U' = ⊥ ∨ U' = U := irr U' inf_le_left fun b hb u hu => by
    obtain ⟨h2, h3⟩ := (hm u).1 hu
    refine (hm _).2 ⟨hU b hb u h2, ?_⟩
    rw [Asum_refl cs X hb, h3]; unfold rfl'; rw [map_smul, smul_eq_mul]; module
  have h2 : x.1 ∈ U' := (hm _).2 ⟨x.2, congrArg Subtype.val hx⟩
  rcases h1 with h1 | h1
  · rw [h1] at h2; exact absurd (Subtype.ext ((Submodule.mem_bot ℝ).1 h2)) x0
  · refine ⟨c, fun u hu => ?_⟩
    rw [← h1] at hu
    rw [← Asum_apply]; exact ((hm u).1 hu).2

/-- **the sum of all projections is `h/2`** -/
theorem sum_projections (hM : IsIrreducible M) (χ : Bicolouring cs) (x : B → ℂ) : ∑ b ∈ PR cs, pr M b x • (cv b : B → ℂ) = ((χ.order : ℂ) / 2) • x := CLFLOWR.cas_half cs hM χ x

theorem Omm_sum (m : ℕ) (z ξ x : B → ℂ) : Omm cs m z ξ x = ∑ b ∈ PR cs, ((m : ℂ) * ((pr M b z)⁻¹ * pr M b ξ * pr M b x)) • (cv b : B → ℂ) := by
  unfold BOUNDM.Omm
  rw [LINEZ.Om_apply, CLHREAL.sum_PR cs (fun b => ((pr M b z)⁻¹ * pr M b ξ * pr M b x) • (cv b : B → ℂ)), Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => smul_smul _ _ _

/-- **the system is integrable** -/
theorem integrable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {z : B → ℂ} (hz : ∀ b ∈ PR cs, pr M b z ≠ 0) :
    (∀ ξ η x, DifferentiableAt ℂ (fun y => Omm cs m y η x) z ∧ fderiv ℂ (fun y => Omm cs m y η x) z ξ = fderiv ℂ (fun y => Omm cs m y ξ x) z η) ∧
    (∀ ξ η x, Omm cs m z ξ (Omm cs m z η x) = Omm cs m z η (Omm cs m z ξ x)) ∧
    ∀ w₀ : B → ℂ, ∃ (U : Set (B → ℂ)) (w : (B → ℂ) → B → ℂ), IsOpen U ∧ z ∈ U ∧ IsFlatm cs m w U ∧ w z = w₀ := by
  have hroot : ∀ b ∈ RR cs, pr M b z ≠ 0 := fun b hb => by
    obtain ⟨u, hu, h | h⟩ := LINEZ.root_sign cs ((CLSOL.mem_RR cs).1 hb)
    · rw [h]; exact hz _ ((mem_PR (cs := cs)).2 ⟨h ▸ (CLSOL.mem_RR cs).1 hb, hu⟩)
    · rw [h, LINEZ.pr_neg, neg_ne_zero]
      refine hz _ ((mem_PR (cs := cs)).2 ⟨LINEZ.pos_root cs hu, hu⟩)
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ η x, HasFDerivAt (fun y => Omm cs m y η x) (∑ b ∈ PR cs, ((-((m : ℂ) * pr M b η * pr M b x) * ((pr M b z) ^ 2)⁻¹) • (pr M b)).smulRight (cv b : B → ℂ)) z := fun η x => by
      have h1 : (fun y => Omm cs m y η x) = fun y => ∑ b ∈ PR cs, ((m : ℂ) * ((pr M b y)⁻¹ * pr M b η * pr M b x)) • (cv b : B → ℂ) := funext fun y => Omm_sum cs m y η x
      rw [h1]
      refine HasFDerivAt.fun_sum fun b hb => ?_
      have h2 : HasFDerivAt (fun y => (pr M b y)⁻¹) (-((pr M b z) ^ 2)⁻¹ • (pr M b)) z := (hasDerivAt_inv (hz b hb)).comp_hasFDerivAt z (pr M b).hasFDerivAt
      have h3 := ((h2.const_mul ((m : ℂ) * pr M b η * pr M b x))).smul_const (cv b : B → ℂ)
      refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => by dsimp only; congr 1; ring)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ξ => ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; congr 1; ring
    intro ξ η x
    refine ⟨(key η x).differentiableAt, ?_⟩
    rw [(key η x).fderiv, (key ξ x).fderiv, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]; congr 1; ring
  · intro ξ η x
    have hx : ∀ i : CXV.Ix cs m, CXV.aF cs m i z ≠ 0 := fun i => hroot i.1.1 i.1.2
    have key : ∀ ξ x, LF.OP (CXV.aF cs m) (CXV.vF cs m) Finset.univ z ξ x = Omm cs m z ξ x := fun ξ x => by
      have h1 := CXV.sum_ix cs m (fun b => (((1 / 2 : ℂ) * (pr M b z)⁻¹) * pr M b ξ * pr M b x) • (cv b : B → ℂ))
      have h2 := CLSOL.pos_sum cs (fun b => ((pr M b z)⁻¹ * pr M b ξ * pr M b x) • (cv b : B → ℂ)) fun u => by
        simp only [CLSOL.pr_neg, CLSOL.cv_neg, inv_neg, neg_mul, mul_neg, neg_neg, neg_smul, smul_neg]
      have h3 : LF.OP (CXV.aF cs m) (CXV.vF cs m) Finset.univ z ξ x = ∑ i : CXV.Ix cs m, (((1 / 2 : ℂ) * (pr M i.1.1 z)⁻¹) * pr M i.1.1 ξ * pr M i.1.1 x) • (cv i.1.1 : B → ℂ) := by
        unfold LF.OP
        simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_smul]
        rfl
      rw [h3, h1]
      unfold BOUNDM.Omm
      rw [LINEZ.Om_apply, h2, ← Nat.cast_smul_eq_nsmul ℂ, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by simp only [smul_smul]; congr 1; ring
    have h4 := LF.RS.comm (CXV.rs cs m hM χ hm) hx ξ η
    have h5 := congrArg (fun L : (B → ℂ) →L[ℂ] (B → ℂ) => L x) h4
    simp only [ContinuousLinearMap.comp_apply, key] at h5
    exact h5
  · intro w₀
    have hx : z ∈ LF.Rg (CXV.aF cs m) := fun i => hroot i.1.1 i.1.2
    obtain ⟨f, h1, h2⟩ := TAU.sol_ex (CXV.rs cs m hM χ hm) hx (bil M w₀)
    have h3 : IsSolm cs χ m f z := (CXV.sm_iff cs m χ f z).2 h1
    have h4 : ∀ᶠ y in 𝓝 z, IsSolm cs χ m f y := by
      filter_upwards [h3.1.eventually_analyticAt, h3.2.eventually_nhds] with y a b using ⟨a, b⟩
    obtain ⟨U, hU, oU, zU⟩ := eventually_nhds_iff.1 h4
    obtain ⟨w, h5, h6⟩ := BOUNDM.grad_ex cs χ m oU hU
    refine ⟨U, w, oU, zU, h5, CLBOUND.bil_inj cs ?_⟩
    change bil M (w z) = bil M w₀
    rw [← h2, (h6 z zU).fderiv]

/-- **(3.1), first part**: `df = ⟨w, dx⟩` -/
theorem flat_function (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)} (hU : IsOpen U) (hN : NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : IsFlatm cs m w U) :
    ∀ z ∈ U, HasFDerivAt (fun x => 2 / ((m : ℂ) * (χ.order : ℂ) + 2) * bil M x (w x)) (bil M (w z)) z :=
  fun z hz => (BOUNDM.of_flat cs χ m hM hU hN H (fun _ _ => rfl) z hz).2

/-- **(3.1), second part**: `f(e^t x) = e^(κt) f(x)` along the path `e^(ut) x` -/
theorem homogeneous (χ : Bicolouring cs) (m : ℕ) (x : B → ℂ) (t : ℂ) (G : ℝ → (B → ℂ) → ℂ) (hG : Z3Flat.IsCont cs χ m (fun u : ℝ => Complex.exp ((u : ℂ) * t) • x) G) :
    G 1 (Complex.exp t • x) = Complex.exp (((m : ℂ) * (χ.order : ℂ) + 2) / 2 * t) * G 0 x := by
  set κ : ℂ := ((m : ℂ) * (χ.order : ℂ) + 2) / 2 with hκ
  let γ : ℝ → B → ℂ := fun u => Complex.exp ((u : ℂ) * t) • x
  have dγ : ∀ u : ℝ, HasDerivAt γ (t • γ u) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * t) (1 * t) u := (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const t
    have h2 := (h1.cexp).smul_const x
    refine h2.congr_deriv ?_
    change _ = t • Complex.exp ((u : ℂ) * t) • x
    rw [smul_smul, one_mul, mul_comm]
  let F : ℝ → ℂ := fun u => G u (γ u)
  have dF : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (t * (κ * F u)) (Icc 0 1) u := fun u hu => by
    obtain ⟨h1, h2⟩ := hG u hu
    have h0 : HasFDerivAt (G u) ((fderiv ℂ (G u) (γ u)).restrictScalars ℝ) (γ u) := h1.1.differentiableAt.hasFDerivAt.restrictScalars ℝ
    have h3 : HasDerivAt (fun u' => G u (γ u')) (fderiv ℂ (G u) (γ u) (t • γ u)) u := HasFDerivAt.comp_hasDerivAt (f := γ) u h0 (dγ u)
    have h4 : fderiv ℂ (G u) (γ u) (t • γ u) = t * (κ * F u) := by
      rw [map_smul, smul_eq_mul]; exact congrArg _ h1.2.self_of_nhds.2
    rw [h4] at h3
    refine h3.hasDerivWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [h2] with u' hu' using hu'.self_of_nhds
  let K : ℝ → ℂ := fun u => Complex.exp (-(κ * t) * u) * F u
  have dK : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt K 0 (Icc 0 1) u := fun u hu => by
    have h1 : HasDerivAt (fun u : ℝ => -(κ * t) * (u : ℂ)) (-(κ * t) * 1) u := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul _
    refine (h1.cexp.hasDerivWithinAt.mul (dF u hu)).congr_deriv ?_
    ring
  have h1 := constant_of_has_deriv_right_zero (fun u hu => (dK u hu).continuousWithinAt) (fun u hu => (dK u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)) 1 ⟨zero_le_one, le_rfl⟩
  have h2 : K 0 = G 0 x := by simp [K, F, γ]
  have h3 : K 1 = Complex.exp (-(κ * t)) * G 1 (Complex.exp t • x) := by simp [K, F, γ]
  rw [h2, h3] at h1
  rw [← h1, ← mul_assoc, ← Complex.exp_add]; simp
end MilnorFibres.Integrable
end
#print axioms MilnorFibres.Integrable.commutes
#print axioms MilnorFibres.Integrable.scalar_on_component
#print axioms MilnorFibres.Integrable.sum_projections
#print axioms MilnorFibres.Integrable.integrable
#print axioms MilnorFibres.Integrable.flat_function
#print axioms MilnorFibres.Integrable.homogeneous
