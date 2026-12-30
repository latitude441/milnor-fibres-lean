/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.DiscForms
import MilnorFibres.ShortProofs.PlaneFaces
import MilnorFibres.ShortProofs.PeriodExistence
import Library.MilnorTools.RootSign

/-!
# Section 7.2: for even `m` the faces are open discs, without the theorem of Schoenflies

PRINTED TEXT (Section 7.2): "By the theorem of Schoenflies an embedded finite graph in the sphere is tame [Mohar and Thomassen 2001, Chapter 2]. So the complement of $\mathcal X$ has $D$ components, the \emph{faces}. Each face $F$ is an open disc, and there is a continuous map from the closed disc to $\overline F$ that is a homeomorphism from the interior to $F$ and maps the boundary circle to a closed walk $\partial F$ in $\mathcal X$."

HAND PROOF, for even `m`. Put `κ = (m/2)h + 1`, so `D = 2κ`. Let `q : V_ℂ → V_ℂ` be the map of Proposition 6.1: its coordinates are forms of degree `κ` with real coefficients, `q⁻¹(0) = 0`, and `K_per = {x ≠ 0 : q(x) ∈ V}`. Let `E` be the plane. (1) There are two real linear forms `α`, `β` on `V` such that `α(q(x))` and `β(q(x))` have no common zero `x ≠ 0` in `E`: choose `α` with `α ∘ q ≠ 0` on `E`; `α ∘ q` has at least one and at most `κ` zero lines in `E`; as `ℝ` is infinite, there is `β` that is not `0` at the values of `q` on them. (2) Put `P = (α - iβ) ∘ q`, `Q = (α + iβ) ∘ q` and `u = P/Q` on the sphere `ℙ(E)`. It is a continuous open map to the sphere, and each fibre has at most `κ` points. On `𝒳` a representative has a real value of `q`, so `|u| = 1` on `𝒳`. Let `A = {|u| < 1}`, `A' = {|u| > 1}`, `R = {|u| = 1}`. Each point of `R` is a limit of points of `A` and of points of `A'`, because `u` is open. (3) A component of `A` is mapped onto the open disc: the image is open, and it is closed in the open disc, because the sphere is compact. So a face that meets `A` contains a point over each `v` with `|v| < 1`. At most `κ` faces meet `A`, and in the same way at most `κ` faces meet `A'`. Each face meets `A` or `A'`, and there are `D = 2κ` faces (`face_card`). So exactly `κ` faces meet `A`, exactly `κ` faces meet `A'`, and no face meets both. Hence no face contains a point of `R`, that is `R = 𝒳`, and by the bound `κ` for the fibres `u` is injective on each face. (4) Let `F` be a face in `A` (for `A'` use `1/u`). Then `u : F → {|v| < 1}` is a homeomorphism. Its inverse extends to the closed disc: at a point `v` of the circle the cluster points of the inverse are in the finite fibre over `v`, and the small half discs at `v` are connected, so there is only one cluster point. The extension `g` is continuous, `u ∘ g = id`, and `g` maps the closed disc onto the closure of `F`, and the circle into `R = 𝒳`. (5) As `u ∘ g = id`, `g` is injective on the circle. The circle contains finitely many points that `g` maps to vertices. There is at least one: else the circle is mapped into one open edge, which is an interval, and this is not possible for an injective map. Turn the disc so that the point `1` is mapped to a vertex. Between two such points that are neighbours the image is in one open edge, the parameter of the edge is a continuous injective function, so it is monotone, and its limits at the two ends are the two ends of the edge. So the circle is a closed walk.

FIDELITY STATEMENT. The conclusion is word for word that of `MilnorFibres.PlaneGraph.face_disc`: `𝒳 = Lines (Kp …)` in `ℙ(E_H)` with `dim E_H = 2` is a finite graph with `v` vertices and `e` edges, `v - e + D = 2`, and each component `F` of the complement has the property `DiscFace` (a map `f` of the closed unit disc onto the closure of `F`, a homeomorphism of the open disc onto `F`, and the circle is cut into finitely many arcs, each of which runs once through one edge). Here `m` is even, and the proof does not use the theorem of Schoenflies. `Φ'` is the inverse of the period map of the paper (`IsPR`; it exists by `MilnorFibres.PeriodExistence.period_map`). `face_disc_even_exists` has no hypothesis on `Φ'`: such a map exists. For each `m ≥ 2` the same sentence is `face_disc`, whose proof uses the theorem of Schoenflies (`Library/ThirdParty/Schoenflies`). No cited theorem here.
Reader verdicts:
- `MilnorFibres.EvenDiscFaces.face_disc_even`: WEAKER, Section 7.2, the faces: Missing: odd m; the complement has D components; the graph is connected; the graph is the quotient of X_E by mu_D. The period map is a hypothesis.
- `MilnorFibres.EvenDiscFaces.face_disc_even_exists`: WEAKER, Section 7.2, the faces: As `face_disc_even`, but the period map is proved to exist, one for all planes.
The statements and their definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.EvenDiscFaces
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN
open N3REC HXP3T95HT N3RATL MILROT Fr1G3 Topology Set Filter Fr1M Fr1Pl Fr1Pr Z3Planes
open MvPolynomial (eval)
open MilnorFibres.PlaneGraph
open scoped LinearAlgebra.Projectivization
attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2
attribute [local instance high] cdec
variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E}

theorem co_cc (L : ROTHOM.VC B ≃ₗ[ℂ] E) (c : ℂ) (x : E) : co cs L (c • x) = c • co cs L x := by
  have e : c • x = (‖c‖ : ℝ) • (Complex.exp ((c.arg : ℝ) * Complex.I) • x) := by
    rw [← Complex.coe_smul, smul_smul, Complex.norm_mul_exp_arg_mul_I]
  rw [e, map_smul, co_exp, ← Complex.coe_smul, smul_smul, Complex.norm_mul_exp_arg_mul_I]

/-- a polynomial form in the coordinates of a plane -/
theorem form {κ : ℕ} {p : MvPolynomial B ℂ} (hp : p.IsHomogeneous κ) (L : ROTHOM.VC B ≃ₗ[ℂ] E) (H : Subgroup (GD χ m)) : DISCTOP.BF κ fun x : EH E H => eval (co cs L x.1) p := by
  have cc : ∀ (c : ℂ) (x : EH E H), co cs L (c • x).1 = c • co cs L x.1 := fun c x => co_cc L c x.1
  let Λ : EH E H →ₗ[ℂ] (B → ℂ) := { toFun := fun x => co cs L x.1, map_add' := fun x y => map_add (co cs L) x.1 y.1, map_smul' := cc }
  refine ⟨fun c x => ?_, fun x => ?_, fun x y => ?_⟩
  · rw [cc]; exact SETCMP.eval_smul hp c _
  · have h1 : AnalyticAt ℂ (fun z : B → ℂ => eval z p) (co cs L x.1) := AnalyticOnNhd.eval_mvPolynomial p _ (mem_univ _)
    have h3 : AnalyticAt ℂ (fun x : EH E H => co cs L x.1) x := ContinuousLinearMap.analyticAt (LinearMap.toContinuousLinearMap Λ) x
    exact AnalyticAt.comp (g := fun z : B → ℂ => eval z p) (f := fun x : EH E H => co cs L x.1) h1 h3
  · refine ⟨MvPolynomial.aeval (fun b => Polynomial.C (co cs L x.1 b) * Polynomial.X + Polynomial.C (co cs L y.1 b)) p, ?_, fun s => ?_⟩
    · have := MvPolynomial.aeval_natDegree_le (n := 1) p hp.totalDegree_le (fun b => Polynomial.C (co cs L x.1 b) * Polynomial.X + Polynomial.C (co cs L y.1 b)) fun b => Polynomial.natDegree_linear_le
      rwa [mul_one] at this
    · have e : co cs L (s • x + y).1 = s • co cs L x.1 + co cs L y.1 := (Λ.map_add (s • x) y).trans (congrArg (· + Λ y) (Λ.map_smul s x))
      rw [e]
      generalize co cs L x.1 = u
      generalize co cs L y.1 = v
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact Polynomial.eval_C
      | add p q h h' => rw [map_add, Polynomial.eval_add, map_add, h, h']
      | mul_X p b h => rw [map_mul, Polynomial.eval_mul, map_mul, h, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm s]

/-- **Section 7.2, the faces for even `m`, without the cited theorem.** Hand proof and fidelity: the head of the file. -/
theorem face_disc_even {H : Subgroup (GD χ m)} (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (he : Even m) (hL : IsVC (χ := χ) (m := m) L) (hd : ds H = 2) {st : B → B} {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (hP : Z3Per.IsPR cs χ st m R Φ') :
    ∃ (v e : ℕ) (a : Fin v → ℙ ℂ (EH E H)) (b : Fin e → ℝ → ℙ ℂ (EH E H)), v + (m * χ.order + 2) = e + 2 ∧ IsGr (Lines (Kp cs χ st m Φ' L H)) a b ∧
      ∀ F ∈ PFace (Lines (Kp cs χ st m Φ' L H)), DiscFace F a b := by
  have hH := hP.hol
  obtain ⟨h2, -⟩ := inst_all hI hm hL H hd hst hH
  obtain ⟨-, v, e, hv, a, b, hg⟩ := plane_graph hI hm hL H hd hst hH
  refine ⟨v, e, a, b, hv, hg, ?_⟩
  obtain ⟨-, -, -, ⟨q, hQ⟩, -⟩ := MilnorFibres.PeriodExistence.even_exists hI χ hm he hst
  haveI := DISCTOP.sphere_compact (V := EH E H)
  haveI := DISCTOP.sphere_t2 (V := EH E H)
  haveI := DISCTOP.sphere_loc (V := EH E H)
  have hq : ∀ i, (q i).IsHomogeneous (EVEN.deg χ m) := fun i => NCL.hom_of_eval fun y => congrFun (hQ.hom 2 y) i
  have hX : IsClosed (Lines (Kp cs χ st m Φ' L H)) := by
    rw [hg.2.2.2.2.2]
    exact ((Set.finite_range a).isClosed).union (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn (hg.2.1 j)).isClosed)
  have hdeg : m * χ.order + 2 = 2 * EVEN.deg χ m := by
    obtain ⟨k, rfl⟩ := he
    unfold EVEN.deg
    rw [show (k + k) / 2 = k by omega]; ring
  intro F hF
  obtain ⟨f, f1, f2, f3, f4, n, t, t0, tn, ht⟩ := DISCTOP.faces (V := EH E H) h2 (κ := EVEN.deg χ m) (Nat.succ_le_succ (Nat.zero_le _)) (G := fun x i => eval (co cs L x.1) (q i)) (fun i => form (hq i) L H)
    (fun x hx => Subtype.ext ((map_eq_zero_iff _ (co cs L).injective).1 (GLU.Q_zero hQ hx))) hX
    (fun l hl => by
      obtain ⟨x, hx, hx0, e⟩ := hl
      exact ⟨x, hx0, e, ((Z3EvPer.kc_iff χ hI hm hst he hP hQ _).1 hx).2⟩)
    ((Nat.card_coe_set_eq _).symm.trans ((face_card hI hm hL H hd hst hH).trans hdeg)) hg F hF
  exact ⟨f, f1, f2, f3, f4, n, t, t0, tn, fun k hk => ⟨(ht k hk).1, Or.inl (ht k hk).2⟩⟩

/-- the same with the existence of the period map -/
theorem face_disc_even_exists (hI : F16.IsIrreducible M) (χ : Bicolouring cs) (hm : 2 ≤ m) (he : Even m) {st : B → B}
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) :
    ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Φ' : VC cs ≃ₜ VC cs), Z3Per.IsPR cs χ st m R Φ' ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (GD χ m) E] [UA (GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E), IsVC (χ := χ) (m := m) L → ∀ H : Subgroup (GD χ m), ds H = 2 →
        ∃ (v e : ℕ) (a : Fin v → ℙ ℂ (EH E H)) (b : Fin e → ℝ → ℙ ℂ (EH E H)), v + (m * χ.order + 2) = e + 2 ∧ IsGr (Lines (Kp cs χ st m Φ' L H)) a b ∧
          ∀ F ∈ PFace (Lines (Kp cs χ st m Φ' L H)), DiscFace F a b := by
  obtain ⟨R, Φ', hP, -⟩ := MilnorFibres.PeriodExistence.even_exists hI χ hm he hst
  exact ⟨R, Φ', hP, fun E _ _ _ _ _ L hL H hd => face_disc_even hI hm he hL hd hst hP⟩
end MilnorFibres.EvenDiscFaces
end
#print axioms MilnorFibres.EvenDiscFaces.face_disc_even
#print axioms MilnorFibres.EvenDiscFaces.face_disc_even_exists
