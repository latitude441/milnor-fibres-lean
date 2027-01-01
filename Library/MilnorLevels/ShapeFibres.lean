/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.BasicModel
public import Library.MilnorLevels.CartanDieudonne
public import Library.MilnorLevels.LevelHomeo
public import Library.MilnorSteps.MainLevels
public import Library.NamelessSpaces.NamelessIntro

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Theorem 10.1 (`CONN.main`).

HAND PROOF

Theorem 10.1. (1) A good form with rational data. For an exponent `a` of degree `D` let `A_a` be the sum over `W` of the translates of the monomial `x^a`. An invariant form `∑ c_a x^a` is `|W|⁻¹ ∑ c_a A_a`. If `Q` is good and `A` is an invariant form of degree `D`, then `Q + tA` is good for all but finitely many `t`. So the coefficients of a good form can be replaced one after the other by rational numbers.
(2) A basic set. The entries of the matrices of `W` and the real and imaginary parts of the `D`-th roots of unity are real algebraic numbers. The point `κ` with these coordinates is a basic set. Let `S` be the set of the `(x, y, κ)` with `Q_0(x + iy) = 1`. With the coordinates of `κ` in place of the matrix entries this is given by equations with rational coefficients, and `W × μ_D` acts on it by polynomial maps with rational coefficients.
(3) The group. If `d ≥ n + 3`, then `W × μ_D` acts faithfully on `V × ℂ = ℝ^(n+2)` by isometries; with the determinant as one more coordinate no element is a reflection. If `-1` is not in `W` and `d ≥ 2n`, then it acts faithfully on `V_ℂ = ℝ^(2n)` by complex linear maps, whose fixed spaces have even codimension. So the theorem on group actions on shape spaces, which is proved in this library, gives `P`, `s` and an equivariant homeomorphism `M(P) → S`.
(4) All good forms. Lemma 2.6 gives an equivariant homeomorphism `{Q_0 = 1} → {Q = 1}` for each good form `Q`. Part (2) of the theorem follows with Theorem 1.1.

FIDELITY STATEMENT

* `CONN.main` (Theorem 10.1). `cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `DimOK cs d` is the hypothesis on `d`: `d ≥ n + 3`, or `-1 ∉ W` and `d ≥ 2n`.
`CONN.main` is both parts for `m ≥ 2`; `CONN.all_levels` (`KeptFacets.lean`) is part (1) for each `m ≥ 1`. The polytope and `s` are chosen before the form `Q`. `Θ₀` is the map that `Θ` induces on the quotients. `MILROT.CpfEquiv χ m a _ Y`: the realization of the complex with the action `a` and `Y` are `W × μ_D`-homotopy equivalent. `IsRot χ m b a`: `W` acts as in the paper and `e^{2πi/D}` as the rotation or as its inverse, for the two values of `b`. The Lean theorem also says that a good form exists. No published theorem is a hypothesis. Part (2) uses Theorem 1.1, whose proof goes by the types of `W` for odd `m`.
  AI reader verdict: WEAKER than the printed statement 10.1: The parts (1) and (2) for one polytope, m >= 2. Missing: part (1) at m = 1, which `CONN.all_levels` gives. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open F1 F16

open MvPolynomial (eval pderiv C X aeval)

open Module

open PT4.G (Cls Cls0 cl cl0)

open PU6 (IsPolytope)

open PT4.Syd (Ed IsMirror)

open PT4.Grp (combAut)

namespace CONN

/-- a linear map that commutes with a map J with J² = -1 on E, and is the identity on a second summand, is not a reflection -/
theorem no_mirror {k : ℕ} {E T : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup T] [Module ℝ T] (o : (E × T) ≃ₗ[ℝ] Ed k) (r : Ed k ≃ₗᵢ[ℝ] Ed k) (ρ J : E →ₗ[ℝ] E) (hJ : ∀ x, J (J x) = -x) (hc : ∀ x, ρ (J x) = J (ρ x))
    (h : ∀ x, r (o x) = o (ρ x.1, x.2)) : ¬ IsMirror r := by
  rintro ⟨v, hv, e⟩
  have h1 : ∀ y, y - r y ∈ Submodule.span ℝ {v} := fun y => by
    have h2 : y - r y = (2 : ℝ) • (y - (Submodule.span ℝ {v})ᗮ.starProjection y) := by
      rw [e, Submodule.reflection_apply, two_smul, two_smul]; abel
    rw [h2]
    refine Submodule.smul_mem _ _ ?_
    have h3 := Submodule.sub_starProjection_mem_orthogonal (K := (Submodule.span ℝ {v})ᗮ) y
    rwa [Submodule.orthogonal_orthogonal] at h3
  have h2 : ∀ x : E, ∃ c : ℝ, o (x - ρ x, 0) = c • v := fun x => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h1 (o (x, 0)))
    refine ⟨c, ?_⟩
    rw [hc, h, ← map_sub]; simp
  obtain ⟨x, hx⟩ : ∃ x : E, ρ x ≠ x := by
    by_contra hn; push Not at hn
    have h3 : r v = v := by
      obtain ⟨y, rfl⟩ := o.surjective v
      rw [h, hn]
    have h4 : r v = -v := by
      rw [e]; exact Submodule.reflection_orthogonalComplement_singleton_eq_neg v
    rw [h3] at h4
    refine hv ((smul_eq_zero.1 (?_ : (2 : ℝ) • v = 0)).resolve_left two_ne_zero)
    rw [two_smul]; nth_rw 1 [h4]; exact neg_add_cancel v
  obtain ⟨a, ha⟩ := h2 x
  obtain ⟨b, hb⟩ := h2 (J x)
  have hu : x - ρ x ≠ 0 := fun h => hx (sub_eq_zero.1 h).symm
  have h5 : J x - ρ (J x) = J (x - ρ x) := by rw [hc, map_sub]
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha
    exact hu (congrArg Prod.fst (o.map_eq_zero_iff.1 ha))
  have h6 : J (x - ρ x) = (b * a⁻¹) • (x - ρ x) := by
    have h7 : o (J (x - ρ x), 0) = o ((b * a⁻¹) • (x - ρ x), 0) := by
      have h8 : (((b * a⁻¹) • (x - ρ x), 0) : E × T) = (b * a⁻¹) • (x - ρ x, 0) := by simp
      rw [h8, map_smul, ha, smul_smul, inv_mul_cancel_right₀ ha0, ← hb, h5]
    exact congrArg Prod.fst (o.injective h7)
  have h7 := hJ (x - ρ x)
  rw [h6, map_smul, h6, smul_smul] at h7
  have h8 : ((b * a⁻¹) * (b * a⁻¹) + 1) • (x - ρ x) = 0 := by rw [add_smul, h7, one_smul, neg_add_cancel]
  rcases smul_eq_zero.1 h8 with h9 | h9
  · nlinarith [mul_self_nonneg (b * a⁻¹)]
  · exact hu h9

section Main

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (D : ℕ)

/-- W × μ_D on V × C -/
def repA : MILROT.GG cs D →* ((B →₀ ℝ) × ℂ →ₗ[ℝ] (B →₀ ℝ) × ℂ) where
  toFun g := (F16.CoxeterSystem.geometricRepresentation cs g.1).prodMap (((g.2 : ℂˣ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ))
  map_one' := LinearMap.ext fun x => Prod.ext (by show F16.CoxeterSystem.geometricRepresentation cs 1 x.1 = x.1; rw [map_one]; rfl) (by show (((1 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • x.2 = x.2; simp)
  map_mul' g h := LinearMap.ext fun x => Prod.ext
    (by show F16.CoxeterSystem.geometricRepresentation cs (g.1 * h.1) x.1 = F16.CoxeterSystem.geometricRepresentation cs g.1 (F16.CoxeterSystem.geometricRepresentation cs h.1 x.1); rw [map_mul]; rfl)
    (by show (((g.2 * h.2 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • x.2 = ((g.2 : ℂˣ) : ℂ) • ((h.2 : ℂˣ) : ℂ) • x.2; simp [mul_assoc])

theorem repA_inj : Function.Injective (repA cs D) := fun g h e => by
  have h1 : ∀ v, F16.CoxeterSystem.geometricRepresentation cs g.1 v = F16.CoxeterSystem.geometricRepresentation cs h.1 v := fun v => congrArg Prod.fst (DFunLike.congr_fun e (v, 0))
  have h2 : ((g.2 : ℂˣ) : ℂ) • (1 : ℂ) = ((h.2 : ℂˣ) : ℂ) • (1 : ℂ) := congrArg Prod.snd (DFunLike.congr_fun e (0, 1))
  refine Prod.ext (F16.Glue.geometricRepresentation_injective cs (LinearMap.ext h1)) (Subtype.ext (Units.ext ?_))
  simpa using h2

/-- W × μ_D on V_C -/
def repB : MILROT.GG cs D →* ((B → ℂ) →ₗ[ℝ] (B → ℂ)) where
  toFun g := { toFun := fun z => g • z, map_add' := fun x y => smul_add g x y, map_smul' := fun c x => smul_comm g c x }
  map_one' := LinearMap.ext fun x => one_smul (MILROT.GG cs D) x
  map_mul' g h := LinearMap.ext fun x => mul_smul g h x

theorem repB_inj [Nonempty B] (h : ∀ w : W, ¬ ∀ v, F16.CoxeterSystem.geometricRepresentation cs w v = -v) : Function.Injective (repB cs D) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : ∀ z : B → ℂ, ((g.2 : ℂˣ) : ℂ) • LINEZ.gC cs g.1 z = z := fun z => DFunLike.congr_fun hg z
  have h2 : ∀ l j, ((g.2 : ℂˣ) : ℂ) * ((ent cs g.1 l j : ℝ) : ℂ) = if l = j then 1 else 0 := fun l j => by
    have h3 := congrFun (h1 (Pi.single l 1)) j
    rw [Pi.smul_apply, smul_eq_mul, gC_ent, Finset.sum_eq_single l (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero]) (fun q => absurd (Finset.mem_univ l) q), Pi.single_eq_same, mul_one] at h3
    rw [h3, Pi.single_apply]; simp only [eq_comm]
  let l₀ := Classical.arbitrary B
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ((g.2 : ℂˣ) : ℂ) = (ζ : ℂ) := by
    have h3 := h2 l₀ l₀
    rw [if_pos rfl] at h3
    exact ⟨(ent cs g.1 l₀ l₀)⁻¹, by rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_left h3⟩
  have h4 : ∀ v, F16.CoxeterSystem.geometricRepresentation cs g.1 v = ζ⁻¹ • v := by
    have hζ0 : ζ ≠ 0 := fun h => g.2.1.ne_zero (by rw [hζ, h, Complex.ofReal_zero])
    have h5 : F16.CoxeterSystem.geometricRepresentation cs g.1 = ζ⁻¹ • LinearMap.id := by
      refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring (Finsupp.ext fun j => ?_)
      show ent cs g.1 l j = ζ⁻¹ * (Finsupp.single l (1 : ℝ)) j
      have h6 := h2 l j
      rw [hζ] at h6
      have h7 : ζ * ent cs g.1 l j = if l = j then 1 else 0 := by
        have : ((ζ * ent cs g.1 l j : ℝ) : ℂ) = ((if l = j then 1 else 0 : ℝ) : ℂ) := by rw [Complex.ofReal_mul, h6]; split_ifs <;> simp
        exact Complex.ofReal_injective this
      rw [Finsupp.single_apply, ← h7, inv_mul_cancel_left₀ hζ0]
    intro v; rw [h5]; rfl
  have h8 : ζ⁻¹ ^ Nat.card W = 1 := by
    have h9 : ∀ n : ℕ, ∀ v, F16.CoxeterSystem.geometricRepresentation cs (g.1 ^ n) v = ζ⁻¹ ^ n • v := fun n => by
      induction n with
      | zero => intro v; rw [pow_zero, map_one, pow_zero, one_smul]; rfl
      | succ n ih => intro v; rw [pow_succ, map_mul, Module.End.mul_apply, h4, ih, smul_smul, pow_succ]
    have h10 := h9 (Nat.card W) (Finsupp.single l₀ 1)
    rw [pow_card_eq_one', map_one] at h10
    have h11 := DFunLike.congr_fun h10 l₀
    simpa using h11.symm
  have hW : Nat.card W ≠ 0 := Nat.card_pos.ne'
  rcases pow_eq_one_iff_cases.1 h8 with h9 | h9 | ⟨h9, -⟩
  · exact absurd h9 hW
  · have h10 : ζ = 1 := inv_eq_one.1 h9
    refine Prod.ext (F16.Glue.geometricRepresentation_injective cs (LinearMap.ext fun v => ?_)) (Subtype.ext (Units.ext ?_))
    · rw [h4, h9, one_smul]; show v = F16.CoxeterSystem.geometricRepresentation cs 1 v; rw [map_one]; rfl
    · show ((g.2 : ℂˣ) : ℂ) = 1
      rw [hζ, h10, Complex.ofReal_one]
  · exact absurd (fun v => by rw [h4, h9, neg_one_smul]) (h g.1)

/-- the hypothesis on the dimension: d ≥ n + 3, or -1 is not in W and d ≥ 2n -/
def DimOK (d : ℕ) : Prop := Fintype.card B + 3 ≤ d ∨ ((∀ w : W, ¬ ∀ v, F16.CoxeterSystem.geometricRepresentation cs w v = -v) ∧ 2 * Fintype.card B ≤ d)

theorem embed [Nonempty B] [NeZero D] {d : ℕ} (h : DimOK cs d) : ∃ r : MILROT.GG cs D →* (Ed d ≃ₗᵢ[ℝ] Ed d), Function.Injective r ∧ ∀ g, ¬ IsMirror (r g) := by
  rcases h with h | ⟨h1, h2⟩
  · obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    obtain ⟨r, hr, -⟩ := iso_rep (repA cs D) (repA_inj cs D) (k := n) (by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_finsupp_self]; omega)
    exact ⟨(PT4.Cor.ext1 n).comp r, (PT4.Cor.ext1_inj n).comp hr, fun g => PT4.Cor.ext1_not (r g)⟩
  · obtain ⟨r, hr, o, ho⟩ := iso_rep (repB cs D) (repB_inj cs D h1) (k := d) (by
      rw [Module.finrank_pi_fintype]; simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega)
    let J : (B → ℂ) →ₗ[ℝ] (B → ℂ) := (Complex.I • (LinearMap.id : (B → ℂ) →ₗ[ℂ] (B → ℂ))).restrictScalars ℝ
    refine ⟨r, hr, fun g => no_mirror o (r g) (repB cs D g) J (fun x => ?_) (fun x => smul_comm g Complex.I x) (ho g)⟩
    show Complex.I • Complex.I • x = -x
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]

theorem fibre_shapes [Nonempty B] (hD : 2 ≤ D) (hex : ∃ P, MILROT.IsGood cs D P) {d : ℕ} (hd : 4 ≤ d) (h : DimOK cs d) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : MILROT.GG cs D ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q), ∃ (Θ : Cls v ≃ₜ hQ.Lev) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb (MILROT.GG cs D) hQ.Lev),
        (∀ (g : MILROT.GG cs D) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w)) := by
  haveI : NeZero D := ⟨by omega⟩
  obtain ⟨P, hP, ν, _, S, _, e, hB, hn, he, hb⟩ := model cs (by omega : D ≠ 0) hex
  obtain ⟨r, hr, hm⟩ := embed cs D h
  obtain ⟨V, fV, v, s, Θ, h1, h2, h3, -⟩ := PT4.SyeE.exact_any_dim.1 d hd (MILROT.GG cs D) r hr ν S hB hn hb (fun g hg => absurd hg (hm g)) N
  refine ⟨V, fV, v, s, h1, h2, fun Q hQ => ?_⟩
  obtain ⟨u, hu⟩ := lev_homeo hD hP hQ
  have h4 : ∀ (g : MILROT.GG cs D) (w w' : PT4.G.Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → ((Θ.trans e.symm).trans u) (cl w') = g • ((Θ.trans e.symm).trans u) (cl w) := fun g w w' h => by
    show u (e.symm (Θ (cl w'))) = g • u (e.symm (Θ (cl w)))
    rw [h3 g w w' h, ← hu]
    refine congrArg u (e.injective ?_)
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  obtain ⟨Θ₀, h5⟩ := PT4.Cor.names_forgotten s ((Θ.trans e.symm).trans u) h4
  refine ⟨(Θ.trans e.symm).trans u, Θ₀, fun g c => ?_, h5⟩
  obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
  exact h4 g w (PT4.Cor.rn (s g) w) fun a => by rw [PT4.Cor.rn_apply']; simp

end Main

/-- W × μ_(mh+2) acts on the space of the realizations through s -/
@[instance_reducible] def viaS {G V : Type} [Group G] {d : ℕ} {v : V → Fin d → ℝ} (s : G ≃* combAut v) : MulAction G (Cls v) := MulAction.compHom (Cls v) s.toMonoidHom

theorem main :
    ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), 2 ≤ m → ∀ d : ℕ, 4 ≤ d → DimOK cs d → ∀ N : ℕ,
      ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : MILROT.GG cs (m * χ.order + 2) ≃* combAut v), N < Fintype.card V ∧ IsPolytope v ∧
        (∃ Q : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) Q) ∧
        (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), ∃ (Θ : Cls v ≃ₜ hQ.Lev) (Θ₀ : Cls0 v ≃ₜ PT4.Cor.Orb (MILROT.GG cs (m * χ.order + 2)) hQ.Lev),
          (∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls v), Θ (s g • c) = g • Θ c) ∧ ∀ w : PT4.G.Real v, Θ₀ (cl0 w) = Quot.mk _ (Θ (cl w))) ∧
        ∀ b : Bool, ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m b a),
          letI := viaS s; MILROT.CpfEquiv χ m a h.inv (Cls v) := by
  intro B W _ _ M _ _ cs hM χ m hm d hd hdim N
  haveI : Nonempty B := hM.1
  obtain ⟨hex, hall⟩ := PLZ1M.main_thm B W M cs hM χ m hm
  obtain ⟨V, fV, v, s, h1, h2, h3⟩ := fibre_shapes cs (m * χ.order + 2) (by omega) hex hd hdim N
  refine ⟨V, fV, v, s, h1, h2, hex, h3, fun b => ?_⟩
  obtain ⟨Q, hQ⟩ := hex
  obtain ⟨Θ, -, h4, -⟩ := h3 Q hQ
  obtain ⟨a, h, h5⟩ := hall Q hQ b
  refine ⟨a, h, ?_⟩
  letI := viaS s
  letI := a
  haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
  have h6 : N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) hQ.Lev (Cls v) := by
    have h7 : ∀ (g : MILROT.GG cs (m * χ.order + 2)) y, Θ.symm (g • y) = g • Θ.symm y := fun g y => by
      show _ = s g • Θ.symm y
      rw [Homeomorph.symm_apply_eq, h4, Θ.apply_symm_apply]
    refine ⟨⟨Θ.symm, Θ.symm.continuous⟩, ⟨Θ, Θ.continuous⟩, h7, fun g c => h4 g c, ?_, ?_⟩
    · have : (⟨Θ, Θ.continuous⟩ : C(Cls v, hQ.Lev)).comp ⟨Θ.symm, Θ.symm.continuous⟩ = ContinuousMap.id _ := ContinuousMap.ext fun y => Θ.apply_symm_apply y
      rw [this]; exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩
    · have : (⟨Θ.symm, Θ.symm.continuous⟩ : C(hQ.Lev, Cls v)).comp ⟨Θ, Θ.continuous⟩ = ContinuousMap.id _ := ContinuousMap.ext fun y => Θ.symm_apply_apply y
      rw [this]; exact ⟨ContinuousMap.Homotopy.refl _, fun _ _ _ => rfl⟩
  exact N3REC.GEquiv.trans h5 h6

end CONN

end
