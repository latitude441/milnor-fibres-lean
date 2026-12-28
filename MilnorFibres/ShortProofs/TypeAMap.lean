/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MilnorFibres.ShortProofs.EvenMapRemarks
import Library.MilnorTools.WindowMatrixEqShear

/-!
# Remark 6.9: in type `A` at level two the degree and the double critical points on the mirrors determine the map of the projective space

PRINTED TEXT (Remark 6.9): "For type $A$ and $m=2$ the map itself was known. For $\mathfrak S_N$ acting on the vectors with sum $0$, Crass [Crass 2005, Theorems 4.1 to 4.3] constructed a map of degree $N+1$ of $\PP^{N-2}$ that is doubly critical on each mirror, and he proved that it is the only one. So this is the map that $q$ induces for $m=2$. The maps $q$ extend his family to all $W$ and all even $m$."

HAND PROOF. For `W = S_N`, `N = n + 1`, the Coxeter number is `h = N`, so for `m = 2` the map `q` of Proposition 6.1 has the degree `mh/2 + 1 = N + 1`. For a root `b` the polynomial `b ∘ q` is divisible by `b^(m+1) = b³` and not by `b⁴` (module EvenMapRemarks, `dvd_all_roots` and `cofactor`): `q` maps the mirror to itself and is in the direction transverse to it of the exact order `3`, that is, doubly critical. Let `θ` be a homogeneous polynomial map of degree `N + 1`, not `0`, with `b³ | b ∘ θ` for each root `b`. By the theorem `line` of the module EvenMapRemarks (Remark 6.10, no cited theorem) `θ = c q` with a number `c`, and `c ≠ 0`. So `θ(x) ≠ 0` for `x ≠ 0`, and `θ` and `q` induce the same map of the projective space.

THE MAP OF CRASS. This file does not name his map: the theorem below is on each map `θ` of the degree `N + 1` that is doubly critical on each mirror. "Doubly critical on the mirror of `b`" is read as: a homogeneous lift `θ` of the map has `b ∘ θ` divisible by `b³`. The module CrassMap has the formula that Crass prints and proves that his map has the degree `N + 1`, is doubly critical on each mirror and is the map that `q` induces (`MilnorFibres.CrassMap.crass_map`). So no mathematical claim of this part of the remark rests on a citation: the uniqueness is proved here, and his proofs are not used. That he constructed the map is history.

FIDELITY. `CoxeterMatrix.A n` is the Coxeter matrix of `S_N`, `N = n + 1`, `n ≥ 1`; `cs` any Coxeter system of this type, so `V_ℂ = Fin n → ℂ` in the coordinates of the simple roots is the space of the vectors with sum `0`; the mirrors are the kernels of `pr M b`, `b` in `roots cs`; `NFEXP.lf (pr M b)` is the linear form `b` as a polynomial. `EVEN.IsQ cs χ 2` is the list of the properties of the map `q` of Proposition 6.1 for `m = 2`.
`type_a`: there is such a `q` with components homogeneous of degree `N + 1`; `b ∘ q = b³ r` with `b` not a divisor of `r`; and each `θ ≠ 0` with components homogeneous of degree `N + 1` and `b³ | b ∘ θ` for all roots `b` is `c q` with `c ≠ 0`, is not `0` outside `0`, and `[θ(x)] = [q(x)]` for each point `[x]`. For `n = 1` the projective space is a point. The last printed sentence ("extend his family") is history.

Reader verdicts:
- `MilnorFibres.TypeAMap.type_a`: SAME, Remark 6.9, "So this is the map that q induces for m=2": Type A_n, n = N-1, degree n+2 = N+1: each nonzero theta of this degree with b^3 dividing b o theta for all roots b is c q, c not 0, and gives the same map of the projective space. The theorem does not name the map of Crass; that his map has this degree and is doubly critical on each mirror, read as this divisibility, is in `MilnorFibres.CrassMap.crass_map`.
- `MilnorFibres.TypeAMap.type_a`, second reading, by a separate AI reader: SAME, for the second paragraph of Remark 6.9: the degree N+1, the exact order 3 on each mirror, and the uniqueness as a map of the projective space. The map of Crass is identified by the uniqueness only, not by name.
The Lean statements and their definitions were read alone, without the printed text and the proofs, and then compared with the printed text.
-/
set_option autoImplicit false
set_option linter.all false
noncomputable section
open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP
open MvPolynomial (eval pderiv X C homogeneousComponent)
attribute [local instance] FLATFORM.fin_refl
namespace MilnorFibres.TypeAMap
open MilnorFibres.EvenMapRemarks
open MilnorFibres.EvenMap (zero_only dvd_all_roots)
open DICTA (path_irreducible typeA_order)

/-- **type `A`, level two** -/
theorem type_a {n : ℕ} (hn : 1 ≤ n) {W : Type} [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : Bicolouring cs) :
    ∃ q : Fin n → MvPolynomial (Fin n) ℂ, (∀ i, (q i).IsHomogeneous (n + 1 + 1)) ∧ EVEN.IsQ cs χ 2 (fun z i => eval z (q i)) ∧
      (∀ b ∈ roots cs, ∃ r, ∑ i, C (pr (CoxeterMatrix.A n) b (Pi.single i 1)) * q i = NFEXP.lf (pr (CoxeterMatrix.A n) b) ^ 3 * r ∧ ¬ NFEXP.lf (pr (CoxeterMatrix.A n) b) ∣ r) ∧
      ∀ θ : Fin n → MvPolynomial (Fin n) ℂ, (∃ i, θ i ≠ 0) → (∀ i, (θ i).IsHomogeneous (n + 1 + 1)) →
        (∀ b ∈ roots cs, NFEXP.lf (pr (CoxeterMatrix.A n) b) ^ 3 ∣ ∑ i, C (pr (CoxeterMatrix.A n) b (Pi.single i 1)) * θ i) →
        ∃ c : ℂ, c ≠ 0 ∧ (∀ i, θ i = C c * q i) ∧
          ∀ x (hx : x ≠ 0), ∃ (h1 : (fun i => eval x (θ i)) ≠ 0) (h2 : (fun i => eval x (q i)) ≠ 0),
            Projectivization.mk ℂ (fun i => eval x (θ i)) h1 = Projectivization.mk ℂ (fun i => eval x (q i)) h2 := by
  have hM : F16.IsIrreducible (CoxeterMatrix.A n) := path_irreducible hn
  have ho : χ.order = n + 1 := typeA_order χ hn
  have he : Even 2 := even_two
  obtain ⟨Q, hQ⟩ := EV6Q.unitProof_QMAP (Fin n) W (CoxeterMatrix.A n) cs hM χ 2 (by norm_num) he
  obtain ⟨q, hq, rfl⟩ := EVMIL.q_ex hQ
  have hq' : ∀ i, (q i).IsHomogeneous (n + 1 + 1) := fun i => by have := hq i; rwa [ho, Nat.div_self two_pos, one_mul] at this
  refine ⟨q, hq', hQ, fun b hb => ?_, fun θ h0 hθ hd => ?_⟩
  · obtain ⟨r, hr⟩ := dvd_all_roots hM (by norm_num) he hQ hb
    refine ⟨r, hr, ?_⟩
    obtain ⟨u, hu, h1⟩ : ∃ u ∈ CLHREAL.PR cs, b = u ∨ b = -u := by
      obtain ⟨u, hu, h1⟩ := LINEZ.root_sign cs hb
      refine ⟨u.1, (CLHREAL.mem_PR cs).2 ⟨?_, hu⟩, h1⟩
      rcases h1 with h1 | h1
      · rw [← h1]; exact hb
      · rw [show u.1 = -b by rw [h1, neg_neg]]
        obtain ⟨t, -, ht⟩ := LINEZ.refl_ex cs hb
        have e : F16.CoxeterSystem.geometricRepresentation cs t b = -b := by rw [ht, LINEZ.root_one cs hb]; module
        rw [← e]; exact F16.Glue.geometricRepresentation_mem_roots cs t hb
    rcases h1 with rfl | rfl
    · exact cofactor hM (by norm_num) he hq hQ hu hr
    · have ln : NFEXP.lf (pr (CoxeterMatrix.A n) (-u)) = -NFEXP.lf (pr (CoxeterMatrix.A n) u) := by
        unfold NFEXP.lf; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [CLSOL.pr_neg, map_neg, neg_mul]
      have sn : ∑ i, C (pr (CoxeterMatrix.A n) (-u) (Pi.single i 1)) * q i = -∑ i, C (pr (CoxeterMatrix.A n) u (Pi.single i 1)) * q i := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [CLSOL.pr_neg, map_neg, neg_mul]
      rw [ln, neg_dvd]
      refine cofactor hM (by norm_num) he hq hQ hu ?_
      rw [ln, sn] at hr
      linear_combination -hr
  · obtain ⟨c, hc⟩ := ((line hM (by norm_num) he hq hQ).2 θ).1 ⟨fun i => by rw [ho, Nat.div_self two_pos, one_mul]; exact hθ i, hd⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨i, hi⟩ := h0
      exact hi (by rw [hc i, map_zero, zero_mul])
    have eθ : ∀ x, (fun i => eval x (θ i)) = c • fun i => eval x (q i) := fun x => funext fun i => by rw [hc i, map_mul, MvPolynomial.eval_C]; rfl
    refine ⟨c, c0, hc, fun x hx => ?_⟩
    have h2 : (fun i => eval x (q i)) ≠ 0 := fun h => hx (zero_only hM (by norm_num) he hq hQ fun i => congrFun h i)
    refine ⟨by rw [eθ]; exact smul_ne_zero c0 h2, h2, ?_⟩
    exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨c, (eθ x).symm⟩
end MilnorFibres.TypeAMap
end
#print axioms MilnorFibres.TypeAMap.type_a
