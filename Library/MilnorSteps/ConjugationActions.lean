/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorSteps.RealLevelSets
public import Library.MilnorSteps.WedgeFix

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Proposition 6.6.

HAND PROOF

Proposition 6.6. The proof that the paper prints, in its notation (`\ip ab` is the inner product, `\VC` the space `V_ℂ`, `\Kper` the period cone, `\Sig` the set `Σ`, `\ii` is `i`, `\eps` is `ε`):

(1) The set $C_1$ is stable under conjugation by Theorem 2.1, and $\Psi$ commutes with conjugation. With Proposition 3.7(1) this gives the claim.

(2) Let $P_0'(x)=\overline{P_0(\overline x)}$. This is an invariant form, and its real part is positive on $\Kper$ by (1). So $P_0+P_0'$ has real coefficients and positive real part on $\Kper$. By Theorem 5.1 there is a good form $Q$ with real coefficients. By Lemma 4.4 the form $P_0+P_0'+tQ$ is good for all but finitely many $t$, and its real part is positive on $\Kper$ for all sufficiently small $t$. So we can take a small real $t$.

(3) The set $\Kper\cap\{\Re P=1\}$ is stable under $W\times\Dih$ and meets each ray of $\Kper$ in one point. As in the proof of Theorem 1.2 it is $W\times\Dih$-homeomorphic to $|\Delta|$, and its inclusion in $\Kper$ is a $G$-homotopy equivalence. We compose with the map $x\mapsto P(x)^{-1/D}x$ of Theorem 4.1(1). It commutes with conjugation, because $P(\overline x)=\overline{P(x)}$ and $\Re P(x)>0$ on $\Kper$.

The Lean proof was not compared with this proof step by step.

FIDELITY STATEMENT

* `PLDIH.dihall` (Proposition 6.6). The statement is for each finite irreducible `W`, each `m ≥ 2` and each period map. "Real coefficients" is written as `P(conj z) = conj P(z)`. In (3) the map, its homotopy inverse and both homotopies are written out; the map commutes with `W × Dih`, the inverse and the homotopies commute with `W × μ_D`, as in the text. Both signs of the rotation are covered. The complex is the library model: its vertices are the coloured almost positive roots.
  AI reader verdict: SAME as the printed statement 6.6: All three parts; the equivalence is for W x mu_D and the map is for W x Dih, as printed. Both signs. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MILROT N3REC HXP3T95HT

open MvPolynomial (eval pderiv)

open Topology Function

namespace PLDIH


set_option maxHeartbeats 1000000

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

section A

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- a polynomial with real coefficients commutes with conjugation -/
theorem ev_real (Q : MvPolynomial B ℝ) (z : B → ℂ) : eval (cjv z) (MvPolynomial.map (algebraMap ℝ ℂ) Q) = (starRingEnd ℂ) (eval z (MvPolynomial.map (algebraMap ℝ ℂ) Q)) := by
  rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod]
  exact congrArg₂ _ (Complex.conj_ofReal _).symm (Finset.prod_congr rfl fun i _ => (map_pow _ _ _).symm)

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

include hM hm2 hst hH in
/-- an invariant form that is positive on the cone gives a good form with real coefficients that is positive on the cone -/
theorem real_pos {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) :
    ∃ P : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) P ∧ (∀ z, eval (cjv z) P = (starRingEnd ℂ) (eval z P)) ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain ⟨Q, hQ⟩ := Z2CRIT.exist cs hM χ m (by omega)
  have ec : ∀ z, eval z (cjP P₀) = (starRingEnd ℂ) (eval (cjv z) P₀) := fun z => by
    unfold cjP
    rw [MvPolynomial.eval_map, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_pow]; exact congrArg (· ^ _) (Complex.conj_conj _).symm
  have r1 : (P₀ + cjP P₀).IsHomogeneous (m * χ.order + 2) := h1.add (h1.map _)
  have r2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) (P₀ + cjP P₀) = eval z (P₀ + cjP P₀) := fun w z => by
    rw [map_add, map_add, h2, ec, ec, cjv_W, h2]
  have r3 : ∀ z, eval (cjv z) (P₀ + cjP P₀) = (starRingEnd ℂ) (eval z (P₀ + cjP P₀)) := fun z => by
    rw [map_add, map_add, map_add, ec, ec, cjv_cjv, Complex.conj_conj, add_comm]
  have r4 : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z (P₀ + cjP P₀)).re := fun z hz => by
    rw [map_add, ec, Complex.add_re, Complex.conj_re]
    exact add_pos (hpos z hz) (hpos _ (KC_cj hM χ hm2 hst hH hz))
  obtain ⟨ε, hε, hs⟩ := Z2CRIT.near_pos hM χ hm2 hst hH r1 hQ r4
  have hb := Z2CRIT.near_all hD r1 r2 hQ
  obtain ⟨t, ht, hg⟩ : ∃ t : ℝ, t ∈ Set.Ioo 0 ε ∧ IsGood cs (m * χ.order + 2) ((P₀ + cjP P₀) + MvPolynomial.C (t : ℂ) * MvPolynomial.map (algebraMap ℝ ℂ) Q) := by
    by_contra h
    push_neg at h
    exact (Set.Ioo_infinite hε) (Set.Finite.of_finite_image (hb.subset (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)) (Complex.ofReal_injective.injOn))
  refine ⟨_, hg, fun z => ?_, hs t (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)⟩
  have k : ∀ y, eval y ((P₀ + cjP P₀) + MvPolynomial.C (t : ℂ) * MvPolynomial.map (algebraMap ℝ ℂ) Q) = eval y (P₀ + cjP P₀) + (t : ℂ) * eval y (MvPolynomial.map (algebraMap ℝ ℂ) Q) := fun y => by
    rw [map_add (MvPolynomial.eval y) (P₀ + cjP P₀), map_mul, MvPolynomial.eval_C]
  rw [k, k, r3, ev_real, map_add (starRingEnd ℂ) (eval z (P₀ + cjP P₀)), map_mul, Complex.conj_ofReal]

include hM hm2 hst hH in
/-- **the map of the complex to the level of a real form**, for each `m ≥ 2` -/
theorem mapD (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (VT χ m)) (h : IsDih χ m s a)
    (AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ)) (hAC : IsCj cs (m * χ.order + 2) AC)
    {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P) (hr : ∀ z, eval (cjv z) P = (starRingEnd ℂ) (eval z P)) (hp : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    letI := a; haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
    ∃ f : C(R (Kx χ m), hP.Lev), (∀ (g : DG cs (m * χ.order + 2)) t, (f (g • t)).1 = AC.smul g (f t).1) ∧
      ∃ f' : C(hP.Lev, R (Kx χ m)), (∀ w i (x y : hP.Lev), y.1 = AC.smul (w, .r i) x.1 → f' y = ((w, .r i) : DG cs (m * χ.order + 2)) • f' x) ∧
        (∃ H : C(unitInterval × R (Kx χ m), R (Kx χ m)), (∀ t, H (0, t) = f' (f t)) ∧ (∀ t, H (1, t) = t) ∧ ∀ u w i t, H (u, ((w, .r i) : DG cs (m * χ.order + 2)) • t) = ((w, .r i) : DG cs (m * χ.order + 2)) • H (u, t)) ∧
        ∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = f (f' x)) ∧ (∀ x, H (1, x) = x) ∧ ∀ u w i (x y : hP.Lev), y.1 = AC.smul (w, .r i) x.1 → (H (u, y)).1 = AC.smul (w, .r i) (H (u, x)).1 := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  obtain rfl := aX_uq hM χ hm2 h
  obtain rfl := aC_uq hD hAC
  letI := aX hM χ hm2 s
  haveI : GInv (DG cs (m * χ.order + 2)) (Kx χ m) := ⟨h.inv⟩
  have hD1 : ((m * χ.order + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  let N : (B → ℂ) → ℝ := fun z => (eval z P).re
  have Nc : Continuous N := Complex.continuous_re.comp (MvPolynomial.continuous_eval _)
  have Nh : ∀ r : ℝ, 0 < r → ∀ z, N (r • z) = r ^ (m * χ.order + 2) * N z := fun r _ z => by
    change (eval (r • z) P).re = _
    rw [show r • z = (r : ℂ) • z from (algebraMap_smul ℂ r z).symm, SETCMP.eval_smul hP.hom, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have Ni : ∀ g z, N ((aC cs hD).smul g z) = N z := fun g z => by
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => exact congrArg Complex.re (hP.inv' (ge cs hD w i) z)
    | sr i => exact (congrArg Complex.re ((hr _).trans (congrArg _ (hP.inv' (ge cs hD w i) z)))).trans (Complex.conj_re _)
  obtain ⟨e, he⟩ := secD hM χ hm2 hst hH Nc Nh hp Ni s
  obtain ⟨f0, f1, f2, f0', f3, ⟨G1, g1⟩, hG2⟩ := (Z2CRIT.criterion hM χ hm2 hst hH hP.hom hP.inv hp ⟨P, hP⟩).1.2 P hP hp
  let KN := {z : B → ℂ // z ∈ SETCMP.KC cs χ st m Φ' ∧ N z = 1}
  let ι : C(KN, KK hM χ hm2 hst hH) := ⟨fun z => ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let ρ : KK hM χ hm2 hst hH → ℝ := fun z => N z.1 ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)
  have hρ : ∀ z, 0 < ρ z := fun z => Real.rpow_pos_of_pos (hp _ z.2) _
  have ρc : Continuous ρ := (Nc.comp continuous_subtype_val).rpow_const fun x => Or.inl (hp _ x.2).ne'
  have KCr : ∀ {r : ℝ}, 0 < r → ∀ {z : B → ℂ}, z ∈ SETCMP.KC cs χ st m Φ' → r • z ∈ SETCMP.KC cs χ st m Φ' := fun {r} hr {z} hz => by
    rw [show r • z = (r : ℂ) • z from (algebraMap_smul ℂ r z).symm]; exact KC_real hM χ hm2 hst hH hr hz
  have ν1 : ∀ z : KK hM χ hm2 hst hH, N (ρ z • z.1) = 1 := fun z => by
    have hq := hp _ z.2
    rw [Nh _ (hρ z)]
    change (N z.1 ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)) ^ (m * χ.order + 2) * N z.1 = 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, neg_mul, inv_mul_cancel₀ hD1, Real.rpow_neg_one, inv_mul_cancel₀ hq.ne']
  let ν : C(KK hM χ hm2 hst hH, KN) := ⟨fun z => ⟨ρ z • z.1, KCr (hρ z) z.2, ν1 z⟩, (ρc.smul continuous_subtype_val).subtype_mk _⟩
  have ρg : ∀ (g : GG cs (m * χ.order + 2)) z, ρ (g • z) = ρ z := fun g z => congrArg (fun x : ℂ => x.re ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)) (hP.inv' g z.1)
  have νι : ∀ z, ν (ι z) = z := fun z => Subtype.ext (by
    change (N z.1 ^ (-(((m * χ.order + 2 : ℕ) : ℝ))⁻¹)) • z.1 = z.1
    rw [z.2.2, Real.one_rpow, one_smul])
  have νg : ∀ w i z, (ν (ge cs hD w i • z)).1 = ge cs hD w i • (ν z).1 := fun w i z => by
    change ρ (ge cs hD w i • z) • (ge cs hD w i • z.1) = ge cs hD w i • (ρ z • z.1)
    rw [ρg]; exact (smul_comm (ge cs hD w i) (ρ z) z.1).symm
  have es : ∀ (g : DG cs (m * χ.order + 2)) (y y' : KN), y'.1 = (aC cs hD).smul g y.1 → e.symm y' = g • e.symm y := fun g y y' h => e.injective (by
    rw [e.apply_symm_apply]; exact Subtype.ext (h.trans (by rw [he, e.apply_symm_apply])))
  have ιg : ∀ w i t, ι (e (((w, .r i) : DG cs (m * χ.order + 2)) • t)) = ge cs hD w i • ι (e t) := fun w i t => Subtype.ext (he (w, .r i) t)
  let f : C(R (Kx χ m), hP.Lev) := f0.comp (ι.comp ⟨e, e.continuous⟩)
  let f' : C(hP.Lev, R (Kx χ m)) := ⟨fun y => e.symm (ν (f0' y)), e.symm.continuous.comp (ν.continuous.comp f0'.continuous)⟩
  have L : GHo (GG cs (m * χ.order + 2)) (ι.comp ν) (ContinuousMap.id _) := by
    have pos : ∀ (u : unitInterval) z, 0 < (1 - (u : ℝ)) * ρ z + u := fun u z => by
      rcases eq_or_lt_of_le u.2.1 with h | h
      · rw [← h]; simpa using hρ z
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 u.2.2) (hρ z).le) h
    refine ⟨⟨⟨fun p => ⟨((1 - (p.1 : ℝ)) * ρ p.2 + p.1) • p.2.1, KCr (pos _ _) p.2.2⟩, ?_⟩, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩, fun g u z => Subtype.ext ?_⟩
    · have c1 : Continuous fun p : unitInterval × KK hM χ hm2 hst hH => ((1 - (p.1 : ℝ)) * ρ p.2 + p.1) • (p.2.1 : B → ℂ) :=
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (ρc.comp continuous_snd)).add (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)
      exact c1.subtype_mk _
    · change ((1 - ((0 : unitInterval) : ℝ)) * ρ z + ((0 : unitInterval) : ℝ)) • z.1 = ρ z • z.1
      simp
    · change ((1 - ((1 : unitInterval) : ℝ)) * ρ z + ((1 : unitInterval) : ℝ)) • z.1 = z.1
      simp
    · change ((1 - (u : ℝ)) * ρ (g • z) + u) • (g • z.1) = g • (((1 - (u : ℝ)) * ρ z + u) • z.1)
      rw [ρg]; exact (smul_comm g ((1 - (u : ℝ)) * ρ z + u) z.1).symm
  obtain ⟨G3, g3⟩ : GHo (GG cs (m * χ.order + 2)) ((f0.comp (ι.comp ν)).comp f0') (ContinuousMap.id hP.Lev) := ((L.left f0 f2).right f0' f3).trans hG2
  refine ⟨f, fun g t => ?_, f', fun w i x y h => ?_, ⟨⟨fun p => e.symm (ν (G1 (p.1, ι (e p.2)))), ?_⟩, fun t => ?_, fun t => ?_, fun u w i t => ?_⟩, ⟨G3, fun x => ?_, fun x => G3.apply_one x, fun u w i x y h => ?_⟩⟩
  · change (f0 (ι (e (g • t)))).1 = (aC cs hD).smul g (f0 (ι (e t))).1
    obtain ⟨w, d⟩ := g
    cases d with
    | r i => rw [ιg, f2]; rfl
    | sr i =>
      have k1 : (e (((w, .sr i) : DG cs (m * χ.order + 2)) • t)).1 = cjv (ge cs hD w i • (e t).1) := he _ _
      have k2 : (f0 (ι (e t))).1 = (eval (e t).1 P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (e t).1 := f1 _
      have k3 : (f0 (ι (e (((w, .sr i) : DG cs (m * χ.order + 2)) • t)))).1 = (eval (e (((w, .sr i) : DG cs (m * χ.order + 2)) • t)).1 P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (e (((w, .sr i) : DG cs (m * χ.order + 2)) • t)).1 := f1 _
      have k4 : (eval (e t).1 P).arg ≠ Real.pi := fun h => by
        have h5 := (Complex.arg_eq_pi_iff.1 h).1
        have h6 : (eval (e t).1 P).re = 1 := (e t).2.2
        linarith
      have k5 : (starRingEnd ℂ) (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) = -(1 / ((m * χ.order + 2 : ℕ) : ℂ)) := by
        rw [map_neg, map_div₀, map_one, map_natCast]
      rw [k3, k1, k2, hr, hP.inv', Complex.conj_cpow _ _ k4, k5, ← cjv_smul]; exact congrArg cjv (smul_comm (ge cs hD w i) _ _).symm
  · refine es (w, .r i) _ _ ?_
    rw [show y = ge cs hD w i • x from Subtype.ext h, f3, νg]; rfl
  · exact e.symm.continuous.comp (ν.continuous.comp (G1.continuous.comp (continuous_fst.prodMk (ι.continuous.comp (e.continuous.comp continuous_snd)))))
  · change e.symm (ν (G1 (0, ι (e t)))) = e.symm (ν (f0' (f0 (ι (e t)))))
    rw [G1.apply_zero]; rfl
  · change e.symm (ν (G1 (1, ι (e t)))) = t
    rw [G1.apply_one]
    change e.symm (ν (ι (e t))) = t
    rw [νι, e.symm_apply_apply]
  · change e.symm (ν (G1 (u, ι (e (((w, .r i) : DG cs (m * χ.order + 2)) • t))))) = ((w, .r i) : DG cs (m * χ.order + 2)) • e.symm (ν (G1 (u, ι (e t))))
    rw [ιg, g1]
    exact es (w, .r i) _ _ (νg w i _)
  · change G3 (0, x) = f0 (ι (e (e.symm (ν (f0' x)))))
    rw [G3.apply_zero, e.apply_symm_apply]; rfl
  · rw [show y = ge cs hD w i • x from Subtype.ext h]; exact congrArg Subtype.val (g3 (ge cs hD w i) u x)

end A

def UNIT_DIHALL : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ')
    (AC : MulAction (DG cs (m * χ.order + 2)) (B → ℂ)), IsCj cs (m * χ.order + 2) AC →
    (∀ g, ∀ z ∈ SETCMP.KC cs χ st m Φ', AC.smul g z ∈ SETCMP.KC cs χ st m Φ') ∧
    (∀ P₀ : MvPolynomial B ℂ, P₀.IsHomogeneous (m * χ.order + 2) → (∀ (w : W) z, eval (LINEZ.gC cs w z) P₀ = eval z P₀) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P₀).re) →
      ∃ P : MvPolynomial B ℂ, MILROT.IsGood cs (m * χ.order + 2) P ∧ (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) ∧ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
    ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z, eval (MILROT.cjv z) P = (starRingEnd ℂ) (eval z P)) → (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      ∀ (s : Bool) (a : MulAction (DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : IsDih χ m s a),
        letI := a; haveI : N3REC.GInv (DG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
        ∃ f : C(HXP3T95HT.R (MILROT.Kx χ m), hP.Lev), (∀ (g : DG cs (m * χ.order + 2)) t, (f (g • t)).1 = AC.smul g (f t).1) ∧
          ∃ f' : C(hP.Lev, HXP3T95HT.R (MILROT.Kx χ m)), (∀ w i (x y : hP.Lev), y.1 = AC.smul (w, DihedralGroup.r i) x.1 → f' y = ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • f' x) ∧
            (∃ H : C(unitInterval × HXP3T95HT.R (MILROT.Kx χ m), HXP3T95HT.R (MILROT.Kx χ m)), (∀ t, H (0, t) = f' (f t)) ∧ (∀ t, H (1, t) = t) ∧
              ∀ u w i t, H (u, ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • t) = ((w, DihedralGroup.r i) : DG cs (m * χ.order + 2)) • H (u, t)) ∧
            ∃ H : C(unitInterval × hP.Lev, hP.Lev), (∀ x, H (0, x) = f (f' x)) ∧ (∀ x, H (1, x) = x) ∧
              ∀ u w i (x y : hP.Lev), y.1 = AC.smul (w, DihedralGroup.r i) x.1 → (H (u, y)).1 = AC.smul (w, DihedralGroup.r i) (H (u, x)).1

theorem dihall : UNIT_DIHALL := by
  intro B W _ _ M _ _ cs hM χ m hm2 st hst Φ' hH AC hAC
  refine ⟨fun g z hz => ?_, fun P₀ h1 h2 h3 => real_pos hM χ hm2 hst hH h1 h2 h3, fun P hP hr hp s a h => mapD hM χ hm2 hst hH s a h AC hAC hP hr hp⟩
  obtain rfl := aC_uq (by omega) hAC
  exact KC_dih hM χ hm2 hst hH g hz

end PLDIH

end
