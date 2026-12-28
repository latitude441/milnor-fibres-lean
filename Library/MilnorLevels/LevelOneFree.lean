/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.LevelOneReduction
import Library.MilnorTools.FermatFibBouquet

/-!
# Remark 9.3 (level one), without the two cited theorems of Milnor and of Milnor and Orlik

PRINTED TEXT:
\begin{remark}
\emph{Level one.} Let $m=1$, so $D=h+2$. Good forms exist by Theorem 5.1, and Theorems 2.1 and 2.2 hold also for $m=1$  [the paper on the doubled cluster fan, Theorem B, Section 5.4 and Theorem 7.1]. Let $C_1$ be the union of the cones spanned by the $\rho_1(v)$, $v\in A$, for the facets $A$ of $\CPF^{(1)}(W)$. Suppose that $\Psi$ is a homeomorphism of $\VC$ that commutes with $W$ and $\zeta$ and maps rays from $0$ to rays, and that there is an invariant form of degree $h+2$ with positive real part on $\Kper=\Psi(C_1)\setminus\{0\}$. Then Theorem 1.1 holds for $W$ and $m=1$. Indeed, for the parts (1) and (2) of Proposition 3.7 and for Lemma 4.2 we need only these properties of $\Psi$, and then the proof of Theorem 4.1 (1) and (2) applies.

\emph{Theorem 1.1 holds for $m=1$ and $n\le2$.} For $n=1$ this is Example 2.3. Let $n=2$. We can take $\Psi=\id$ and the good form $f=z_1z_2(z_1^h+z_2^h)$ of Example 5.3~(3), where $z_1,z_2$ are the coordinates $u,v$ used there, with $z_2=\overline{z_1}$ on $V$. For $t\in\Z$ let $e_t\in V$ be the vector with $z_1(e_t)=e^{\pi\ii t/h}$. We choose the coordinates such that $\omega_i$ is a positive multiple of $e_0$ for $i\in I_0$ and of $e_1$ for $i\in I_1$. Then $l_x$ is a positive multiple of $e_t$ for the place $x$ of time $t$, and places of the times $t<t'\le t+h+1$ are lifts of compatible labels if and only if $t'-t$ is $1$ or $h+1$. So up to the action of $W$ each point of $C_1\setminus\{0\}$ has the form $x=a\zeta^te_t+b\zeta^{t'}e_{t'}$ with such $t,t'$ and with $a,b\ge0$ that are not both $0$. Put $\eta=e^{\pi\ii/h}$, $p=a+b\zeta\eta$ and $q=a+b\zeta\eta^{-1}$. As $\zeta^{h+2}=\eta^h=-1$, the number $f(x)$ is $p^{h+1}q+q^{h+1}p$ for $t'=t+1$ and its complex conjugate for $t'=t+h+1$. Hence
\[
\Re f(x)=\sum_{j=0}^{h+2}c_j\,a^{h+2-j}b^j,\qquad
c_j=2\cos\tfrac{\pi j}{h+2}\Bigl(\tbinom{h+1}{j}\cos\tfrac{\pi j}h+\tbinom{h+1}{j-1}\cos\tfrac{\pi(j-2)}h\Bigr) .
\]
Here $c_0=c_{h+2}=2$ and $c_j=c_{h+2-j}$. Let $1\le j\le(h+2)/2$. If $j\le h/2$, then no cosine is negative, and if $j=(h+2)/2$, then the first one is $0$. If $j=(h+1)/2$, put $\theta=\pi/(2h)\le\pi/6$. Then the bracket is $\binom{h+1}{j-1}\sin3\theta-\binom{h+1}j\sin\theta$. It is not negative, because $\sin3\theta\ge2\sin\theta$ and $\binom{h+1}j=\frac{j+1}j\binom{h+1}{j-1}\le2\binom{h+1}{j-1}$. So all $c_j\ge0$, and $\Re f(x)\ge2a^{h+2}+2b^{h+2}>0$.
\end{remark}

HAND PROOF.
1. Let `Ψ` be a homeomorphism of `V_C` that commutes with `W` and `ζ` and maps rays to rays, `K = Ψ(C_1)` without `0`, and `f` an invariant form of degree `D = h+2` with positive real part on `K`. A good form `Q` of degree `D`
exists (Theorem 5.1), and `P = f + tQ` is good and has positive real part on `K` for some small `t`.
2. The inclusion of `K` in `U = {Re P > 0}` has a left inverse: keep the coordinates of the cones of `C_1` in the complete fan and drop the others (the retraction). It commutes with `W × μ_D`.
3. For each subgroup `H` the fixed sets of `K` and of `{P = 1}` are both empty or both wedges of `(D-1)^s` spheres of dimension `s-1`. For `K` this is the theorem on the fixed complexes at `m = 1`. For `{P = 1}` it is
Theorem 2.8: the restriction of `P` to the fixed space is a form whose only critical point is `0`; by the pencil of such forms its level is homotopy equivalent to the level of the Fermat form `∑ x_i^D`, and that level is a wedge of
`(D-1)^s` spheres by the retraction of Pham. This is `MILROT.lvl_wedge_free`; it uses no cited theorem. The library theorem `LEVONE.red_all` uses here the bouquet theorem of Milnor and the number of the spheres of Milnor and Orlik.
4. A map between two such wedges with a left inverse up to homotopy is an equivalence, so `K → {P = 1}` is an equivalence on each fixed set, and so a `W × μ_D`-homotopy equivalence. All good forms of one degree have equivalent levels.
5. The complex `CPF^(1)(W)` is equivariantly homeomorphic, up to rays, to `C_1` without `0`, and so to `K`. This gives Theorem 1.1 for `W` and `m = 1`.
6. For rank one and for rank two the form exists with `Ψ = id`: a multiple of `z^D`, and `z₁z₂(z₁^h + z₂^h)`.

FIDELITY STATEMENT
`Main χ` is the conclusion of Theorem 1.1 at `m = 1`: a good form of degree `h + 2` exists, and for each good form `Q` of this degree and both signs `s` of the rotation the complex `CPF^(1)(W)` is `W × μ_D`-homotopy equivalent
to `{Q = 1}`. `level_one`: (1) the conditional theorem, with `Ψ` a homeomorphism of `V_C` that commutes with `W` and `ζ = exp(πi/(h+2))` and maps each open ray from `0` onto an open ray, and an invariant form
of degree `h + 2` with positive real part on `Ψ(C_1)` without `0`; (2) `Main χ` for rank at most two. `W` is finite and irreducible. `C_1` is `LEVONE.Cone χ 1`. There is NO cited hypothesis.
`red_all_free` and `unitProof_LEVELONER_free` are the texts of `red_all` and `unitProof_LEVELONER` of the library with the two hypotheses `CRGFIB.MilnorBouquet` and `CRGFIB.MilnorOrlik` removed and
`lvl_wedge` replaced by `lvl_wedge_free` (without the cited theorems, `Library/MilnorTools/FermatFibBouquet.lean`). Nothing else is changed.

READER VERDICTS

* `level_one`: WEAKER than the printed statement 9.3: The two main claims of the remark are given as printed (conditional claim for every rank; m=1 and n<=2 with no hypothesis), but two sentences are absent: good forms of degree h+2 exist also for n>=3, and the fan theorem and the fixed-complex theorem hold for m=1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false

section
noncomputable section
namespace LEVONE
open F1 F16 F18 F74 CLCHART MILROT FUSSRED N3REC Module
open scoped ContinuousMap
section Per
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {Ψ : (B → ℂ) ≃ₜ (B → ℂ)} (hΨ : IsEqv χ m Ψ)

/-- the reduction theorem for every `m ≥ 1`, without a cited theorem: `red_all` of the library with `lvl_wedge_free` -/
theorem red_all_free {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P)
    (hpos : ∀ z ∈ KP hM χ hm hΨ, 0 < (MvPolynomial.eval z P).re) :
    ∃ Ph : C(KP hM χ hm hΨ, hP.Lev), (∀ x : KP hM χ hm hΨ, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ IsGHE (GG cs (m * χ.order + 2)) Ph := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  let hF := hP.goodF (by omega : m * χ.order + 2 ≠ 0)
  have hne : ∀ z : hF.U, rr1 hM χ hm (Ψ := Ψ) z.1 ≠ 0 := fun z h => by
    have hz : 0 < (MvPolynomial.eval z.1 P).re := z.2
    obtain ⟨y, hy, e⟩ := rr1_zero hM χ hm hΨ (fun h0 => hF.U_ne z.2 h0) h
    rw [e, ev_smul hP.hom, eta_pow] at hz
    have := hpos y hy
    simp at hz; linarith
  have hmem : ∀ z : hF.U, rr1 hM χ hm (Ψ := Ψ) z.1 ∈ KP hM χ hm hΨ := fun z => rr1_mem hM χ hm hΨ (hne z)
  let r : C(hF.U, KP hM χ hm hΨ) := ⟨fun z => ⟨rr1 hM χ hm (Ψ := Ψ) z.1, hmem z⟩, ((rr1_cont hM χ hm).comp continuous_subtype_val).subtype_mk hmem⟩
  refine ⟨hF.lam.comp (inc (Q := KP hM χ hm hΨ) (U := hF.U) hpos), fun x => ?_, fun g x => (hF.lam_eqv g (inc (Q := KP hM χ hm hΨ) (U := hF.U) hpos x)),
    hF.core2 hopf_all (KP hM χ hm hΨ) hpos r (fun g z => Subtype.ext (rr1_G hM χ hm hΨ g z.1)) (fun z => Subtype.ext (rr1_id hM χ hm hΨ z.2)) fun H => ?_⟩
  · change MILROT.ex (m * χ.order + 2) 0 (MvPolynomial.eval x.1 P) • x.1 = SETCMP.rho P (m * χ.order + 2) x.1
    unfold MILROT.ex SETCMP.rho
    congr 2
    push_cast; ring
  obtain ⟨u⟩ := KP_wedge hM χ hm hΨ H
  obtain ⟨a, b⟩ := lvl_wedge_free (by omega) hP.hom hF H
  rcases Nat.eq_zero_or_pos (finrank ℂ (fxS (Z := B → ℂ) H)) with h | h
  · refine Or.inl ⟨⟨fun x => ?_⟩, a h⟩
    have h5 : IsEmpty (P7C55S.SphereWedge ((finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1) ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H))) := by
      rw [h]
      unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop
      rw [ite_eq_left (by norm_num)]
      exact inferInstanceAs (IsEmpty Empty)
    exact h5.false (u.toFun x)
  · refine Or.inr ⟨_, _, ?_, b h⟩
    have h5 : (finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1 = ((finrank ℂ (fxS (Z := B → ℂ) H) - 1 : ℕ) : ℤ) := by omega
    rw [h5] at u
    obtain ⟨w⟩ := wdg7 ((m * χ.order + 1) ^ finrank ℂ (fxS (Z := B → ℂ) H)) (finrank ℂ (fxS (Z := B → ℂ) H) - 1)
    exact ⟨u.trans w⟩
end Per
end LEVONE
end
end

section
noncomputable section
open F1 F16 F18 F74 CLCHART
open MvPolynomial (eval pderiv)

/-- the statement of `LEVONE.unitProof_LEVELONER` without the two cited hypotheses -/
def UNIT_LEVELONER_free : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m),
    -- (A) the reduction theorem for each level m ≥ 1 and each homeomorphism Ψ
    (∀ (Ψ : (B → ℂ) ≃ₜ (B → ℂ)) (hΨ : LEVONE.IsEqv χ m Ψ) (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z : B → ℂ, z ≠ 0 → Ψ z ∈ LEVONE.Cone χ m → 0 < (eval z P).re) →
      ∃ Ph : C(LEVONE.KP hM χ hm hΨ, hP.Lev), (∀ x : LEVONE.KP hM χ hm hΨ, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph) ∧
    -- (B) the key sentence gives the form sentence
    (LEVONE.KEY cs χ m → LEVONE.FORM cs χ m) ∧
    -- (C) the form sentence gives: the level of EACH good form Q of degree mh+2 has, for both signs of the rotation, the equivariant type of the complex CPF^(m)(W), and so on all fixed sets
    (LEVONE.FORM cs χ m → ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev) ∧
    -- (D) rank one: the form sentence holds at every level m ≥ 1; rank at most two: it holds at the level 1. So the conclusion of (C) holds with no key sentence
    ((Fintype.card B = 1 ∨ (Fintype.card B = 2 ∧ m = 1)) → LEVONE.FORM cs χ m ∧ ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev)

theorem unitProof_LEVELONER_free : UNIT_LEVELONER_free := by
  intro B W _ _ M _ _ cs hM χ m hm
  have hCc : LEVONE.FORM cs χ m → ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev := by
    rintro ⟨Ψ, hΨ, hR, f, hf, hpos⟩ Q hQ s
    obtain ⟨P, hP, hP'⟩ := LEVONE.good_near hM χ hm hΨ hR (by omega) hf hQ fun z hz => hpos z hz.1 hz.2
    obtain ⟨Ph, -, h⟩ := LEVONE.red_all_free hM χ hm hΨ hP hP'
    have hE : ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), MILROT.CpfEquiv χ m (LEVONE.vtA hM χ hm) (LEVONE.vtA_rot hM χ hm).inv hQ.Lev := fun Q hQ =>
      letI := LEVONE.vtA hM χ hm
      haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨(LEVONE.vtA_rot hM χ hm).inv⟩
      (LEVONE.cpf_cone hM χ hm hΨ).trans (h.gequiv.trans (MILROT.lev_same (by omega) hP hQ))
    cases s with
    | false => exact ⟨_, LEVONE.vtA_rot hM χ hm, hE Q hQ⟩
    | true => exact ⟨_, LEVONE.vtB_rot hM χ hm, LEVONE.sign_two hM χ hm hQ (hE _ hQ.cj)⟩
  refine ⟨fun Ψ hΨ P hP hpos => LEVONE.red_all_free hM χ hm hΨ hP fun z hz => hpos z hz.1 hz.2, LEVONE.form_of_key hM χ hm, hCc, fun hc => ?_⟩
  have hF : LEVONE.FORM cs χ m := by
    rcases hc with hc | ⟨hc, rfl⟩
    · obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hc
      obtain ⟨f, hf, hpos⟩ := LEVONE.form_one hM χ hm hi
      exact ⟨Homeomorph.refl _, ⟨fun _ _ => rfl, fun _ => rfl⟩, fun t ht z => ⟨t, ht, rfl⟩, f, ⟨hf.hom, hf.inv⟩, hpos⟩
    · obtain ⟨f, hf, hpos⟩ := LEVONE.form_two hM χ hc
      exact ⟨Homeomorph.refl _, ⟨fun _ _ => rfl, fun _ => rfl⟩, fun t ht z => ⟨t, ht, rfl⟩, f, hf, hpos⟩
  exact ⟨hF, hCc hF⟩

end
end

noncomputable section
namespace MilnorFibres.LevelOneFree
open F1 F16
open MvPolynomial (eval)
open MILROT
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

/-- the conclusion of Theorem 1.1 at the level one -/
def Main (χ : Bicolouring cs) : Prop :=
  (∃ Q : MvPolynomial B ℂ, IsGood cs (1 * χ.order + 2) Q) ∧
  ∀ (Q : MvPolynomial B ℂ) (hQ : IsGood cs (1 * χ.order + 2) Q) (s : Bool),
    ∃ (a : MulAction (GG cs (1 * χ.order + 2)) (VT χ 1)) (h : IsRot χ 1 s a), CpfEquiv χ 1 a h.inv hQ.Lev

/-- **Remark 9.3**, without a cited hypothesis. Hand proof and fidelity: the head of the file. -/
theorem level_one (hM : F16.IsIrreducible M) (χ : Bicolouring cs) :
    (∀ (Ψ : (B → ℂ) ≃ₜ (B → ℂ)), (∀ (w : W) z, Ψ (LINEZ.gC cs w z) = LINEZ.gC cs w (Ψ z)) → (∀ z, Ψ (LEVONE.eta χ 1 • z) = LEVONE.eta χ 1 • Ψ z) →
      (∀ z, Ψ '' {y | ∃ r : ℝ, 0 < r ∧ y = r • z} = {y | ∃ r : ℝ, 0 < r ∧ y = r • Ψ z}) →
      ∀ f : MvPolynomial B ℂ, f.IsHomogeneous (1 * χ.order + 2) → (∀ (w : W) z, eval (LINEZ.gC cs w z) f = eval z f) →
        (∀ y ∈ Ψ '' LEVONE.Cone χ 1, y ≠ 0 → 0 < (eval y f).re) → Main χ) ∧
    (Fintype.card B ≤ 2 → Main χ) := by
  haveI : Nonempty B := hM.1
  obtain ⟨-, -, h3, h4⟩ := unitProof_LEVELONER_free B W M cs hM χ 1 le_rfl
  have hex : ∃ Q : MvPolynomial B ℂ, IsGood cs (1 * χ.order + 2) Q := OddJoin.good_ex χ 1 hM le_rfl
  refine ⟨fun Ψ k1 k2 k3 f f1 f2 f3 => ⟨hex, h3 ⟨Ψ.symm, ⟨fun w z => ?_, fun z => ?_⟩, fun t ht z => ?_, f, ⟨f1, f2⟩, fun z hz hc => f3 z ⟨_, hc, Ψ.apply_symm_apply z⟩ hz⟩⟩, fun hB => ⟨hex, (h4 ?_).2⟩⟩
  · rw [Homeomorph.symm_apply_eq, k1, Ψ.apply_symm_apply]
  · rw [Homeomorph.symm_apply_eq, k2, Ψ.apply_symm_apply]
  · have : t • z ∈ Ψ '' {y | ∃ r : ℝ, 0 < r ∧ y = r • Ψ.symm z} := by
      rw [k3]; exact ⟨t, ht, by rw [Ψ.apply_symm_apply]⟩
    obtain ⟨y, ⟨r, hr, rfl⟩, e⟩ := this
    exact ⟨r, hr, by rw [Homeomorph.symm_apply_eq, e]⟩
  · have := Fintype.card_pos (α := B)
    omega
end MilnorFibres.LevelOneFree
end
#print axioms MilnorFibres.LevelOneFree.level_one
