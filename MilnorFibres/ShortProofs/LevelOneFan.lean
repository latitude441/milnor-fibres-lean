/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.LevelOneReduction
import Library.MilnorTools.CompatPTl

/-!
# Remark 9.3: good forms, the fan and the fixed complexes at the level m = 1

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
\begin{theorem}
Let $m\ge2$. There is a complete simplicial fan in the real vector space $\VC$ whose rays are spanned by the pairwise different vectors $\rho_1(v)$ and $\rho_2(v)$, for the vertices $v$ of $\Delta$. For $\nu=1,2$ and a set $A$ of vertices, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of the fan if and only if $A$ is a face of $\Delta$. The fan is stable under $W$, under $\zeta$ and under complex conjugation, and
\[
\zeta\rho_1(v)=\rho_2(v),\qquad\zeta\rho_2(v)=\rho_1(Rv),\qquad\overline{\rho_\nu(v)}=\rho_\nu(S_\nu v)
\]
for two automorphisms $S_1$ and $S_2=R^{-1}S_1$ of $\Delta$.
\end{theorem}
\begin{theorem}
Let $m\ge2$, $H\le G$ and $s=\dim_\C E_H$. The fixed set $|\Delta|^H$ has dimension at most $s-1$, and it is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$. It is empty for $s=0$.
\end{theorem}

HAND PROOF.
1. Good forms: for `m = 1` a good form is a form of degree `h+2` of the library theorem on odd joins, for each irreducible `W`.
2. The fan (`fan_level`): the library theorem `FANONE.fan_ex` gives for each `m ≥ 1` a complete simplicial fan on the vectors `ρ_1(v), ρ_2(v)`, with the faces of `Δ` as the cones of each copy, and with the vertex maps of `W`, `ζ` and
conjugation as maps of the cones. Let a linear map `T` take the vector of each vertex `a` to the vector of `τ(a)`. The vectors of two different vertices span different rays, so `τ` is one-to-one on a cone,
and `T` maps the cone of `c` onto the cone of `τ(c)`. This holds for `w`, for `ζ` and for conjugation. Conjugation has the square `1`, so `S_ν(S_ν v)` and `v` have the same vector, and `S_ν² = 1`.
3. The fixed complexes (`fixed_level_one`): `Δ` and `C_1 \ {0}` are homotopy equivalent for the group `W × μ_D` (`LEVONE.cpf_cone`). So the fixed sets of `H` are homotopy equivalent, and the fixed set of the cone is a
wedge of `(D-1)^s` spheres of dimension `s-1`. For the dimension: let `x` be a fixed point with the support `t`. The group `H` permutes `t`, and `x` is constant on the orbits. The sums of the
vectors `ρ_1(v)` over the orbits are independent elements of `E_H`, because the vectors of a face are independent over `ℂ`. So `t` has at most `s` orbits, and the points with the support `t` lie in an affine
space of dimension at most `s-1`. There are finitely many supports.

FIDELITY STATEMENT
`good_level_one`: a good form of degree `h+2` exists for each irreducible `W`.
`fan_level`: all clauses of Theorem 2.1, for every `m ≥ 1`, so for `m = 1`. `V_ℂ` is the real space of the pairs `(x, y) = x + iy`; `ray χ m false v` is `ρ_1(v)` and `ray χ m true v` is `ρ_2(v)`; `rotL θ` is the
multiplication by `exp(iθ)`; `cj` is conjugation; `cpfL cs χ m` is `Δ`; `S12 χ m false` is `S_1` and `S12 χ m true` is `S_2`. The map `fuR` is the INVERSE of the printed rotation `R`: so `ζρ_2(v) = ρ_1(Rv)` is stated as
`ζρ_2(fuR v) = ρ_1(v)`, and `S_2 = R⁻¹S_1` is `S_2 = fuR S_1`.
`fixed_level_one`: Theorem 2.2 for `m = 1`, for each subgroup `H` of `W × μ_D`: finitely many affine subspaces of dimension at most `s-1` cover the fixed set, this is the clause on the dimension; the fixed set is homotopy
equivalent to a wedge of `(D-1)^s` spheres of dimension `s-1`; it is empty for `s = 0`. `IsRot` says that the action of `W × μ_D` is the one of the paper.
No cited hypothesis.

READER VERDICTS

* `fan_level`: STRONGER than the printed statement 9.3: All parts of Theorem 2.1 (complete simplicial fan, different rays, faces, stability, the three formulas, S_1 and S_2=R^-1 S_1), for every m>=1, so also m=1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `fixed_level_one`: SAME as the printed statement 9.3: Theorem 2.2 at m=1: dimension at most s-1, wedge of (D-1)^s spheres of dimension s-1, empty for s=0; the generator acts as R. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `good_level_one`: SAME as the printed statement 9.3: Good forms of degree h+2 exist. Follows from `good_forms_level_one`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MilnorFibres.LevelOneFan
open F1 F16 F18 F74 MILROT N3REC HXP3T95HT Module
open FUSSRED (Cop lft S12)
open FUSSRAY (ray cj wL)
open FUSS (FussVtx)
open R3EVEN (fuAct fuR)
open P1OF (cpfL)
open ROTCM (rotL)
open scoped ContinuousMap
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
attribute [local instance high] Finset.decidableDforallFinset
attribute [local instance] F16.AtomOf.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

section Orb
/-- the number of the orbits of `H` on a stable set of independent vectors is at most the dimension of the fixed space -/
theorem orb_le {G A Z : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A] [AddCommGroup Z] [Module ℂ Z] [DistribMulAction G Z] (H : Subgroup G) (F : Submodule ℂ Z)
    [FiniteDimensional ℂ F] (hF : ∀ z, z ∈ F ↔ ∀ g ∈ H, g • z = z) (f : A → Z) (hf : ∀ (g : G) v, f (g • v) = g • f v) (t : Finset A) (ht : ∀ g ∈ H, ∀ v ∈ t, g • v ∈ t)
    (hli : ∀ c : A → ℂ, ∑ v ∈ t, c v • f v = 0 → ∀ v ∈ t, c v = 0) :
    Nat.card {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} ≤ finrank ℂ F := by
  classical
  let qm : A → MulAction.orbitRel.Quotient H A := fun v => Quotient.mk'' v
  haveI : Finite (MulAction.orbitRel.Quotient H A) := Quotient.finite _
  letI : Fintype {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, qm v = o} := Fintype.ofFinite _
  have hq : ∀ (g : G) (_ : g ∈ H) v, qm (g • v) = qm v := fun g hg v => Quotient.sound' ⟨⟨g, hg⟩, rfl⟩
  let U : {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, qm v = o} → Z := fun o => ∑ v ∈ t.filter fun v => qm v = o.1, f v
  have hU : ∀ o, U o ∈ F := fun o => (hF _).2 fun g hg => by
    show g • ∑ v ∈ _, f v = _
    rw [Finset.smul_sum]
    refine Finset.sum_nbij' (fun v => g • v) (fun v => g⁻¹ • v) (fun v hv => ?_) (fun v hv => ?_) (fun v _ => inv_smul_smul g v) (fun v _ => smul_inv_smul g v) fun v _ => (hf g v).symm
    · rw [Finset.mem_filter] at hv ⊢; exact ⟨ht g hg v hv.1, (hq g hg v).trans hv.2⟩
    · rw [Finset.mem_filter] at hv ⊢; exact ⟨ht _ (H.inv_mem hg) v hv.1, (hq _ (H.inv_mem hg) v).trans hv.2⟩
  have hI : LinearIndependent ℂ fun o => (⟨U o, hU o⟩ : F) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd
    have hd' : ∑ o, d o • U o = 0 := by
      have := congrArg Subtype.val hd
      simpa using this
    let c : A → ℂ := fun v => if hv : ∃ w ∈ t, qm w = qm v then d ⟨_, hv⟩ else 0
    have hc : ∀ v (hv : v ∈ t) o, qm v = o.1 → c v = d o := fun v hv o h => by
      have h7 : ∃ w ∈ t, qm w = qm v := ⟨v, hv, rfl⟩
      show (if hv : ∃ w ∈ t, qm w = qm v then d ⟨_, hv⟩ else 0) = d o
      rw [dif_pos h7]
      exact congrArg d (Subtype.ext h)
    have h5 : ∑ v ∈ t, c v • f v = 0 := by
      rw [← hd']
      have h6 : ∀ o, d o • U o = ∑ v ∈ t, if qm v = o.1 then c v • f v else 0 := fun o => by
        rw [Finset.smul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v hv => ?_
        split_ifs with h
        · rw [hc v hv o h]
        · rfl
      rw [Finset.sum_congr rfl fun o _ => h6 o, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.sum_eq_single ⟨qm v, v, hv, rfl⟩ (fun o _ ho => if_neg fun h => ho (Subtype.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    intro o
    obtain ⟨v, hv, e⟩ := o.2
    rw [← hc v hv o e]; exact hli c h5 v hv
  rw [Nat.card_eq_fintype_card]
  exact hI.fintype_card_le_finrank

/-- the functions on a stable set `t` that are constant on the orbits of `H` and have the sum of `x` lie in an affine subspace whose dimension is less than the number of the orbits -/
theorem orb_affine {G A : Type} [Group G] [Fintype A] [DecidableEq A] [MulAction G A] (H : Subgroup G) (t : Finset A) (x : A → ℝ) (h1 : ∑ v, x v = 1) (hx : ∀ v, v ∉ t → x v = 0) (hx' : ∀ g ∈ H, ∀ v, x (g • v) = x v) :
    ∃ S : AffineSubspace ℝ (A → ℝ), finrank ℝ S.direction + 1 ≤ Nat.card {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} ∧
      ∀ y : A → ℝ, ∑ v, y v = 1 → (∀ v, v ∉ t → y v = 0) → (∀ g ∈ H, ∀ v, y (g • v) = y v) → y ∈ S := by
  classical
  let U : Submodule ℝ (A → ℝ) :=
    { carrier := {f | (∀ v, v ∉ t → f v = 0) ∧ ∀ g ∈ H, ∀ v, f (g • v) = f v}
      zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
      add_mem' := fun {a b} ha hb => ⟨fun v hv => by simp [ha.1 v hv, hb.1 v hv], fun g hg v => by simp [ha.2 g hg v, hb.2 g hg v]⟩
      smul_mem' := fun c a ha => ⟨fun v hv => by simp [ha.1 v hv], fun g hg v => by simp [ha.2 g hg v]⟩ }
  let sm : (A → ℝ) →ₗ[ℝ] ℝ := ∑ v, LinearMap.proj v
  have hsm : ∀ f, sm f = ∑ v, f v := fun f => by simp [sm]
  let K : Submodule ℝ (A → ℝ) := U ⊓ LinearMap.ker sm
  have hxU : x ∈ U := ⟨hx, hx'⟩
  have hlt : K < U := lt_of_le_of_ne inf_le_left fun h => by
    have h2 : x ∈ K := by rw [h]; exact hxU
    have h3 : sm x = 0 := h2.2
    rw [hsm, h1] at h3; exact one_ne_zero h3
  haveI : Finite (MulAction.orbitRel.Quotient H A) := Quotient.finite _
  letI : Fintype {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} := Fintype.ofFinite _
  let L : U →ₗ[ℝ] ({o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} → ℝ) :=
    { toFun := fun f o => f.1 o.2.choose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ t
    · have h2 : ∃ w ∈ t, (Quotient.mk'' w : MulAction.orbitRel.Quotient H A) = Quotient.mk'' v := ⟨v, hv, rfl⟩
      have h3 : f.1 h2.choose = 0 := congrFun hf ⟨Quotient.mk'' v, h2⟩
      obtain ⟨g, hg⟩ := Quotient.exact' h2.choose_spec.2
      have h4 : (g : G) • v = h2.choose := hg
      rw [← h4, f.2.2 g g.2] at h3
      exact h3
    · exact f.2.1 v hv
  have hc : finrank ℝ U ≤ Nat.card {o : MulAction.orbitRel.Quotient H A // ∃ v ∈ t, Quotient.mk'' v = o} := by
    have h2 := LinearMap.finrank_le_finrank_of_injective hL
    rwa [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h2
  refine ⟨AffineSubspace.mk' x K, ?_, fun y a b c => ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact (Submodule.finrank_lt_finrank_of_lt hlt).trans_le hc
  · rw [AffineSubspace.mem_mk']
    refine ⟨U.sub_mem ⟨b, c⟩ hxU, ?_⟩
    change sm (y - x) = 0
    rw [map_sub, hsm, hsm, a, h1, sub_self]
end Orb

section Fix
variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm1 : 1 ≤ m)
include hM hm1 in
theorem rc_li {t : Finset (VT χ m)} (ht : t ∈ Kx χ m) (c : VT χ m → ℂ) (h : ∑ v ∈ t, c v • rc χ (m := m) (vv v) = 0) : ∀ v ∈ t, c v = 0 := by
  have h1 := (FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm1).2.2.1 _ (mem_Kx.1 ht) false
  have hI : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), kap cs (rotL B (Real.pi / 2) z) = Complex.I • kap cs z := fun z => by
    rw [kap_rot]; congr 1; push_cast; exact Complex.exp_pi_div_two_mul_I
  have hre : ∀ (r : ℝ) (z : B → ℂ), r • z = (r : ℂ) • z := fun r z => (algebraMap_smul ℂ r z).symm
  rw [Fintype.linearIndependent_iff] at h1
  -- the real coefficients
  let q : FussVtx B → ℂ := fun x => if hx : ∃ v : VT χ m, vv v = x then c hx.choose else 0
  have hq : ∀ v, q (vv v) = c v := fun v => by
    have hx : ∃ v' : VT χ m, vv v' = vv v := ⟨v, rfl⟩
    show (if hx : ∃ v' : VT χ m, vv v' = vv v then c hx.choose else 0) = _
    rw [dif_pos hx, vv_inj hx.choose_spec]
  have h2 := h1 (Sum.elim (fun x => (q x.1).re) fun x => (q x.1).im) ?_
  · intro v hv
    have hv' : vv v ∈ t.image vv := Finset.mem_image_of_mem _ hv
    have a1 := h2 (Sum.inl ⟨_, hv'⟩)
    have a2 := h2 (Sum.inr ⟨_, hv'⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, hq] at a1 a2
    exact Complex.ext a1 a2
  · apply (kap cs).injective
    rw [Fintype.sum_sum_type, map_add, map_sum, map_sum, map_zero, ← Finset.sum_add_distrib, ← h]
    simp only [Sum.elim_inl, Sum.elim_inr, map_smul, hI]
    refine Eq.trans (Finset.sum_coe_sort (t.image vv) fun x => (q x).re • kap cs (ray χ m false x) + (q x).im • Complex.I • kap cs (ray χ m false x)) ?_
    rw [Finset.sum_image vv_inj.injOn]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hq, hre, hre, smul_smul, ← add_smul, Complex.re_add_im]; rfl

include hM hm1 in
/-- the dimension of the fixed set -/
theorem dim_le (H : Subgroup (GG cs (m * χ.order + 2))) : letI := LEVONE.vtA hM χ hm1; haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨(LEVONE.vtA_rot hM χ hm1).inv⟩
    ∃ 𝒜 : Set (AffineSubspace ℝ (VT χ m → ℝ)), 𝒜.Finite ∧ (∀ A ∈ 𝒜, finrank ℝ A.direction + 1 ≤ finrank ℂ (fxS (Z := B → ℂ) H)) ∧ ∀ x ∈ Fx H (R (Kx χ m)), ∃ A ∈ 𝒜, x.1 ∈ A := by
  letI := LEVONE.vtA hM χ hm1
  haveI : GInv (GG cs (m * χ.order + 2)) (Kx χ m) := ⟨(LEVONE.vtA_rot hM χ hm1).inv⟩
  have hcell : ∀ x ∈ Fx H (R (Kx χ m)), ∃ t ∈ Kx χ m, (∀ v, v ∈ t ↔ x.1 v ≠ 0) ∧ (∀ g ∈ H, ∀ v ∈ t, g • v ∈ t ∧ x.1 (g • v) = x.1 v) ∧
        Nat.card {o : MulAction.orbitRel.Quotient H (VT χ m) // ∃ v ∈ t, Quotient.mk'' v = o} ≤ finrank ℂ (fxS (Z := B → ℂ) H) := fun x hx => by
    classical
    obtain ⟨h0, h2, s, hs, h1⟩ := mem_co.1 x.2
    let t : Finset (VT χ m) := Finset.univ.filter fun v => x.1 v ≠ 0
    have hmt : ∀ v, v ∈ t ↔ x.1 v ≠ 0 := fun v => by simp [t]
    have hts : t ⊆ s := fun v hv => by
      by_contra hn; exact (hmt v).1 hv (h1 v hn)
    have ht : t ∈ Kx χ m := by
      have hc : IsComplex (cpfL cs χ m) := FUSSRAY.cpf_cx (CoxFactor.mk B M W cs (P1MKB.swapC χ) hM) (χ := χ) rfl hm1
      exact mem_Kx.2 (hc.2 _ (mem_Kx.1 hs) _ (Finset.image_subset_image hts))
    have hinv : ∀ g ∈ H, ∀ v, x.1 (g • v) = x.1 v := fun g hg v => by
      have := smulR_app g x v
      rwa [hx g hg] at this
    have hgt : ∀ g ∈ H, ∀ v ∈ t, g • v ∈ t := fun g hg v hv => (hmt _).2 (by rw [hinv g hg]; exact (hmt v).1 hv)
    refine ⟨t, ht, hmt, fun g hg v hv => ⟨hgt g hg v hv, hinv g hg v⟩, ?_⟩
    exact orb_le H (fxS (Z := B → ℂ) H) (fun z => Iff.rfl) (fun v => rc χ (m := m) (vv v)) (fun g v => LEVONE.mvx_rc hM χ hm1 g v) t hgt (rc_li hM χ hm1 ht)
  classical
  have hfix : ∀ x ∈ Fx H (R (Kx χ m)), ∀ g ∈ H, ∀ v, x.1 (g • v) = x.1 v := fun x hx g hg v => by
    have := smulR_app g x v
    rwa [hx g hg] at this
  have hA : ∀ x : {x // x ∈ Fx H (R (Kx χ m))}, ∃ A : AffineSubspace ℝ (VT χ m → ℝ), finrank ℝ A.direction + 1 ≤ finrank ℂ (fxS (Z := B → ℂ) H) ∧
      ∀ y ∈ Fx H (R (Kx χ m)), (∀ v, y.1 v ≠ 0 ↔ x.1.1 v ≠ 0) → y.1 ∈ A := fun x => by
    obtain ⟨t, -, ht, -, hn⟩ := hcell x.1 x.2
    have hs : ∀ y : R (Kx χ m), (∀ v, y.1 v ≠ 0 ↔ x.1.1 v ≠ 0) → ∀ v, v ∉ t → y.1 v = 0 := fun y hy v hv => by
      by_contra h; exact hv ((ht v).2 ((hy v).1 h))
    obtain ⟨S, h1, h2⟩ := orb_affine H t x.1.1 (mem_co.1 x.1.2).2.1 (hs x.1 fun v => Iff.rfl) (hfix x.1 x.2)
    exact ⟨S, h1.trans hn, fun y hy hy' => h2 y.1 (mem_co.1 y.2).2.1 (hs y hy') (hfix y hy)⟩
  choose A hA1 hA2 using hA
  -- one subspace for each support
  let sup : {x // x ∈ Fx H (R (Kx χ m))} → Finset (VT χ m) := fun x => Finset.univ.filter fun v => x.1.1 v ≠ 0
  have hfin : (Set.range sup).Finite := Set.toFinite _
  refine ⟨(fun s : Set.range sup => A s.2.choose) '' Set.univ, (@Set.finite_univ _ hfin.to_subtype).image _, ?_, fun x hx => ?_⟩
  · rintro _ ⟨s, -, rfl⟩; exact hA1 _
  · have hs : ∃ y, sup y = sup ⟨x, hx⟩ := ⟨_, rfl⟩
    refine ⟨_, ⟨⟨sup ⟨x, hx⟩, hs⟩, trivial, rfl⟩, hA2 _ x hx fun v => ?_⟩
    have h1 := congrArg (fun s : Finset (VT χ m) => v ∈ s) hs.choose_spec
    simp only [sup, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at h1
    exact h1.symm
end Fix

/-- **Theorem 2.1 for every `m ≥ 1`, so also for `m = 1`.** Hand proof and fidelity: the head of the file. -/
theorem fan_level (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
    ∃ Φ : Finset (Finset (Cop Bool (FussVtx B))),
      -- a complete simplicial fan in `V_ℂ` with the vectors `ρ_ν(v)`; in each copy `ν` a set of vertices spans a cone if and only if it is a face of `Δ`
      IsCompleteFan ⊤ (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) Φ ∧ (∀ (b : Bool) (s : Finset (FussVtx B)), s.image (Cop.mk b) ∈ Φ ↔ s ∈ cpfL cs χ m) ∧
      -- the vectors `ρ_1(v)`, `ρ_2(v)` are not `0`, and no two of them span the same ray
      (∀ v ∈ verts (cpfL cs χ m), ∀ b, ray χ m b v ≠ 0 ∧ ∀ v' ∈ verts (cpfL cs χ m), ∀ b' (c : ℝ), 0 < c → ray χ m b v = c • ray χ m b' v' → b = b' ∧ v = v') ∧
      -- `W`, `ζ = exp(π i/(mh+2))` and complex conjugation map the cones of the fan to cones of the fan
      (∀ c ∈ Φ, (∀ w : W, ∃ c' ∈ Φ, wL cs w '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c') ∧
        (∃ c' ∈ Φ, rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c') ∧
        ∃ c' ∈ Φ, cj '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c') ∧
      -- the formulas for `ζ` and conjugation on the vectors; `fuR` is the inverse of the printed rotation `R`
      (∀ v ∈ verts (cpfL cs χ m), fuR χ m v ∈ verts (cpfL cs χ m) ∧
        rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m false v) = ray χ m true v ∧ rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m true (fuR χ m v)) = ray χ m false v ∧
        (∀ b, S12 χ m b v ∈ verts (cpfL cs χ m) ∧ cj (ray χ m b v) = ray χ m b (S12 χ m b v)) ∧ S12 χ m true v = fuR χ m (S12 χ m false v)) ∧
      -- `S_1` and `S_2` are automorphisms of `Δ`: involutions of the vertices that map faces to faces
      ∀ b, (∀ s ∈ cpfL cs χ m, s.image (S12 χ m b) ∈ cpfL cs χ m) ∧ ∀ v ∈ verts (cpfL cs χ m), S12 χ m b (S12 χ m b v) = v := by
  classical
  obtain ⟨Φ, h⟩ := FANONE.fan_ex cs hM χ hm
  have U := FUSSRAY.unitProof_FUSSRAY B W M cs hM χ m hm
  have face : ∀ b, ∀ s ∈ cpfL cs χ m, s.image (S12 χ m b) ∈ cpfL cs χ m := fun b s hs => by
    have := h.setC _ ((h.cop b s).2 hs)
    rw [Finset.image_image] at this
    refine (h.cop b _).1 ?_
    rw [Finset.image_image]
    exact this
  have vin : ∀ (T : FussVtx B → FussVtx B), (∀ s ∈ cpfL cs χ m, s.image T ∈ cpfL cs χ m) → ∀ v ∈ verts (cpfL cs χ m), T v ∈ verts (cpfL cs χ m) := fun T hT v hv => by
    have h1 := hT _ ((F18.JoinApi.mem_verts_iff _ _).1 hv)
    rw [Finset.image_singleton] at h1
    exact (F18.JoinApi.mem_verts_iff _ _).2 h1
  have cr : ∀ b, ∀ v ∈ verts (cpfL cs χ m), cj (ray χ m b v) = ray χ m b (S12 χ m b v) := fun b v hv => by
    cases b
    · exact (U.1 v hv).2.2.2.2.2.1
    · exact (U.1 v hv).2.2.2.2.2.2
  have cc : ∀ z : (B →₀ ℝ) × (B →₀ ℝ), cj (cj z) = z := fun z => by unfold cj; simp
  let cL : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  have hcL : ∀ z, cL z = cj z := fun z => rfl
  have vv0 : ∀ c ∈ Φ, ∀ a ∈ c, a.vx ∈ verts (cpfL cs χ m) := fun c hc a ha => by
    have h1 := h.fan.1.2 c hc _ (Finset.singleton_subset_iff.2 ha)
    obtain ⟨b, v⟩ := a
    exact (F18.JoinApi.mem_verts_iff _ _).2 ((h.cop b {v}).1 (by rw [Finset.image_singleton]; exact h1))
  -- a linear map that takes the vectors of a cone to the vectors of a cone
  have key : ∀ (T : ((B →₀ ℝ) × (B →₀ ℝ)) →ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ))) (τ : Cop Bool (FussVtx B) → Cop Bool (FussVtx B)), Function.Injective T →
      (∀ a, a.vx ∈ verts (cpfL cs χ m) → (τ a).vx ∈ verts (cpfL cs χ m) ∧ T (ray χ m a.cp a.vx) = ray χ m (τ a).cp (τ a).vx) → ∀ c ∈ Φ,
      T '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) (c.image τ) := fun T τ hT hτ c hc => by
    have inj : ∀ a ∈ c, ∀ a' ∈ c, τ a = τ a' → a = a' := fun a ha a' ha' e => by
      have h1 := (hτ a (vv0 c hc a ha)).2
      rw [e, ← (hτ a' (vv0 c hc a' ha')).2] at h1
      have h2 := (U.2.1 a.vx (vv0 c hc a ha) a.cp).2 a'.vx (vv0 c hc a' ha') a'.cp 1 one_pos (by rw [one_smul]; exact hT h1)
      obtain ⟨b, v⟩ := a; obtain ⟨b', v'⟩ := a'
      obtain ⟨rfl, rfl⟩ : b = b' ∧ v = v' := h2
      rfl
    ext z
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
      refine ⟨fun x => if hx : ∃ a ∈ c, τ a = x then l hx.choose else 0, fun x hx => ?_, ?_⟩
      · obtain ⟨a, ha, e⟩ := Finset.mem_image.1 hx
        have hx' : ∃ a ∈ c, τ a = x := ⟨a, ha, e⟩
        show 0 ≤ dite _ _ _
        rw [dif_pos hx']; exact hl _ hx'.choose_spec.1
      · rw [map_sum, Finset.sum_image inj]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hx' : ∃ a' ∈ c, τ a' = τ a := ⟨a, ha, rfl⟩
        show T (l a • _) = (dite _ _ _ : ℝ) • _
        rw [dif_pos hx', inj _ hx'.choose_spec.1 a ha hx'.choose_spec.2, map_smul, (hτ a (vv0 c hc a ha)).2]
    · rintro ⟨l, hl, rfl⟩
      refine ⟨∑ a ∈ c, l (τ a) • ray χ m a.cp a.vx, ⟨fun a => l (τ a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), rfl⟩, ?_⟩
      rw [map_sum, Finset.sum_image inj]
      exact Finset.sum_congr rfl fun a ha => by rw [map_smul, (hτ a (vv0 c hc a ha)).2]
  have injC : Function.Injective cL := fun x y e => by rw [← cc x, ← cc y]; exact congrArg cj e
  have cW : ∀ (w : W), ∀ c ∈ Φ, wL cs w '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) (c.image (lft fun _ => fuAct cs w)) := fun w => by
    refine key (wL cs w) (lft fun _ => fuAct cs w) (fun x y e => ?_) (fun a ha => ⟨((U.1 _ ha).1 w).1, (((U.1 _ ha).1 w).2 a.cp).symm⟩)
    have h1 : ∀ u : B →₀ ℝ, F16.CoxeterSystem.geometricRepresentation cs w⁻¹ (F16.CoxeterSystem.geometricRepresentation cs w u) = u := fun u => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have back : ∀ z, wL cs w⁻¹ (wL cs w z) = z := fun z => Prod.ext (h1 z.1) (h1 z.2)
    rw [← back x, ← back y, e]
  have rz : ∀ a : Cop Bool (FussVtx B), a.vx ∈ verts (cpfL cs χ m) → (FUSSA1.zt χ m a).vx ∈ verts (cpfL cs χ m) ∧
      rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) (ray χ m a.cp a.vx) = ray χ m (FUSSA1.zt χ m a).cp (FUSSA1.zt χ m a).vx := by
    rintro ⟨b, v⟩ ha
    cases b
    · exact ⟨ha, (U.1 v ha).2.2.2.1⟩
    · have hit : ∀ k : ℕ, (fuR χ m)^[k] v ∈ verts (cpfL cs χ m) := fun k => by
        induction k with
        | zero => exact ha
        | succ k ih => rw [Function.iterate_succ_apply']; exact (U.1 _ ih).2.1
      have e2 := (U.1 _ (hit (m * χ.order + 1))).2.2.2.2.1
      have e3 := (U.2.2.2.1 v ha).1
      rw [← Function.iterate_succ_apply' (fuR χ m), Nat.succ_eq_add_one, show m * χ.order + 1 + 1 = m * χ.order + 2 from rfl, e3] at e2
      exact ⟨hit _, e2⟩
  have cZ : ∀ c ∈ Φ, rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) (c.image (FUSSA1.zt χ m)) := by
    refine key (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (FUSSA1.zt χ m) (fun x y e => ?_) rz
    have back : ∀ z, rotL B (-(Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2))) (rotL B (Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) z) = z := fun z => by
      apply (kap cs).injective
      rw [kap_rot, kap_rot, smul_smul, ← Complex.exp_add]
      have : ((-(Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2)) : ℝ) : ℂ) * Complex.I + ((Real.pi / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [this, Complex.exp_zero, one_smul]
    rw [← back x, ← back y]
    exact congrArg _ e
  have cC : ∀ c ∈ Φ, cj '' coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) c = coneOf (fun a : Cop Bool (FussVtx B) => ray χ m a.cp a.vx) (c.image (lft (S12 χ m))) :=
    fun c hc => key cL (lft (S12 χ m)) injC (fun a ha => ⟨vin _ (face a.cp) _ ha, cr a.cp _ ha⟩) c hc
  refine ⟨Φ, h.fan, h.cop, U.2.1, fun c hc => ⟨fun w => ⟨_, h.setW w c hc, cW w c hc⟩, ⟨_, h.setZ c hc, cZ c hc⟩, ⟨_, h.setC c hc, cC c hc⟩⟩, fun v hv => ?_, fun b => ⟨face b, fun v hv => ?_⟩⟩
  · refine ⟨(U.1 v hv).2.1, (U.1 v hv).2.2.2.1, (U.1 v hv).2.2.2.2.1, fun b => ⟨vin _ (face b) v hv, cr b v hv⟩, ?_⟩
    exact Function.iterate_succ_apply' (fuR χ m) (m * χ.order + 2 - m) (R3EVEN.fuS χ m v)
  · have a1 := vin _ (face b) v hv
    have a2 := vin _ (face b) _ a1
    refine ((U.2.1 _ a2 b).2 v hv b 1 one_pos ?_).2
    rw [one_smul, ← cr b _ a1, ← cr b v hv, cc]

/-- **Theorem 2.2 for `m = 1`.** Hand proof and fidelity: the head of the file. -/
theorem fixed_level_one (hM : F16.IsIrreducible M) (χ : Bicolouring cs) :
    -- `W × μ_D`, `D = h + 2`, acts on `Δ`, `exp(2πi/D)` as the rotation
    ∃ (A : MulAction (GG cs (1 * χ.order + 2)) (VT χ 1)) (hA : IsRot χ 1 false A), letI := A; haveI : GInv (GG cs (1 * χ.order + 2)) (Kx χ 1) := ⟨hA.inv⟩
      ∀ H : Subgroup (GG cs (1 * χ.order + 2)),
        -- the dimension of the fixed set is at most `s - 1`, `s = dim E_H`: finitely many affine subspaces of dimension at most `s - 1` cover it
        (∃ 𝒜 : Set (AffineSubspace ℝ (VT χ 1 → ℝ)), 𝒜.Finite ∧ (∀ A ∈ 𝒜, finrank ℝ A.direction + 1 ≤ finrank ℂ (fxS (Z := B → ℂ) H)) ∧ ∀ x ∈ Fx H (R (Kx χ 1)), ∃ A ∈ 𝒜, x.1 ∈ A) ∧
        -- it is a wedge of `(D-1)^s` spheres of dimension `s - 1`, and empty for `s = 0`
        Nonempty (Fx H (R (Kx χ 1)) ≃ₕ P7C55S.SphereWedge ((finrank ℂ (fxS (Z := B → ℂ) H) : ℤ) - 1) ((1 * χ.order + 2 - 1) ^ finrank ℂ (fxS (Z := B → ℂ) H))) ∧
        (finrank ℂ (fxS (Z := B → ℂ) H) = 0 → IsEmpty (Fx H (R (Kx χ 1)))) := by
  haveI : Nonempty B := hM.1
  have h1 : 1 ≤ 1 := le_rfl
  have hE : LEVONE.IsEqv χ 1 (Homeomorph.refl (B → ℂ)) := ⟨fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨LEVONE.vtA hM χ h1, LEVONE.vtA_rot hM χ h1, ?_⟩
  letI := LEVONE.vtA hM χ h1
  haveI : GInv (GG cs (1 * χ.order + 2)) (Kx χ 1) := ⟨(LEVONE.vtA_rot hM χ h1).inv⟩
  intro H
  obtain ⟨u⟩ := GEquiv.fxe (LEVONE.cpf_cone hM χ h1 hE) H
  obtain ⟨v⟩ := LEVONE.KP_wedge hM χ h1 hE H
  refine ⟨dim_le hM χ h1 H, ⟨u.trans v⟩, fun h0 => ⟨fun x => ?_⟩⟩
  have y := (u.trans v).toFun x
  rw [h0] at y
  have : (((0 : ℕ) : ℤ) - 1) < 0 := by norm_num
  unfold P7C55S.SphereWedge P7C55S.sphereWedgeTop at y
  rw [if_pos this] at y
  exact Empty.elim y

/-- **Good forms for `m = 1`.** -/
theorem good_level_one (hM : F16.IsIrreducible M) (χ : Bicolouring cs) : ∃ Q : MvPolynomial B ℂ, IsGood cs (1 * χ.order + 2) Q := by
  haveI : Nonempty B := hM.1
  exact OddJoin.good_ex χ 1 hM le_rfl
end MilnorFibres.LevelOneFan
end
#print axioms MilnorFibres.LevelOneFan.fan_level
#print axioms MilnorFibres.LevelOneFan.fixed_level_one
#print axioms MilnorFibres.LevelOneFan.good_level_one
