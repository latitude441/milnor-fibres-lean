/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorLevels.ParabolicShapes

/-!
# the two unnumbered claims after Theorem 10.1 and after Corollary 10.3: which elements act trivially

PRINTED TEXT:
Part (1) does not use Theorem 1.1. If $-1\in W$, then $D$ is even and $(-1,-1)\in G$ acts on $\VC$ as the identity. Then $s(-1,-1)$ is an automorphism of $P$ other than $1$ that fixes each class of realizations.

So the group $N_W(W_X)\times\mu_D$ and the inclusions between the fixed fibres are contained in the face lattices. The subgroup $W_X$ acts trivially on $\M(P_X)$. The elements $(w,\zeta)$ of the group that act trivially are those for which $w$ is the scalar $\zeta^{-1}$ on $X$, so $\zeta=\pm1$, and $W_X\times1$ has index one or two in this subgroup.

HAND PROOF.
(After 10.1.) If `w` acts on `V` as `-1`, it acts on `V_C` as `-1`. A good form `Q` of degree `D` is not `0` and is invariant, so `Q(z) = Q(-z) = (-1)^D Q(z)` and `D` is even. So `-1` is in `μ_D`,
and `(w,-1) z = -(w z) = z`. The homeomorphism `Θ` of the classes with `{Q = 1}` is equivariant, so `s(w,-1)` fixes each class; `s` is injective and `(w,-1) ≠ 1`, so `s(w,-1) ≠ 1`.
(After 10.3.) The classes are equivariantly homeomorphic to `{Q = 1} ∩ X_C`. So `(u,ζ)` acts trivially iff it fixes each point of this set. Each `y` of `X_C` with `Q(y) ≠ 0` is a multiple of such a
point, and these `y` are dense in `X_C` (a line through a point with `Q ≠ 0` meets `Q = 0` in finitely many points), so this holds iff `ζ u z = z` on `X_C`. As `u` is real and `X ≠ 0`, `ζ⁻¹` is then
real, so `ζ = 1` or `-1`. For `ζ = 1` the element `u` fixes `X`, so `u ∈ W_X`. So `W_X × 1` is the kernel of the projection of the trivial elements to `{1,-1}`, and its index is one or two.

FIDELITY STATEMENT
`minus_one_fixes`: `W` irreducible, `m ≥ 1`, `w` acts as `-1`. Then `D = m h + 2` is even, there is `ζ` in `μ_D` with `ζ = -1`, `(w,ζ)` is the identity on `V_C`, and for each polytope `v` with an isomorphism
`s : W × μ_D ≅ Aut(P)` and equivariant homeomorphisms of the classes with all good fibres (the conclusion of Theorem 10.1), `s(w,ζ) ≠ 1` and it fixes each class. `parabolic_trivial`: `x : ParP` is a polytope
as in Corollary 10.3 for a flat `X ≠ 0`; the four clauses are the four claims of the text. EXTRA CONDITION: `X ≠ 0`; for `X = 0` the fibre on `X_C` is empty, so there is no polytope. The first printed sentence
("the group ... contained in the face lattices") is a summary of the corollary and is not stated.

READER VERDICTS

* `minus_one_fixes`: STRONGER than the claim after Theorem 10.1: D even, (-1,-1) acts as the identity, s(-1,-1) is not 1 and fixes each class; for each list of points with the property 10.1(1), not only a polytope. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
* `parabolic_trivial`: STRONGER than the claim after Corollary 10.3: all printed clauses, with W_X x 1 contained in the subgroup that acts trivially and index 1 or 2; X = V and each degree D >= 1 allowed; P_X is given data, as from 10.3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
-/

noncomputable section
open F1 F16
open Module
open MvPolynomial (eval pderiv)
open PT4.G (Cls cl)
open PU6 (IsPolytope)
open PT4.Grp (combAut)
open scoped Topology
namespace MilnorFibres.TrivialActions
variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

theorem gC_neg {w : W} (h : ∀ v, F16.CoxeterSystem.geometricRepresentation cs w v = -v) (z : B → ℂ) : LINEZ.gC cs w z = -z := by
  obtain ⟨a, b, rfl⟩ := CONN.cv_ex z
  rw [CONN.gC_ab, h, h]
  funext i
  show ((-(a i) : ℝ) : ℂ) + Complex.I * ((-(b i) : ℝ) : ℂ) = -(((a i : ℝ) : ℂ) + Complex.I * ((b i : ℝ) : ℂ))
  push_cast; ring

/-- If `-1` is in `W`, then the degree of each good form is even. -/
theorem even_degree [Nonempty B] {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) {w : W} (h : ∀ v, F16.CoxeterSystem.geometricRepresentation cs w v = -v) : Even D := by
  by_contra hD
  have h0 : Q = 0 := MvPolynomial.funext fun z => by
    have h1 := hQ.inv w z
    have h2 := MILROT.ev_smul hQ.hom (-1) z
    rw [gC_neg h] at h1
    rw [neg_one_smul, h1, (Nat.not_even_iff_odd.1 hD).neg_one_pow] at h2
    rw [map_zero]
    linear_combination h2 / 2
  have h3 := hQ.crit (fun _ => 1) fun i => by rw [h0, map_zero, map_zero]
  exact one_ne_zero (congrFun h3 (Classical.arbitrary B))

theorem minus_one [Nonempty B] {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) {w : W} (h : ∀ v, F16.CoxeterSystem.geometricRepresentation cs w v = -v) :
    Even D ∧ ∃ ζ : rootsOfUnity D ℂ, ((ζ : ℂˣ) : ℂ) = -1 ∧ (∀ z : B → ℂ, CONN.gw cs D w ζ • z = z) ∧
      ∀ {d : ℕ} {V : Type} {v : V → Fin d → ℝ} (s : MILROT.GG cs D ≃* combAut v) (Θ : Cls v ≃ₜ hQ.Lev), (∀ g c, Θ (s g • c) = g • Θ c) →
        s (CONN.gw cs D w ζ) ≠ 1 ∧ ∀ c : Cls v, s (CONN.gw cs D w ζ) • c = c := by
  have he := even_degree hQ h
  refine ⟨he, ⟨-1, (mem_rootsOfUnity _ _).2 he.neg_one_pow⟩, by simp, ?_⟩
  have h1 : ∀ z : B → ℂ, CONN.gw cs D w ⟨-1, (mem_rootsOfUnity _ _).2 he.neg_one_pow⟩ • z = z := fun z => by
    rw [MILROT.gg_smul]
    show (((-1 : ℂˣ)) : ℂ) • LINEZ.gC cs w z = z
    rw [gC_neg h]; simp
  refine ⟨h1, fun s Θ hs => ⟨fun h2 => ?_, fun c => Θ.injective ?_⟩⟩
  · have h3 := s.map_eq_one_iff.1 h2
    have h4 : (((-1 : ℂˣ)) : ℂ) = 1 := congrArg (fun g : MILROT.GG cs D => ((g.2 : ℂˣ) : ℂ)) h3
    norm_num at h4
  · rw [hs]; exact Subtype.ext (h1 _)

/-- main statement after Theorem 10.1 -/
theorem minus_one_fixes (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {w : W} (hw : ∀ v, F16.CoxeterSystem.geometricRepresentation cs w v = -v) :
    Even (m * χ.order + 2) ∧ ∃ ζ : rootsOfUnity (m * χ.order + 2) ℂ, ((ζ : ℂˣ) : ℂ) = -1 ∧ (∀ z : B → ℂ, CONN.gw cs (m * χ.order + 2) w ζ • z = z) ∧
      ∀ {d : ℕ} {V : Type} {v : V → Fin d → ℝ} (s : MILROT.GG cs (m * χ.order + 2) ≃* combAut v),
        (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), ∃ Θ : Cls v ≃ₜ hQ.Lev, ∀ g c, Θ (s g • c) = g • Θ c) →
        s (CONN.gw cs (m * χ.order + 2) w ζ) ≠ 1 ∧ ∀ c : Cls v, s (CONN.gw cs (m * χ.order + 2) w ζ) • c = c := by
  have : Nonempty B := hM.1
  obtain ⟨Q, hQ⟩ := OddJoin.good_ex χ m hM hm
  obtain ⟨he, ζ, h1, h2, h3⟩ := minus_one hQ hw
  exact ⟨he, ζ, h1, h2, fun s h => by obtain ⟨Θ, hΘ⟩ := h Q hQ; exact h3 s Θ hΘ⟩

section Par
variable {X : Submodule ℝ (B →₀ ℝ)} {Q : MvPolynomial B ℂ} {N : ℕ}

/-- the group `N_W(W_X)` -/
abbrev Nm (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) : Subgroup W := Subgroup.normalizer (CONN.WX cs X : Set W)
/-- `W_X × 1` in `N_W(W_X) × μ_D` -/
def WX1 (cs : CoxeterSystem M W) (D : ℕ) (X : Submodule ℝ (B →₀ ℝ)) : Subgroup (Nm cs X × rootsOfUnity D ℂ) := ((CONN.WX cs X).subgroupOf (Nm cs X)).prod ⊥
/-- the elements of `N_W(W_X) × μ_D` that act trivially on the shape space of `P_X` -/
def Triv (x : CONN.ParP Q cs D N X) : Subgroup (Nm cs X × rootsOfUnity D ℂ) where
  carrier := {g | ∀ c : Cls x.v, x.s g • c = c}
  one_mem' := fun c => by rw [map_one, one_smul]
  mul_mem' := fun {a b} ha hb c => by rw [map_mul, mul_smul, hb, ha]
  inv_mem' := fun {a} ha c => by rw [map_inv, inv_smul_eq_iff, ha]

theorem XC_comb (hX : CONN.IsFlatX cs X) {y z : B → ℂ} (hy : y ∈ CONN.XC X) (hz : z ∈ CONN.XC X) (a b : ℂ) : a • y + b • z ∈ CONN.XC X := by
  rw [CONN.mem_XC cs hX] at hy hz ⊢
  intro w hw; rw [map_add, map_smul, map_smul, hy w hw, hz w hw]

omit [DecidableEq B] in
theorem exists_ne (hX0 : X ≠ ⊥) : ∃ a ∈ X, ∃ i, a i ≠ 0 := by
  obtain ⟨a, ha, h0⟩ := X.exists_mem_ne_zero_of_ne_bot hX0
  exact ⟨a, ha, by by_contra hn; push Not at hn; exact h0 (Finsupp.ext hn)⟩

theorem triv_iff (hD : D ≠ 0) (hQ : MILROT.IsGood cs D Q) (hX : CONN.IsFlatX cs X) (hX0 : X ≠ ⊥) (x : CONN.ParP Q cs D N X) (u : Nm cs X) (ζ : rootsOfUnity D ℂ) :
    (u, ζ) ∈ Triv x ↔ ∀ z ∈ CONN.XC X, LINEZ.gC cs u.1 z = (((ζ : ℂˣ) : ℂ))⁻¹ • z := by
  have hζ : ((ζ : ℂˣ) : ℂ) ≠ 0 := (ζ : ℂˣ).ne_zero
  constructor
  · intro h
    have h1 : ∀ y ∈ CONN.QX Q X, LINEZ.gC cs u.1 y = (((ζ : ℂˣ) : ℂ))⁻¹ • y := fun y hy => by
      have h2 := x.eqv u ζ (x.Φ.symm ⟨y, hy⟩)
      rw [h, x.Φ.apply_symm_apply] at h2
      rw [eq_inv_smul_iff₀ hζ]; exact h2.symm
    have h3 : ∀ y ∈ CONN.XC X, eval y Q ≠ 0 → LINEZ.gC cs u.1 y = (((ζ : ℂˣ) : ℂ))⁻¹ • y := fun y hy hn => by
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (eval y Q)⁻¹ (Nat.pos_of_ne_zero hD)
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_pow hD] at hc; exact inv_ne_zero hn hc.symm
      have h4 := h1 (c • y) ⟨by simpa using XC_comb hX hy hy c 0, by rw [MILROT.ev_smul hQ.hom, hc, inv_mul_cancel₀ hn]⟩
      rw [map_smul, smul_comm] at h4
      exact smul_right_injective _ hc0 h4
    obtain ⟨a, ha, i, hi⟩ := exists_ne hX0
    have ha' : CLFOLDOPP.cv a + Complex.I • CLFOLDOPP.cv 0 ∈ CONN.XC X := ⟨a, ha, 0, X.zero_mem, rfl⟩
    obtain ⟨y, hy, hy1⟩ := CONN.restr_ne hD hQ (CONN.WX cs X) ((CONN.mem_XC cs hX _).1 ha') fun h0 => hi (by
      have h5 : ((a i : ℝ) : ℂ) + Complex.I * (((0 : ℝ)) : ℂ) = 0 := congrFun h0 i
      simpa using h5)
    have hyX : y ∈ CONN.XC X := (CONN.mem_XC cs hX y).2 hy
    intro z hz
    have hcont : Continuous fun t : ℂ => eval (y + t • z) Q := (MvPolynomial.continuous_eval Q).comp (by fun_prop)
    have hne : ∀ᶠ t in 𝓝 (0 : ℂ), eval (y + t • z) Q ≠ 0 := hcont.continuousAt.eventually_ne (by simp [hy1])
    obtain ⟨t, ht, ht0⟩ := ((hne.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := {(0 : ℂ)}ᶜ))).exists
    have h6 := h3 (y + t • z) (by simpa using XC_comb hX hyX hz 1 t) ht
    have h7 := h3 y hyX (by rw [hy1]; exact one_ne_zero)
    rw [map_add, map_smul, h7, smul_add, add_right_inj, smul_comm] at h6
    exact smul_right_injective _ ht0 h6
  · intro h c
    refine x.Φ.injective (Subtype.ext ?_)
    rw [x.eqv, h _ (x.Φ c).2.1, smul_inv_smul₀ hζ]

theorem triv_scalar (hD : D ≠ 0) (hX0 : X ≠ ⊥) {u : W} {ζ : rootsOfUnity D ℂ} (h : ∀ z ∈ CONN.XC X, LINEZ.gC cs u z = (((ζ : ℂˣ) : ℂ))⁻¹ • z) :
    ((ζ : ℂˣ) : ℂ) = 1 ∨ ((ζ : ℂˣ) : ℂ) = -1 := by
  obtain ⟨a, ha, i, hi⟩ := exists_ne hX0
  have h1 := h _ ⟨a, ha, 0, X.zero_mem, rfl⟩
  rw [CONN.gC_ab] at h1
  have h2 : ((F16.CoxeterSystem.geometricRepresentation cs u a i : ℝ) : ℂ) + Complex.I * ((F16.CoxeterSystem.geometricRepresentation cs u 0 i : ℝ) : ℂ) = (((ζ : ℂˣ) : ℂ))⁻¹ * (((a i : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := congrFun h1 i
  rw [map_zero] at h2
  have h3 : (((ζ : ℂˣ) : ℂ))⁻¹ = ((F16.CoxeterSystem.geometricRepresentation cs u a i / a i : ℝ) : ℂ) := by
    have hi' : ((a i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hi
    rw [Complex.ofReal_div, eq_div_iff hi']
    simpa using h2.symm
  have h4 : ‖((ζ : ℂˣ) : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := D) (by
    have := congrArg Units.val ((mem_rootsOfUnity _ _).1 ζ.2)
    rwa [Units.val_pow_eq_pow_val, Units.val_one] at this) hD
  have h5 : ‖(((ζ : ℂˣ) : ℂ))⁻¹‖ = 1 := by rw [norm_inv, h4, inv_one]
  rw [h3, Complex.norm_real, Real.norm_eq_abs] at h5
  rcases eq_or_eq_neg_of_abs_eq h5 with h6 | h6
  · left; rw [h6, Complex.ofReal_one] at h3; exact inv_eq_one.1 h3
  · right; rw [h6, Complex.ofReal_neg, Complex.ofReal_one] at h3
    rw [← inv_inv ((ζ : ℂˣ) : ℂ), h3]; norm_num

/-- `W_X × 1` consists of the elements `(w, 1)` that act trivially -/
theorem WX1_eq (hD : D ≠ 0) (hQ : MILROT.IsGood cs D Q) (hX : CONN.IsFlatX cs X) (hX0 : X ≠ ⊥) (x : CONN.ParP Q cs D N X) :
    WX1 cs D X = (MonoidHom.snd (Nm cs X) (rootsOfUnity D ℂ)).ker ⊓ Triv x := by
  ext ⟨u, ζ⟩
  rw [Subgroup.mem_inf, triv_iff hD hQ hX hX0 x, MonoidHom.mem_ker]
  show (u ∈ (CONN.WX cs X).subgroupOf (Nm cs X) ∧ ζ ∈ (⊥ : Subgroup (rootsOfUnity D ℂ))) ↔ ζ = 1 ∧ _
  rw [Subgroup.mem_bot, Subgroup.mem_subgroupOf, and_comm]
  refine and_congr_right fun hζ => ?_
  subst hζ
  constructor
  · intro h z hz
    rw [(CONN.mem_XC cs hX z).1 hz _ h]; simp
  · intro h a ha
    have h1 := h _ ⟨a, ha, 0, X.zero_mem, rfl⟩
    rw [CONN.gC_ab] at h1
    refine (CONN.cv_inj2 (b := F16.CoxeterSystem.geometricRepresentation cs u.1 0) (b' := 0) (h1.trans ?_)).1
    simp

theorem parabolic_trivial [NeZero D] (hQ : MILROT.IsGood cs D Q) (hX : CONN.IsFlatX cs X) (hX0 : X ≠ ⊥) (x : CONN.ParP Q cs D N X) :
    (∀ (u : Nm cs X), u.1 ∈ CONN.WX cs X → ∀ c : Cls x.v, x.s (u, 1) • c = c) ∧
    (∀ (u : Nm cs X) (ζ : rootsOfUnity D ℂ), (∀ c : Cls x.v, x.s (u, ζ) • c = c) ↔ ∀ z ∈ CONN.XC X, LINEZ.gC cs u.1 z = (((ζ : ℂˣ) : ℂ))⁻¹ • z) ∧
    (∀ (u : Nm cs X) (ζ : rootsOfUnity D ℂ), (∀ c : Cls x.v, x.s (u, ζ) • c = c) → ((ζ : ℂˣ) : ℂ) = 1 ∨ ((ζ : ℂˣ) : ℂ) = -1) ∧
    WX1 cs D X ≤ Triv x ∧ ((WX1 cs D X).relIndex (Triv x) = 1 ∨ (WX1 cs D X).relIndex (Triv x) = 2) := by
  have hD : D ≠ 0 := NeZero.ne D
  have he := WX1_eq hD hQ hX hX0 x
  have hle : WX1 cs D X ≤ Triv x := he.le.trans inf_le_right
  have hsc : ∀ (u : Nm cs X) (ζ : rootsOfUnity D ℂ), (u, ζ) ∈ Triv x → ((ζ : ℂˣ) : ℂ) = 1 ∨ ((ζ : ℂˣ) : ℂ) = -1 := fun u ζ h => triv_scalar hD hX0 ((triv_iff hD hQ hX hX0 x u ζ).1 h)
  refine ⟨fun u hu => hle (show (u, (1 : rootsOfUnity D ℂ)) ∈ WX1 cs D X from ⟨hu, rfl⟩), fun u ζ => triv_iff hD hQ hX hX0 x u ζ, hsc, hle, ?_⟩
  rw [he, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  set S := (Triv x).map (MonoidHom.snd (Nm cs X) (rootsOfUnity D ℂ))
  have h1 : 0 < Nat.card S := Nat.card_pos
  have h2 : Nat.card S ≤ 2 := by
    have hinj : Function.Injective fun ζ : rootsOfUnity D ℂ => ((ζ : ℂˣ) : ℂ) := fun a b h => Subtype.ext (Units.ext h)
    have h3 : (fun ζ : rootsOfUnity D ℂ => ((ζ : ℂˣ) : ℂ)) '' (S : Set (rootsOfUnity D ℂ)) ⊆ {1, -1} := by
      rintro _ ⟨ζ, ⟨⟨u, ζ'⟩, hu, rfl⟩, rfl⟩
      exact hsc u ζ' hu
    have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
    rw [Set.ncard_image_of_injective _ hinj] at h4
    exact h4.trans (Set.ncard_insert_le _ _ |>.trans (by simp))
  omega
end Par
end MilnorFibres.TrivialActions
end
#print axioms MilnorFibres.TrivialActions.minus_one_fixes
#print axioms MilnorFibres.TrivialActions.parabolic_trivial
