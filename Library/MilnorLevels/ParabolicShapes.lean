/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorLevels.FibreDiagram

@[expose] public section

/-!
# Hand proof and fidelity statement

Theorems of this file that the paper states: Corollary 10.3 (`CONN.parabolic`).

HAND PROOF

Corollary 10.3. Let `H` be the image of `W_X × 1` in `Aut(P)`. The reflection in a root that is orthogonal to `X` is in `W_X`, so the fixed space of `W_X` in `V` is `X`, and in `V_ℂ` it is `X_ℂ`. Under the homeomorphism `M(P) → {Q = 1}` the classes that `H` fixes are the points of `{Q = 1}` in `X_ℂ`. As `X ≠ V`, `H ≠ 1`. As `X ≠ 0`, there is `z ≠ 0` in `X_ℂ`; if `Q` were `0` on `X_ℂ`, the differential of `Q` at `z` would be `0` on `X_ℂ` and invariant under `W_X`, so it would be `0`, but `Q` is good. So `Q` has the value `1` on `X_ℂ`, and `H` fixes a class.
The normalizer of `W_X × 1` is `N_W(W_X) × μ_D`. Theorem 10.2 for `H` gives `P_X`. If `X ⊊ X'`, then `W_X'` is a proper subgroup of `W_X`; the marked faces are those of `g = 1`. The homotopy equivalence of Theorem 1.1 restricts to the points that `W_X × 1` fixes.

FIDELITY STATEMENT

* `CONN.parabolic` (Corollary 10.3). `cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `P` is any polytope of dimension `d_1 ≥ 4` (with the hypothesis of Theorem 10.1 on the dimension) with an isomorphism `s₁ : W × μ_D → Aut(P)` and an equivariant homeomorphism `Θ : M(P) → {Q = 1}`, `D = mh + 2`, `m ≥ 2`; Theorem 10.1 gives such polytopes. `Fl cs` is the set of the intersections `X ≠ 0, V` of mirrors, `WX` the pointwise stabilizer, `ParP` the polytope `P_X` with `Aut(P_X) = N_W(W_X) × μ_D` and the equivariant homeomorphism `Φ_X : M(P_X) → {Q|X_ℂ = 1}`.
The three clauses are the homotopy equivalence with the fixed set in the complex, for both signs of the rotation, and the two kinds of marked faces, whose restriction maps are the inclusions in the coordinates `Θ` and `Φ_X`. No published theorem is a hypothesis; the homotopy equivalence uses Theorem 1.1.
  AI reader verdict: WEAKER than the printed statement 10.3: parts (1) to (3) without the dimension d + codim X of P_X, which `CONN.Small.parabolic_small` has. The Lean statement was read without the proof and compared with the printed text; `MilnorFibres/CORRESPONDENCE.md` has the record.
-/

noncomputable section

open F1 F16

open Module

open MvPolynomial (eval pderiv)

open PT4.G (Cls cl)

open PU6 (IsPolytope)

open PT4.Grp (combAut)

open PT4.Mp (IsRes)

namespace CONN

/-- if a subgroup K of W fixes a point z ≠ 0 of V_C, then a good form Q has the value 1 at a point that K fixes -/
theorem restr_ne {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ} (hD : D ≠ 0) {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (K : Subgroup W) {z : B → ℂ} (hz : ∀ w ∈ K, LINEZ.gC cs w z = z) (h0 : z ≠ 0) :
    ∃ y : B → ℂ, (∀ w ∈ K, LINEZ.gC cs w y = y) ∧ eval y Q = 1 := by
  classical
  letI := Fintype.ofFinite K
  obtain ⟨u, hu, hu0⟩ : ∃ u : B → ℂ, (∀ w ∈ K, LINEZ.gC cs w u = u) ∧ eval u Q ≠ 0 := by
    by_contra hn; push Not at hn
    refine h0 (hQ.crit z fun i => ?_)
    let f : (B → ℂ) → ℂ := fun x => eval x Q
    have hd : ∀ x, DifferentiableAt ℂ f x := fun x => (MILROT.ev_smooth Q).differentiable one_ne_zero x
    have h2 : ∀ w ∈ K, ∀ v, fderiv ℂ f z (LINEZ.gC cs w v) = fderiv ℂ f z v := fun w hw v => by
      have e1 : f ∘ (LINEZ.gC cs w) = f := funext fun x => hQ.inv w x
      have e2 := fderiv_comp (𝕜 := ℂ) z (g := f) (f := LINEZ.gC cs w) (hd _) (LINEZ.gC cs w).differentiableAt
      rw [e1, (LINEZ.gC cs w).fderiv, hz w hw] at e2
      exact (DFunLike.congr_fun e2 v).symm
    have h3 : ∀ v, (∀ w ∈ K, LINEZ.gC cs w v = v) → fderiv ℂ f z v = 0 := fun v hv => by
      have e1 : HasDerivAt (fun t : ℂ => f (z + t • v)) (fderiv ℂ f z v) 0 := by
        have e3 : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
        have e4 : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by simpa using (hd z).hasFDerivAt
        exact e4.comp_hasDerivAt (0 : ℂ) e3
      have e2 : (fun t : ℂ => f (z + t • v)) = fun _ => 0 := funext fun t => hn _ fun w hw => by rw [map_add, map_smul, hz w hw, hv w hw]
      rw [e2] at e1
      exact e1.unique (hasDerivAt_const _ _)
    have h4 : ∀ v, fderiv ℂ f z v = 0 := fun v => by
      have e1 := h3 (∑ w : K, LINEZ.gC cs w.1 v) fun w hw => by
        rw [map_sum]
        refine (Finset.sum_congr rfl fun k _ => (LINEZ.gC_mul cs w k.1 v).symm).trans ?_
        exact Equiv.sum_comp (Equiv.mulLeft (⟨w, hw⟩ : K)) fun k : K => LINEZ.gC cs k.1 v
      rw [map_sum, Finset.sum_congr rfl fun w _ => h2 w.1 w.2 v, Finset.sum_const, Finset.card_univ, smul_eq_zero] at e1
      exact e1.resolve_left Fintype.card_ne_zero
    have h5 := h4 (Pi.single i 1)
    have h6 : fderiv ℂ (fun x => eval x Q) z (Pi.single i 1) = _ := MILROT.fd_grad Q z (Pi.single i 1)
    rw [h6] at h5
    simpa [Pi.single_apply] using h5
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (eval u Q)⁻¹ (Nat.pos_of_ne_zero hD)
  refine ⟨c • u, fun w hw => by rw [map_smul, hu w hw], ?_⟩
  rw [MILROT.ev_smul hQ.hom, hc, inv_mul_cancel₀ hu0]

section Flats

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)

/-- X is an intersection of mirrors: the vectors that are orthogonal to the roots in a set S -/
def IsFlatX (X : Submodule ℝ (B →₀ ℝ)) : Prop := ∃ S ⊆ roots cs, ∀ x, x ∈ X ↔ ∀ β ∈ S, F16.CoxeterMatrix.geometricForm M β x = 0

/-- the intersections X ≠ 0, V of mirrors -/
abbrev Fl : Type := {X : Submodule ℝ (B →₀ ℝ) // IsFlatX cs X ∧ X ≠ ⊥ ∧ X ≠ ⊤}

/-- W_X: the elements of W that fix X pointwise -/
def WX (X : Submodule ℝ (B →₀ ℝ)) : Subgroup W where
  carrier := {w | ∀ x ∈ X, F16.CoxeterSystem.geometricRepresentation cs w x = x}
  one_mem' := fun x _ => by rw [map_one]; rfl
  mul_mem' := fun {a b} ha hb x hx => by rw [map_mul, Module.End.mul_apply, hb x hx, ha x hx]
  inv_mem' := fun {a} ha x hx => by
    have h : F16.CoxeterSystem.geometricRepresentation cs a⁻¹ (F16.CoxeterSystem.geometricRepresentation cs a x) = x := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    rwa [ha x hx] at h

/-- the complexification X_C in the coordinates of the simple roots: the real and the imaginary part are in X -/
def XC (X : Submodule ℝ (B →₀ ℝ)) : Set (B → ℂ) := {z | ∃ a ∈ X, ∃ b ∈ X, z = CLFOLDOPP.cv a + Complex.I • CLFOLDOPP.cv b}

/-- the Milnor fibre of the restriction of Q to X_C -/
def QX (Q : MvPolynomial B ℂ) (X : Submodule ℝ (B →₀ ℝ)) : Set (B → ℂ) := {z | z ∈ XC X ∧ eval z Q = 1}

theorem cv_inj2 {a b a' b' : B →₀ ℝ} (h : CLFOLDOPP.cv a + Complex.I • CLFOLDOPP.cv b = CLFOLDOPP.cv a' + Complex.I • CLFOLDOPP.cv b') : a = a' ∧ b = b' := by
  have h1 : ∀ i, ((a i : ℝ) : ℂ) + Complex.I * ((b i : ℝ) : ℂ) = ((a' i : ℝ) : ℂ) + Complex.I * ((b' i : ℝ) : ℂ) := fun i => congrFun h i
  exact ⟨Finsupp.ext fun i => by simpa using congrArg Complex.re (h1 i), Finsupp.ext fun i => by simpa using congrArg Complex.im (h1 i)⟩

theorem cv_ex (z : B → ℂ) : ∃ a b : B →₀ ℝ, z = CLFOLDOPP.cv a + Complex.I • CLFOLDOPP.cv b :=
  ⟨Finsupp.equivFunOnFinite.symm fun i => (z i).re, Finsupp.equivFunOnFinite.symm fun i => (z i).im, funext fun i => by
    show z i = (((z i).re : ℝ) : ℂ) + Complex.I * (((z i).im : ℝ) : ℂ)
    rw [mul_comm, Complex.re_add_im]⟩

theorem gC_ab (w : W) (a b : B →₀ ℝ) : LINEZ.gC cs w (CLFOLDOPP.cv a + Complex.I • CLFOLDOPP.cv b) = CLFOLDOPP.cv (F16.CoxeterSystem.geometricRepresentation cs w a) + Complex.I • CLFOLDOPP.cv (F16.CoxeterSystem.geometricRepresentation cs w b) := by
  rw [map_add, map_smul, LINEZ.gC_cv, LINEZ.gC_cv]

/-- an intersection of mirrors is the fixed space of W_X -/
theorem mem_flat {X : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (x : B →₀ ℝ) : x ∈ X ↔ ∀ w ∈ WX cs X, F16.CoxeterSystem.geometricRepresentation cs w x = x := by
  refine ⟨fun hx w hw => hw x hx, fun h => ?_⟩
  obtain ⟨S, hS, h1⟩ := hX
  refine (h1 x).2 fun β hβ => ?_
  obtain ⟨t, -, ht⟩ := LINEZ.refl_ex cs (hS hβ)
  have h2 := h t fun y hy => by rw [ht, (h1 y).1 hy β hβ, mul_zero, zero_smul, sub_zero]
  rw [ht, sub_eq_self, smul_eq_zero] at h2
  exact (mul_eq_zero.1 (h2.resolve_right (LINEZ.root_ne cs (hS hβ)))).resolve_left two_ne_zero

/-- X_C is the fixed space of W_X in V_C -/
theorem mem_XC {X : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (z : B → ℂ) : z ∈ XC X ↔ ∀ w ∈ WX cs X, LINEZ.gC cs w z = z := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩ w hw
    rw [gC_ab, hw a ha, hw b hb]
  · intro h
    obtain ⟨a, b, rfl⟩ := cv_ex z
    have h1 : ∀ w ∈ WX cs X, F16.CoxeterSystem.geometricRepresentation cs w a = a ∧ F16.CoxeterSystem.geometricRepresentation cs w b = b := fun w hw => by
      have := h w hw
      rw [gC_ab] at this; exact cv_inj2 this
    exact ⟨a, (mem_flat cs hX a).2 fun w hw => (h1 w hw).1, b, (mem_flat cs hX b).2 fun w hw => (h1 w hw).2, rfl⟩

variable (D : ℕ)

/-- W_X × 1 -/
def HX (X : Submodule ℝ (B →₀ ℝ)) : Subgroup (MILROT.GG cs D) where
  carrier := {g | g.1 ∈ WX cs X ∧ g.2 = 1}
  one_mem' := ⟨(WX cs X).one_mem, rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨(WX cs X).mul_mem ha.1 hb.1, by show a.2 * b.2 = 1; rw [ha.2, hb.2, mul_one]⟩
  inv_mem' := fun {a} ha => ⟨(WX cs X).inv_mem ha.1, by show a.2⁻¹ = 1; rw [ha.2, inv_one]⟩

/-- the element (w, ζ) of W × μ_D -/
def gw (w : W) (ζ : rootsOfUnity D ℂ) : MILROT.GG cs D := (w, ζ)

theorem mem_HX {X : Submodule ℝ (B →₀ ℝ)} {g : MILROT.GG cs D} : g ∈ HX cs D X ↔ g.1 ∈ WX cs X ∧ g.2 = 1 := Iff.rfl

theorem HX_fix {X : Submodule ℝ (B →₀ ℝ)} (z : B → ℂ) : (∀ g ∈ HX cs D X, g • z = z) ↔ ∀ w ∈ WX cs X, LINEZ.gC cs w z = z := by
  have e : ∀ w : W, gw cs D w 1 • z = LINEZ.gC cs w z := fun w => by
    rw [MILROT.gg_smul]; show (((1 : rootsOfUnity D ℂ) : ℂˣ) : ℂ) • LINEZ.gC cs w z = _; simp
  constructor
  · intro h w hw
    rw [← e]; exact h _ ((mem_HX cs D).2 ⟨hw, rfl⟩)
  · rintro h ⟨w, ζ⟩ hg
    obtain ⟨h1, h2⟩ := (mem_HX cs D).1 hg
    have h3 : ζ = 1 := h2
    subst h3; exact (e w).trans (h w h1)

end Flats

section Par

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}

variable {d₁ : ℕ} {I : Type} {q : I → Fin d₁ → ℝ} (s₁ : MILROT.GG cs D ≃* combAut q) {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (Θ : Cls q ≃ₜ hQ.Lev)

/-- a polytope for X: its group is N_W(W_X) × μ_D and its shape space is the Milnor fibre of Q on X_C, equivariantly -/
structure ParP (Q : MvPolynomial B ℂ) (cs : CoxeterSystem M W) (D N : ℕ) (X : Submodule ℝ (B →₀ ℝ)) : Type 1 where
  dim : ℕ
  V : Type
  fin : Fintype V
  v : V → Fin dim → ℝ
  s : Subgroup.normalizer (WX cs X : Set W) × rootsOfUnity D ℂ ≃* combAut v
  Φ : Cls v ≃ₜ QX Q X
  big : N < Fintype.card V
  poly : IsPolytope v
  eqv : ∀ (u : Subgroup.normalizer (WX cs X : Set W)) (ζ : rootsOfUnity D ℂ) (c : Cls v), (Φ (s (u, ζ) • c)).1 = ((ζ : ℂˣ) : ℂ) • LINEZ.gC cs u.1 (Φ c).1

/-- the image of W_X × 1 in Aut(P) -/
def kX (X : Submodule ℝ (B →₀ ℝ)) : Subgroup (combAut q) := (HX cs D X).comap s₁.symm.toMonoidHom

theorem mem_kX {X : Submodule ℝ (B →₀ ℝ)} {k : combAut q} : k ∈ kX s₁ X ↔ (s₁.symm k).1 ∈ WX cs X ∧ (s₁.symm k).2 = 1 := mem_HX cs D

theorem nm_iff {X : Submodule ℝ (B →₀ ℝ)} (g : combAut q) : g ∈ Subgroup.normalizer (kX s₁ X : Set (combAut q)) ↔ (s₁.symm g).1 ∈ Subgroup.normalizer (WX cs X : Set W) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h w
    have h1 := h (s₁ (gw cs D w 1))
    rw [mem_kX, mem_kX, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply] at h1
    have h2 : (s₁.symm g * gw cs D w 1 * (s₁.symm g)⁻¹).2 = 1 := by
      show (s₁.symm g).2 * 1 * (s₁.symm g).2⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
    exact ⟨fun hw => (h1.1 ⟨hw, rfl⟩).1, fun hw => (h1.2 ⟨hw, h2⟩).1⟩
  · intro h k
    rw [mem_kX, mem_kX, map_mul, map_mul, map_inv]
    refine and_congr (h _) ?_
    show (s₁.symm k).2 = 1 ↔ (s₁.symm g).2 * (s₁.symm k).2 * (s₁.symm g).2⁻¹ = 1
    rw [mul_comm (s₁.symm g).2, mul_inv_cancel_right]

/-- N_W(W_X) × μ_D is the normalizer of the image of W_X × 1 -/
def nmE (X : Submodule ℝ (B →₀ ℝ)) : Subgroup.normalizer (WX cs X : Set W) × rootsOfUnity D ℂ ≃* Subgroup.normalizer (kX s₁ X : Set (combAut q)) where
  toFun p := ⟨s₁ (gw cs D p.1.1 p.2), (nm_iff s₁ _).2 (by rw [MulEquiv.symm_apply_apply]; exact p.1.2)⟩
  invFun g := (⟨(s₁.symm g.1).1, (nm_iff s₁ _).1 g.2⟩, (s₁.symm g.1).2)
  left_inv p := by
    have h : s₁.symm (s₁ (gw cs D p.1.1 p.2)) = gw cs D p.1.1 p.2 := s₁.symm_apply_apply _
    have h1 : (s₁.symm (s₁ (gw cs D p.1.1 p.2))).1 = p.1.1 := by rw [h]; rfl
    have h2 : (s₁.symm (s₁ (gw cs D p.1.1 p.2))).2 = p.2 := by rw [h]; rfl
    exact Prod.ext (Subtype.ext h1) h2
  right_inv g := Subtype.ext (by show s₁ (gw cs D (s₁.symm g.1).1 (s₁.symm g.1).2) = _; exact s₁.apply_symm_apply _)
  map_mul' p p' := Subtype.ext (by show s₁ (gw cs D (p.1.1 * p'.1.1) (p.2 * p'.2)) = s₁ (gw cs D p.1.1 p.2) * s₁ (gw cs D p'.1.1 p'.2); rw [← map_mul]; rfl)

variable {s₁} {hQ}

/-- a class is fixed by the image of W_X × 1 exactly if its point is in X_C -/
theorem fix_iff (hΘ : ∀ (g : MILROT.GG cs D) (c : Cls q), Θ (s₁ g • c) = g • Θ c) {X : Submodule ℝ (B →₀ ℝ)} (hX : IsFlatX cs X) (c : Cls q) : (∀ k ∈ kX s₁ X, k • c = c) ↔ (Θ c).1 ∈ XC X := by
  rw [mem_XC cs hX, ← HX_fix cs D]
  constructor
  · intro h g hg
    have h1 := h (s₁ g) (show s₁.symm (s₁ g) ∈ HX cs D X by rwa [MulEquiv.symm_apply_apply])
    exact congrArg Subtype.val ((hΘ g c).symm.trans (congrArg Θ h1))
  · intro h k hk
    refine Θ.injective ?_
    have h1 := hΘ (s₁.symm k) c
    rw [MulEquiv.apply_symm_apply] at h1
    rw [h1]; exact Subtype.ext (h _ hk)

theorem kX_ok (hD : D ≠ 0) (hΘ : ∀ (g : MILROT.GG cs D) (c : Cls q), Θ (s₁ g • c) = g • Θ c) (X : Fl cs) : kX s₁ X.1 ≠ ⊥ ∧ ∃ c : Cls q, ∀ k ∈ kX s₁ X.1, k • c = c := by
  obtain ⟨X, hX, h0, h1⟩ := X
  constructor
  · intro h
    refine h1 (eq_top_iff.2 fun x _ => (mem_flat cs hX x).2 fun w hw => ?_)
    have h2 : s₁ (gw cs _ w 1) ∈ kX s₁ X := (mem_kX s₁).2 (by rw [MulEquiv.symm_apply_apply]; exact ⟨hw, rfl⟩)
    rw [h, Subgroup.mem_bot, map_eq_one_iff s₁ s₁.injective] at h2
    have h3 : w = 1 := congrArg Prod.fst h2
    rw [h3, map_one]; rfl
  · obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 h0
    obtain ⟨y, hy, hy1⟩ := restr_ne hD hQ (WX cs X) (z := CLFOLDOPP.cv a) (fun w hw => by rw [LINEZ.gC_cv, hw a ha]) fun h => ha0 (Finsupp.ext fun i => by simpa [CLFOLDOPP.cv] using congrFun h i)
    refine ⟨Θ.symm ⟨y, hy1⟩, (fix_iff Θ hΘ hX _).2 ?_⟩
    rw [Θ.apply_symm_apply]; exact (mem_XC cs hX y).2 hy

end Par

theorem parabolic {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) {d₁ : ℕ} (hd : 4 ≤ d₁) (hdim : DimOK cs d₁)
    {I : Type} [Finite I] {q : I → Fin d₁ → ℝ} (hq : IsPolytope q) (s₁ : MILROT.GG cs (m * χ.order + 2) ≃* combAut q) {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (Θ : Cls q ≃ₜ hQ.Lev)
    (hΘ : ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : Cls q), Θ (s₁ g • c) = g • Θ c) (N : ℕ) :
    ∃ P : ∀ X : Fl cs, ParP Q cs (m * χ.order + 2) N X.1,
      (∀ (X : Fl cs) (b : Bool), ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m b a),
        letI := a; haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
        Nonempty (ContinuousMap.HomotopyEquiv (Cls (P X).v) {y : HXP3T95HT.R (MILROT.Kx χ m) // ∀ w ∈ WX cs X.1, gw cs (m * χ.order + 2) w 1 • y = y})) ∧
      (∀ X : Fl cs, ∃ (e : I → (P X).V) (res : Cls (P X).v → Cls q), IsRes q (P X).v e res ∧ ∀ c, (Θ (res c)).1 = ((P X).Φ c).1) ∧
      ∀ X X' : Fl cs, X.1 < X'.1 → ∃ (e : (P X').V → (P X).V) (res : Cls (P X).v → Cls (P X').v), IsRes (P X').v (P X).v e res ∧ ∀ c, ((P X').Φ (res c)).1 = ((P X).Φ c).1 := by
  classical
  haveI : Nonempty B := hM.1
  have hD : m * χ.order + 2 ≠ 0 := by omega
  haveI : NeZero (m * χ.order + 2) := ⟨hD⟩
  obtain ⟨x, hx, -⟩ := fibre_diagram cs (m * χ.order + 2) hD hd hdim hq s₁ N
  let K : Fl cs → Sb q := fun X => ⟨kX s₁ X.1, kX_ok Θ hD hΘ X⟩
  let f : ∀ X : Fl cs, Cls (x (K X)).v → B → ℂ := fun X c => (Θ ((x (K X)).res c)).1
  have hf : ∀ X, Topology.IsEmbedding (f X) := fun X => Topology.IsEmbedding.subtypeVal.comp (Θ.isEmbedding.comp (x (K X)).ce.isEmbedding)
  have hr : ∀ X, Set.range (f X) = QX Q X.1 := fun X => by
    have h1 := (x (K X)).rng
    ext z; constructor
    · rintro ⟨c, rfl⟩
      have h2 : (x (K X)).res c ∈ Set.range (x (K X)).res := ⟨c, rfl⟩
      rw [h1] at h2
      exact ⟨(fix_iff Θ hΘ X.2.1 _).1 h2, (Θ _).2⟩
    · rintro ⟨h2, h3⟩
      have h4 : Θ.symm ⟨z, h3⟩ ∈ Set.range (x (K X)).res := by
        rw [h1]; exact (fix_iff Θ hΘ X.2.1 _).2 (by rw [Θ.apply_symm_apply]; exact h2)
      obtain ⟨c, hc⟩ := h4
      exact ⟨c, by show (Θ ((x (K X)).res c)).1 = z; rw [hc, Θ.apply_symm_apply]⟩
  let Φ : ∀ X : Fl cs, Cls (x (K X)).v ≃ₜ QX Q X.1 := fun X => (hf X).toHomeomorph.trans (Homeomorph.setCongr (hr X))
  have hΦ : ∀ X c, (Φ X c).1 = (Θ ((x (K X)).res c)).1 := fun X c => rfl
  let P : ∀ X : Fl cs, ParP Q cs (m * χ.order + 2) N X.1 := fun X =>
    { dim := dm (K X), V := (x (K X)).V, fin := (x (K X)).fin, v := (x (K X)).v, s := (nmE s₁ X.1).trans (x (K X)).s, Φ := Φ X, big := (x (K X)).big, poly := (x (K X)).poly
      eqv := fun u ζ c => by
        rw [hΦ, hΦ]
        have h1 := (x (K X)).eqv (nmE s₁ X.1 (u, ζ)) c
        have h2 : (x (K X)).res (((nmE s₁ X.1).trans (x (K X)).s) (u, ζ) • c) = s₁ (gw cs _ u.1 ζ) • (x (K X)).res c := h1
        rw [h2, hΘ]; rfl }
  refine ⟨P, fun X b => ?_, fun X => ?_, fun X X' hXX => ?_⟩
  · obtain ⟨-, hall⟩ := PLZ1M.main_thm B W M cs hM χ m hm
    obtain ⟨a, h, h5⟩ := hall Q hQ b
    refine ⟨a, h, ?_⟩
    letI := a
    haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨h.inv⟩
    have h6 : N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) hQ.Lev := h5
    obtain ⟨u⟩ := h6.symm.fxe (HX cs (m * χ.order + 2) X.1)
    have e1 : ∀ z : B → ℂ, z ∈ QX Q X.1 ↔ ∃ h : eval z Q = 1, (⟨z, h⟩ : hQ.Lev) ∈ N3REC.Fx (HX cs (m * χ.order + 2) X.1) hQ.Lev := fun z => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun g hg => Subtype.ext ((HX_fix cs _ z).2 ((mem_XC cs X.2.1 z).1 h1) g hg)⟩
      · rintro ⟨h2, h1⟩
        exact ⟨(mem_XC cs X.2.1 z).2 ((HX_fix cs (m * χ.order + 2) z).1 fun g hg => congrArg Subtype.val (h1 g hg)), h2⟩
    let E : QX Q X.1 ≃ₜ N3REC.Fx (HX cs (m * χ.order + 2) X.1) hQ.Lev :=
      { toFun := fun z => ⟨⟨z.1, z.2.2⟩, ((e1 z.1).1 z.2).2⟩
        invFun := fun y => ⟨y.1.1, (e1 y.1.1).2 ⟨y.1.2, y.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have e2 : N3REC.Fx (HX cs (m * χ.order + 2) X.1) (HXP3T95HT.R (MILROT.Kx χ m)) = {y | ∀ w ∈ WX cs X.1, gw cs (m * χ.order + 2) w 1 • y = y} := by
      ext y
      exact ⟨fun h w hw => h _ ((mem_HX cs _).2 ⟨hw, rfl⟩), fun h g hg => by
        obtain ⟨w, ζ⟩ := g
        obtain ⟨h1, h2⟩ := (mem_HX cs _).1 hg
        have h3 : ζ = 1 := h2
        subst h3; exact h w h1⟩
    exact ⟨(((Φ X).trans E).toHomotopyEquiv.trans u).trans (Homeomorph.setCongr e2).toHomotopyEquiv⟩
  · obtain ⟨F⟩ := hx (K X)
    refine ⟨F.e0 1, (x (K X)).res, ?_, fun c => rfl⟩
    have h1 := F.r0 1
    simpa using h1
  · obtain ⟨F⟩ := hx (K X)
    have h1 : WX cs X'.1 < WX cs X.1 := by
      refine lt_of_le_of_ne (fun w hw y hy => hw y (hXX.le hy)) fun h => hXX.ne ?_
      ext y; rw [mem_flat cs X.2.1, mem_flat cs X'.2.1, h]
    have h2 : (K X').1 < (K X).1 := by
      have h3 : (K X').1 ≤ (K X).1 := fun k hk => (mem_kX s₁).2 ⟨h1.le ((mem_kX s₁).1 hk).1, ((mem_kX s₁).1 hk).2⟩
      refine lt_of_le_of_ne h3 fun h => h1.not_ge fun w hw => ?_
      have h4 : s₁ (gw cs _ w 1) ∈ (K X).1 := (mem_kX s₁).2 (by rw [MulEquiv.symm_apply_apply]; exact ⟨hw, rfl⟩)
      rw [← h] at h4
      have h5 := ((mem_kX s₁).1 h4).1
      rwa [MulEquiv.symm_apply_apply] at h5
    let A : Arr (K X') (K X) := ⟨1, by
      have h3 : ((K X').1 : Set (combAut q)) ⊂ (K X).1 := h2
      exact Set.ncard_lt_ncard h3, fun h hh => by simpa using h2.le hh⟩
    refine ⟨F.e (K X') A, F.ρ (K X') A, F.r1 (K X') A, fun c => ?_⟩
    have h3 : (x (K X')).res (F.ρ (K X') A c) = (1 : combAut q)⁻¹ • (x (K X)).res c := F.c1 (K X') A c
    show (Θ ((x (K X')).res (F.ρ (K X') A c))).1 = (Θ ((x (K X)).res c)).1
    rw [h3, inv_one, one_smul]

end CONN

end
