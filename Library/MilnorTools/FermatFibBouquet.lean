/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.MilnorTools.CompatPTl

/-!
# The levels of good forms are wedges of spheres, and the theorems on the cone that follow

HAND PROOF. (1) The level `∑ x_i^N = 1` in `ℂ^n`, `n ≥ 2`, is homotopy equivalent to a wedge of
`(N-1)^n` spheres of dimension `n - 1` (`fermat_bouquet`; the library has this for the level of the
sum of powers). (2) `wedge_hom`: let `g` be homogeneous of degree `N` with `0` as its only critical
point. The pencil that joins `g` and `∑ x_i^N` gives a homotopy equivalence of the levels
(`MILROT.pencil`, here with the trivial group), so the level of `g` is the same wedge. (3)
`wedge_sub_free`: the same on a subspace `U`, if the gradient of `F` along `U` is not `0` off `0`: a
basis of `U` turns `F` into a form `g` as in (2) in `dim U` variables. If `dim U = 0` the level is
empty, and if `dim U = 1` it is the set of the `N` roots of an equation `a z^N = 1`. (4)
`lvl_wedge_free`: for a good form and a subgroup `H` apply (3) to the fixed space of `H`; the
condition holds, because the vector field of the good form is tangent to the fixed space and raises
`F`.

(5) Let `K` be the set of the points `≠ 0` that the given period homeomorphism takes into the cone
over the first copy of the complex, that is, the cones of the first rays of the facets. Let a form
`P` of degree `D = m h + 2` be given. By (4) and the same count for `K` the fixed sets of each
subgroup in `K` and in the level `{P = 1}` are wedges of the same kind (`same_w_free`). If `Re P >
0` on `K` (`red_pos_free`), the retraction onto `K`, which is defined off the multiple `e^(iπ/D) K`,
where `P` has negative real part, gives a left inverse up to homotopy of the map `x ↦ P(x)^(-1/D)
x`; an equivariant map with a one-sided inverse between spaces with such fixed sets is an
equivariant homotopy equivalence (`core2`; `core3` for the variant). If only `P ≠ 0` on `K` and `P`
has a continuous argument `θ` on `K` (`red_ang_free`), first turn `x` by `-θ(x)/D`; the angle is
extended to all points `≠ 0`, invariant under `W` and under rotations. (6) `red_near_free`: if `P`
is not itself good, a form `P + t Q` with small `t` is good (`near_good`), has the same sign or
argument condition, and all levels of good forms are equivalent (`lev_same`). (7) The theorems
`unitProof_MILROTRED_free` to `unitProof_MILJOIN_free` put this together with the positive forms for
the types; `rows_free` and `nocited_rows` go by the types of `W`.

FIDELITY. This is a support file; no theorem of it is in the list `MilnorFibres/CLAIMS.tsv`. The word `free` in the names says that the published theorems on the number of the
spheres are not hypotheses here. In `rows_free` the types `E_6`, `E_7`, `E_8`, `F_4` and `H_4` have
a cancellation theorem of Jacobinski as a named hypothesis; `nocited_rows` has the other types and
needs no cited theorem.
-/

namespace FermatPham

/-- Transport a homotopy type to the quotient wedge used in MilnorBouquet. -/
theorem toPaperIV {X : Type} [TopologicalSpace X] {d m : ℕ}
    (h : Nonempty (ContinuousMap.HomotopyEquiv X (N3REC.Wdg m d))) :
    PaperIV.HomotopyEquivalent X (PaperIV.SphereWedge d m) := by
  obtain ⟨e⟩ := h
  obtain ⟨w⟩ := MILROT.wdg4 d m
  exact CRGFIB.he_iff.mpr ⟨e.trans w.symm⟩

/-- The degree-N Fermat level in n complex variables. -/
theorem fermat_bouquet (n N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N) :
    PaperIV.HomotopyEquivalent
      {x : Fin n → ℂ // ∑ i, x i ^ N = 1}
      (PaperIV.SphereWedge (n - 1) ((N - 1) ^ n)) := by
  have h := N3RATL.fer_wdg n (N - 2) (by omega)
  rw [show 1 * (N - 2 + 2) = N by omega,
      show N - 2 + 1 = N - 1 by omega] at h
  exact toPaperIV (d := n - 1) (m := (N - 1) ^ n) h

/-- The same statement with the polynomial fibre of the singularities file.
Here N3RATL.pF n N is the sum of the Nth powers of the variables. -/
theorem fermat_fib_bouquet (n N : ℕ) (hn : 2 ≤ n) (hN : 2 ≤ N) :
    PaperIV.HomotopyEquivalent (CRGFIB.Fib (N3RATL.pF n N))
      (PaperIV.SphereWedge (n - 1) ((N - 1) ^ n)) := by
  have e : CRGFIB.Fib (N3RATL.pF n N) ≃ₜ N3FERM.Fer n N :=
    (Homeomorph.refl (Fin n → ℂ)).subtype fun x => by
      change MvPolynomial.eval x (N3RATL.pF n N) = 1 ↔ ∑ i, x i ^ N = 1
      rw [N3RATL.pF_ev]
  exact CRGFIB.he_left e (fermat_bouquet n N hn hN)

end FermatPham

noncomputable section

namespace NoMilnor

open MvPolynomial

theorem wedge_hom {d N : ℕ} (g : MvPolynomial (Fin d) ℂ) (hN : 2 ≤ N) (hg : g.IsHomogeneous N) (hcrit : ∀ x, NCL.Dat.grad g x = 0 ↔ x = 0) (hd : 2 ≤ d) :
    PaperIV.HomotopyEquivalent (CRGFIB.Fib g) (PaperIV.SphereWedge (d - 1) ((N - 1) ^ d)) := by
  classical
  have inv : ∀ (P : MvPolynomial (Fin d) ℂ) (γ : (⊥ : Subgroup ℂˣ)) (z : Fin d → ℂ), eval (γ • z) P = eval z P := by
    intro P γ z
    have h1 : γ = 1 := by
      ext
      rw [Subgroup.mem_bot.mp γ.2]
      rfl
    rw [h1, one_smul]
  have c1 : ∀ x : Fin d → ℂ, (∀ i, eval x (pderiv i g) = 0) → x = 0 := fun x h => (hcrit x).1 (funext fun i => h i)
  have c2 : ∀ x : Fin d → ℂ, (∀ i, eval x (pderiv i (N3RATL.pF d N)) = 0) → x = 0 := by
    intro x h
    funext i
    have hi := h i
    have h3 : pderiv i (N3RATL.pF d N) = (N : MvPolynomial (Fin d) ℂ) * X i ^ (N - 1) := by
      rw [N3RATL.pF, map_sum, Finset.sum_eq_single i]
      · simp [pderiv_pow]
      · intro j _ hj
        simp [pderiv_pow, pderiv_X_of_ne hj]
      · simp
    rw [h3] at hi
    simp only [map_mul, map_natCast, map_pow, eval_X, mul_eq_zero, Nat.cast_eq_zero] at hi
    rcases hi with hi | hi
    · omega
    · exact eq_zero_of_pow_eq_zero hi
  have h2 : (N3RATL.pF d N).IsHomogeneous N := by
    unfold N3RATL.pF
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℂ i).pow N
  obtain ⟨t, ht⟩ : ∃ t, N = t + 1 := ⟨N - 1, by omega⟩
  have F1 := MILROT.goodF_poly (G := (⊥ : Subgroup ℂˣ)) (D := t + 1) (by omega) (ht ▸ hg) (inv g) c1
  have F2 := MILROT.goodF_poly (G := (⊥ : Subgroup ℂˣ)) (D := t + 1) (by omega) (ht ▸ h2) (inv _) c2
  have e := MILROT.pencil (G := (⊥ : Subgroup ℂˣ)) (ht ▸ hg) (ht ▸ h2) F1 F2
  obtain ⟨x⟩ := e.fxe (⊥ : Subgroup (⊥ : Subgroup ℂˣ))
  have triv : ∀ (A : Type) [TopologicalSpace A] [MulAction (⊥ : Subgroup ℂˣ) A], Nonempty (N3REC.Fx (⊥ : Subgroup (⊥ : Subgroup ℂˣ)) A ≃ₜ A) := by
    intro A _ _
    exact ⟨{ toFun := fun a => a.1, invFun := fun a => ⟨a, fun h hh => by rw [Subgroup.mem_bot.mp hh, one_smul]⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl, continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }⟩
  obtain ⟨u1⟩ := triv F1.M
  obtain ⟨u2⟩ := triv F2.M
  have y : ContinuousMap.HomotopyEquiv F1.M F2.M := u1.symm.toHomotopyEquiv.trans (x.trans u2.toHomotopyEquiv)
  have z : PaperIV.HomotopyEquivalent (CRGFIB.Fib (N3RATL.pF d N)) (PaperIV.SphereWedge (d - 1) ((N - 1) ^ d)) := FermatPham.fermat_fib_bouquet d N hd hN
  obtain ⟨z'⟩ := CRGFIB.he_iff.mp z
  exact CRGFIB.he_iff.mpr ⟨y.trans z'⟩

end NoMilnor

section

section

open MvPolynomial Module Matrix Topology

namespace CRGFIB

open PaperIV (SphereWedge HomotopyEquivalent)

open NCL.Dat (grad hom_eval)

variable {n N : ℕ}

theorem wedge_sub_free (hN : 2 ≤ N) {F : MvPolynomial (Fin n) ℂ} (hF : F.IsHomogeneous N)
    (U : Submodule ℂ (Fin n → ℂ)) (hU : ∀ v ∈ U, v ≠ 0 → ∃ y ∈ U, y ⬝ᵥ grad F v ≠ 0) :
    (finrank ℂ U = 0 → IsEmpty {v : Fin n → ℂ // eval v F = 1 ∧ v ∈ U}) ∧
    (0 < finrank ℂ U → HomotopyEquivalent {v : Fin n → ℂ // eval v F = 1 ∧ v ∈ U} (SphereWedge (finrank ℂ U - 1) ((N - 1) ^ finrank ℂ U))) := by
  have hF0 : eval 0 F = 0 := by
    have h1 := hom_eval hF 0 0
    rwa [zero_smul, zero_pow (by omega), zero_mul] at h1
  refine ⟨fun h0 => ⟨fun v => ?_⟩, fun hpos => ?_⟩
  · have h1 : v.1 = 0 := by
      have h2 : U = ⊥ := Submodule.finrank_eq_zero.mp h0
      exact (Submodule.mem_bot ℂ).mp (h2 ▸ v.2.2)
    have h2 := v.2.1
    rw [h1, hF0] at h2
    exact zero_ne_one h2
  generalize hd : finrank ℂ U = d at hpos
  let b : Basis (Fin d) ℂ U := (finBasis ℂ U).reindex (finCongr hd)
  let e : U ≃ₗ[ℂ] (Fin d → ℂ) := b.equivFun
  let A : Matrix (Fin n) (Fin d) ℂ := Matrix.of fun i j => (b j : Fin n → ℂ) i
  have hA : ∀ z, A *ᵥ z = (e.symm z : Fin n → ℂ) := by
    intro z; funext i
    rw [Basis.equivFun_symm_apply]
    simp [A, mulVec, dotProduct, mul_comm]
  let g : MvPolynomial (Fin d) ℂ := aeval (fun i => ∑ j, C (A i j) * X j) F
  have hge : ∀ z, eval z g = eval (A *ᵥ z) F := by
    intro z
    rw [NCL.eval_aeval]; congr 1; congr 1; funext i; simp [mulVec, dotProduct]
  have hgd : ∀ z, grad g z = Aᵀ *ᵥ grad F (A *ᵥ z) := by
    intro z; funext s
    have h : ∀ i, pderiv s (∑ j, C (A i j) * X j : MvPolynomial (Fin d) ℂ) = C (A i s) := by
      intro i
      rw [map_sum, Finset.sum_eq_single s]
      · simp [pderiv_C_mul]
      · intro j _ hj; simp [pderiv_C_mul, pderiv_X_of_ne hj]
      · simp
    simp only [grad, g, NCBez.pderiv_aeval, map_sum, map_mul, h, eval_C, mulVec, dotProduct, transpose_apply, NCL.eval_aeval]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm]; congr 2; congr 1; funext i; simp [mulVec, dotProduct]
  have hgh : g.IsHomogeneous N := by
    have h1 := hF.aeval (fun i => ∑ j, C (A i j) * X j : Fin n → MvPolynomial (Fin d) ℂ) (n := 1) (fun i => IsHomogeneous.sum _ _ _ fun j _ => by
      have := (isHomogeneous_C (Fin d) (A i j)).mul (isHomogeneous_X ℂ j); rwa [zero_add] at this)
    rwa [one_mul] at h1
  have hcrit : ∀ z, grad g z = 0 ↔ z = 0 := by
    refine fun z => ⟨fun hz => ?_, fun hz => by rw [hz]; exact hom_zero hgh hN⟩
    by_contra hne
    have hv : (e.symm z : Fin n → ℂ) ≠ 0 := fun h => hne (by
      have h1 : e.symm z = 0 := Subtype.ext h
      simpa using h1)
    obtain ⟨y, hy, hy1⟩ := hU _ (e.symm z).2 hv
    apply hy1
    have h1 : y = A *ᵥ (e ⟨y, hy⟩) := by rw [hA, LinearEquiv.symm_apply_apply]
    rw [h1, ← hA, ← vecMul_transpose, ← dotProduct_mulVec, ← hgd, hz, dotProduct_zero]
  let φ : {v : Fin n → ℂ // eval v F = 1 ∧ v ∈ U} ≃ₜ Fib g :=
    { toFun := fun v => ⟨e ⟨v.1, v.2.2⟩, by rw [hge, hA, LinearEquiv.symm_apply_apply]; exact v.2.1⟩
      invFun := fun z => ⟨(e.symm z.1 : U), by rw [← hA, ← hge]; exact z.2, (e.symm z.1).2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun z => Subtype.ext (by simp)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (LinearMap.continuous_of_finiteDimensional e.toLinearMap).comp (Continuous.subtype_mk continuous_subtype_val _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp ((LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap).comp continuous_subtype_val) }
  refine he_left φ ?_
  rcases Nat.lt_or_ge d 2 with h2 | h2
  · obtain rfl : d = 1 := by omega
    have h3 : ∀ z : Fin 1 → ℂ, eval z g = eval 1 g * z 0 ^ N := by
      intro z
      have h4 := hom_eval hgh (z 0) 1
      rw [show z 0 • (1 : Fin 1 → ℂ) = z by funext i; rw [Subsingleton.elim i 0]; simp] at h4
      rw [h4, mul_comm]
    have ha : eval 1 g ≠ 0 := by
      intro h0
      have h5 : g = 0 := MvPolynomial.funext fun z => by rw [h3, h0, zero_mul, map_zero]
      have h6 := (hcrit 1).mp (by funext s; simp [grad, h5])
      exact one_ne_zero h6
    have := one_var ha (by omega) h3
    rw [pow_one]; exact this
  · exact NoMilnor.wedge_hom g hN hgh hcrit h2

end CRGFIB

end

end

end

section

set_option linter.all false

set_option autoImplicit false

noncomputable section

namespace MILROT

open Set Topology Function N3REC MvPolynomial Module

open scoped ContinuousMap

section Lvl

variable {B : Type} [Fintype B] {G : Type} [Group G] [Finite G]
  [DistribMulAction G (B → ℂ)] [SMulCommClass G ℝ (B → ℂ)] [SMulCommClass G ℂ (B → ℂ)] [ContinuousConstSMul G (B → ℂ)]

theorem lvl_wedge_free {D : ℕ} (hD : 2 ≤ D) {P : MvPolynomial B ℂ} (h1 : P.IsHomogeneous D) (hF : GoodF G D fun z => eval z P) (H : Subgroup G) :
    (finrank ℂ (fxS (Z := B → ℂ) H) = 0 → IsEmpty (Fx H hF.M)) ∧
      (0 < finrank ℂ (fxS (Z := B → ℂ) H) → Nonempty (Fx H hF.M ≃ₕ Wdg ((D - 1) ^ finrank ℂ (fxS (Z := B → ℂ) H)) (finrank ℂ (fxS (Z := B → ℂ) H) - 1))) := by
  classical
  let e : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let L : (B → ℂ) ≃ₗ[ℂ] (Fin (Fintype.card B) → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  let L' : (Fin (Fintype.card B) → ℂ) →L[ℂ] (B → ℂ) := LinearMap.toContinuousLinearMap L.symm.toLinearMap
  have hL' : ∀ v, L' v = v ∘ e := fun v => rfl
  let P' : MvPolynomial (Fin (Fintype.card B)) ℂ := rename e P
  have hP' : P'.IsHomogeneous D := h1.rename_isHomogeneous
  have hev : ∀ v, eval v P' = eval (L' v) P := fun v => eval_rename _ _ _
  let S := fxS (Z := B → ℂ) H
  let U := S.map L.toLinearMap
  have hmem : ∀ v, v ∈ U ↔ L' v ∈ S := fun v => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h7 : L' (L z) = z := L.symm_apply_apply z
      change L' (L z) ∈ S
      rw [h7]; exact hz
    · intro h; exact ⟨_, h, L.apply_symm_apply v⟩
  have hr : finrank ℂ U = finrank ℂ S := LinearEquiv.finrank_map_eq L S
  have hU : ∀ v ∈ U, v ≠ 0 → ∃ y ∈ U, y ⬝ᵥ NCL.Dat.grad P' v ≠ 0 := fun v hv h0 => by
    have hz0 : L' v ≠ 0 := fun h => h0 (L.symm.map_eq_zero_iff.1 h)
    refine ⟨L (vf G (fun z => eval z P) (L' v)), ⟨_, vf_fix ((hmem v).1 hv), rfl⟩, fun h2 => ?_⟩
    have h3 := hF.vpos hz0
    have h4 : fderiv ℂ (fun v => eval v P') v (L (vf G (fun z => eval z P) (L' v))) = fderiv ℂ (fun z => eval z P) (L' v) (vf G (fun z => eval z P) (L' v)) := by
      have h5 : (fun v => eval v P') = (fun z => eval z P) ∘ L' := funext hev
      rw [h5, fderiv_comp v ((ev_smooth P).differentiable one_ne_zero _) L'.differentiableAt, L'.fderiv]
      change fderiv ℂ (fun z => eval z P) (L' v) (L' (L _)) = _
      rw [show ∀ z, L' (L z) = z from L.symm_apply_apply]
    rw [← h4, fd_grad] at h3
    have h6 : (∑ i, (L (vf G (fun z => eval z P) (L' v))) i * eval v (pderiv i P')) = 0 := h2
    rw [h6] at h3
    simp at h3
  obtain ⟨a, b⟩ := CRGFIB.wedge_sub_free hD hP' U hU
  rw [hr] at a b
  have hi1 : ∀ v : {v : Fin (Fintype.card B) → ℂ // eval v P' = 1 ∧ v ∈ U}, L' v.1 ∈ hF.M := fun v => by
    change eval (L' v.1) P = 1; rw [← hev]; exact v.2.1
  have hi2 : Continuous fun v : {v : Fin (Fintype.card B) → ℂ // eval v P' = 1 ∧ v ∈ U} => (⟨L' v.1, hi1 v⟩ : hF.M) := (L'.continuous.comp continuous_subtype_val).subtype_mk hi1
  have hi3 : ∀ v : {v : Fin (Fintype.card B) → ℂ // eval v P' = 1 ∧ v ∈ U}, (⟨L' v.1, hi1 v⟩ : hF.M) ∈ Fx H hF.M := fun v g hg => Subtype.ext ((hmem v.1).1 v.2.2 g hg)
  let E : Fx H hF.M ≃ₜ {v : Fin (Fintype.card B) → ℂ // eval v P' = 1 ∧ v ∈ U} :=
    { toFun := fun x => ⟨L x.1.1, by rw [hev, show L' (L x.1.1) = x.1.1 from L.symm_apply_apply _]; exact x.1.2, _, fun g hg => congrArg Subtype.val (x.2 g hg), rfl⟩
      invFun := fun v => ⟨⟨L' v.1, hi1 v⟩, hi3 v⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (L.symm_apply_apply _))
      right_inv := fun v => Subtype.ext (L.apply_symm_apply _)
      continuous_toFun := ((LinearMap.continuous_of_finiteDimensional L.toLinearMap).comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := hi2.subtype_mk hi3 }
  refine ⟨fun h => ⟨fun x => (a h).false (E x)⟩, fun h => ?_⟩
  obtain ⟨u⟩ := CRGFIB.he_iff.1 (b h)
  obtain ⟨w⟩ := wdg4 (finrank ℂ S - 1) ((D - 1) ^ finrank ℂ S)
  exact ⟨E.toHomotopyEquiv.trans (u.trans w)⟩

end Lvl

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open N3REC Module

open scoped ContinuousMap

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] F16.CPFVtx.linearOrder F16.AtomOf.linearOrder F74.XiVtx.linearOrder FUSS.FussVtx.linearOrder FUSSRED.Cop.linearOrder

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

theorem red_pos_free (hW : ∀ N k, HopfW N k) {P : MvPolynomial B ℂ} (h1 : P.IsHomogeneous (m * χ.order + 2))
    (h2 : ∀ (w : W) z, MvPolynomial.eval (LINEZ.gC cs w z) P = MvPolynomial.eval z P) (hF : GoodF (GG cs (m * χ.order + 2)) (m * χ.order + 2) fun z => MvPolynomial.eval z P)
    (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (MvPolynomial.eval z P).re) :
    ∃ f' : C(hF.M, KK hM χ hm2 hst hH), Eqv (GG cs (m * χ.order + 2)) f' ∧
      GHo (GG cs (m * χ.order + 2)) (f'.comp (hF.lam.comp (inc (Q := KK hM χ hm2 hst hH) (U := hF.U) hpos))) (ContinuousMap.id _) ∧
      GHo (GG cs (m * χ.order + 2)) ((hF.lam.comp (inc (Q := KK hM χ hm2 hst hH) (U := hF.U) hpos)).comp f') (ContinuousMap.id _) := by
  have hne : ∀ z : hF.U, rr χ st m Φ' z.1 ≠ 0 := fun z h => by
    have hz : 0 < (MvPolynomial.eval z.1 P).re := z.2
    obtain ⟨y, hy, e⟩ := rr_zero hM χ hm2 hst hH (fun h0 => hF.U_ne z.2 h0) h
    have h3 : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ^ (m * χ.order + 2) = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
      have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
      push_cast; field_simp
    rw [e, ev_smul h1, h3] at hz
    have := hpos y hy
    simp at hz; linarith
  have hmem : ∀ z : hF.U, rr χ st m Φ' z.1 ∈ KK hM χ hm2 hst hH := fun z => rr_mem hM χ hm2 hst hH (hne z)
  let r : C(hF.U, KK hM χ hm2 hst hH) := ⟨fun z => ⟨rr χ st m Φ' z.1, hmem z⟩, ((rr_cont hM χ hm2 hst).comp continuous_subtype_val).subtype_mk hmem⟩
  refine hF.core2 hW (KK hM χ hm2 hst hH) hpos r (fun g z => Subtype.ext (rr_G hM χ hm2 hst hH g z.1)) (fun z => Subtype.ext (rr_id hM χ hm2 hst hH z.2)) fun H => ?_
  obtain ⟨u⟩ := KK_wedge hM χ hm2 hst hH H
  obtain ⟨a, b⟩ := lvl_wedge_free (by omega) h1 hF H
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

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open ODDPLAN (IsPkg IsSt)

open N3REC Module

open scoped ContinuousMap

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

local notation "V" => (B →₀ ℝ)

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

theorem same_w_free {P : MvPolynomial B ℂ} (h1 : P.IsHomogeneous (m * χ.order + 2))
    (hF : GoodF (GG cs (m * χ.order + 2)) (m * χ.order + 2) fun z => MvPolynomial.eval z P) (H : Subgroup (GG cs (m * χ.order + 2))) :
    SameW (Fx H (KK hM χ hm2 hst hH)) (Fx H hF.M) := by
  obtain ⟨u⟩ := KK_wedge hM χ hm2 hst hH H
  obtain ⟨a, b⟩ := lvl_wedge_free (by omega) h1 hF H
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

theorem red_ang_free (hn : 2 ≤ Fintype.card B) {P : MvPolynomial B ℂ} (h1 : P.IsHomogeneous (m * χ.order + 2))
    (hF : GoodF (GG cs (m * χ.order + 2)) (m * χ.order + 2) fun z => MvPolynomial.eval z P)
    (th : C(KK hM χ hm2 hst hH, ℝ)) (h0 : ∀ x : KK hM χ hm2 hst hH, MvPolynomial.eval x.1 P ≠ 0)
    (hth : ∀ x : KK hM χ hm2 hst hH, MvPolynomial.eval x.1 P = (‖MvPolynomial.eval x.1 P‖ : ℂ) * Complex.exp ((th x : ℂ) * Complex.I)) :
    ∃ Ph : C(KK hM χ hm2 hst hH, hF.M),
      (∀ x : KK hM χ hm2 hst hH, (Ph x).1 = (((‖MvPolynomial.eval x.1 P‖ ^ (-1 / ((m * χ.order + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.exp (((-(th x) / ((m * χ.order + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) • x.1) ∧
      Eqv (GG cs (m * χ.order + 2)) Ph ∧ ∃ f' : C(hF.M, KK hM χ hm2 hst hH), Eqv (GG cs (m * χ.order + 2)) f' ∧
        GHo (GG cs (m * χ.order + 2)) (f'.comp Ph) (ContinuousMap.id _) ∧ GHo (GG cs (m * χ.order + 2)) (Ph.comp f') (ContinuousMap.id _) := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  haveI hpc : PathConnectedSpace (KK hM χ hm2 hst hH) := preconn_of_wedge (by omega) (KK_whole hM χ hm2 hst hH)
  have hDz : m * χ.order + 2 ≠ 0 := by omega
  let K := KK hM χ hm2 hst hH
  have K0 : ∀ z ∈ K, z ≠ 0 := fun z hz => ((mem_KC χ hH z).1 hz).1
  have Pg : ∀ (g : GG cs (m * χ.order + 2)) z, MvPolynomial.eval (g • z) P = MvPolynomial.eval z P := hF.inv
  have hinv : ∀ (g : GG cs (m * χ.order + 2)) (x : K), th (g • x) = th x := ang_inv (X := K) th fun g x => by
    have e1 : MvPolynomial.eval (g • x).1 P = MvPolynomial.eval x.1 P := Pg g x.1
    have e2 := hth (g • x)
    rw [e1] at e2
    have e3 := (hth x).symm.trans e2
    have e4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 x))) e3
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e4.symm
    refine ⟨k, ?_⟩
    have e5 : ((th (g • x) : ℝ) : ℂ) = ((th x + k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]; push_cast; ring
    exact_mod_cast e5
  obtain ⟨θ, t1, t2, t3⟩ := ang_ext K K0 (KC_closed hM χ hm2 hst hH) th hinv fun x u hu h => by
    have hr := circ hM χ hm2 hst hH x.2 hu h
    have h2 : (⟨u • x.1, h⟩ : K) = rg cs u hr • x := Subtype.ext (rg_smul u hr x.1).symm
    rw [h2, hinv]
  have t2' : ∀ (u : ℂ) (hu : ‖u‖ = 1) (z : B → ℂ) (hz : z ≠ 0) (h' : u • z ≠ 0), θ ⟨u • z, h'⟩ = θ ⟨z, hz⟩ := fun u hu z hz h' => t2 ⟨u, mem_sphere_zero_iff_norm.2 hu⟩ ⟨z, hz⟩
  have fv : ∀ x : K, MvPolynomial.eval (tw (m * χ.order + 2) (-(th x)) • x.1) P = (‖MvPolynomial.eval x.1 P‖ : ℂ) := fun x => by
    rw [ev_smul h1, tw_pow hDz]
    conv_lhs => rw [hth x]
    rw [mul_left_comm, ← Complex.exp_add]
    have : ((-(th x) : ℝ) : ℂ) * Complex.I + (th x : ℂ) * Complex.I = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  have fU : ∀ x : K, tw (m * χ.order + 2) (-(th x)) • x.1 ∈ hF.U := fun x => by
    change 0 < (MvPolynomial.eval (tw (m * χ.order + 2) (-(th x)) • x.1) P).re
    rw [fv, Complex.ofReal_re]; exact norm_pos_iff.2 (h0 x)
  let f : C(K, hF.U) := ⟨fun x => ⟨tw (m * χ.order + 2) (-(th x)) • x.1, fU x⟩, (((tw_cont _).comp th.continuous.neg).smul continuous_subtype_val).subtype_mk fU⟩
  have hf : Eqv (GG cs (m * χ.order + 2)) f := fun g x => Subtype.ext (by
    change tw (m * χ.order + 2) (-(th (g • x))) • g • x.1 = g • tw (m * χ.order + 2) (-(th x)) • x.1
    rw [hinv, smul_comm g])
  let q : hF.U → B → ℂ := fun y => tw (m * χ.order + 2) (θ ⟨y.1, hF.U_ne y.2⟩) • y.1
  have qc : Continuous q := ((tw_cont _).comp (θ.continuous.comp (continuous_subtype_val.subtype_mk _))).smul continuous_subtype_val
  have q0 : ∀ y, q y ≠ 0 := fun y => smul_ne_zero (tw_ne _ _) (hF.U_ne y.2)
  have qn : ∀ y, rr χ st m Φ' (q y) ≠ 0 := fun y h => by
    obtain ⟨k, hk, e⟩ := rr_zero hM χ hm2 hst hH (q0 y) h
    have hk0 := K0 k hk
    have e1 : θ ⟨y.1, hF.U_ne y.2⟩ = th ⟨k, hk⟩ := by
      have a1 := t2' _ (tw_norm (m * χ.order + 2) (θ ⟨y.1, hF.U_ne y.2⟩)) y.1 (hF.U_ne y.2) (q0 y)
      have a2 : (⟨q y, q0 y⟩ : {z : B → ℂ // z ≠ 0}) = ⟨Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • k, e ▸ q0 y⟩ := Subtype.ext e
      have a3 := t2' (Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I)) (Complex.norm_exp_ofReal_mul_I _) k hk0 (e ▸ q0 y)
      rw [← a1]
      change θ ⟨q y, q0 y⟩ = _
      rw [a2, a3]; exact t1 ⟨k, hk⟩
    have e2 : y.1 = Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) • tw (m * χ.order + 2) (-(th ⟨k, hk⟩)) • k := by
      have b1 : tw (m * χ.order + 2) (-(th ⟨k, hk⟩)) • q y = y.1 := by
        change tw (m * χ.order + 2) (-(th ⟨k, hk⟩)) • tw (m * χ.order + 2) (θ ⟨y.1, hF.U_ne y.2⟩) • y.1 = y.1
        rw [e1, smul_smul, mul_comm, tw_neg, one_smul]
      rw [← b1, e, smul_comm]
    have h3 : Complex.exp (((Real.pi / ((m : ℝ) * χ.order + 2) : ℝ) : ℂ) * Complex.I) ^ (m * χ.order + 2) = -1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]; congr 1
      have : ((m : ℂ) * (χ.order : ℕ) + 2) ≠ 0 := by exact_mod_cast (by omega : m * χ.order + 2 ≠ 0)
      push_cast; field_simp
    have hy : 0 < (MvPolynomial.eval y.1 P).re := y.2
    rw [e2, ev_smul h1, h3, fv ⟨k, hk⟩] at hy
    have : 0 < ‖MvPolynomial.eval k P‖ := norm_pos_iff.2 (h0 ⟨k, hk⟩)
    simp at hy; linarith
  have qm : ∀ y, rr χ st m Φ' (q y) ∈ K := fun y => rr_mem hM χ hm2 hst hH (qn y)
  let r : C(hF.U, K) := ⟨fun y => ⟨rr χ st m Φ' (q y), qm y⟩, ((rr_cont hM χ hm2 hst).comp qc).subtype_mk qm⟩
  have hr : Eqv (GG cs (m * χ.order + 2)) r := fun g y => Subtype.ext (by
    change rr χ st m Φ' (tw (m * χ.order + 2) (θ ⟨g • y.1, _⟩) • g • y.1) = g • rr χ st m Φ' (tw (m * χ.order + 2) (θ ⟨y.1, _⟩) • y.1)
    rw [← rr_G hM χ hm2 hst hH, smul_comm g]
    have : θ ⟨g • y.1, hF.U_ne (g • y).2⟩ = θ ⟨y.1, hF.U_ne y.2⟩ := t3 g ⟨y.1, hF.U_ne y.2⟩
    rw [this])
  have hrK : ∀ x : K, r (f x) = x := fun x => Subtype.ext (by
    change rr χ st m Φ' (tw (m * χ.order + 2) (θ ⟨tw (m * χ.order + 2) (-(th x)) • x.1, _⟩) • tw (m * χ.order + 2) (-(th x)) • x.1) = x.1
    rw [t2' _ (tw_norm _ _) x.1 (K0 _ x.2), t1, smul_smul, tw_neg, one_smul]
    exact rr_id hM χ hm2 hst hH x.2)
  obtain ⟨f', a1, a2, a3⟩ := hF.core3 K f hf r hr hrK (same_w_free hM χ hm2 hst hH h1 hF)
  refine ⟨hF.lam.comp f, fun x => ?_, fun g x => (congrArg hF.lam (hf g x)).trans (hF.lam_eqv g (f x)), f', a1, a2, a3⟩
  change ex (m * χ.order + 2) 0 (MvPolynomial.eval (tw (m * χ.order + 2) (-(th x)) • x.1) P) • tw (m * χ.order + 2) (-(th x)) • x.1 = _
  rw [fv, smul_smul]
  congr 2
  unfold ex
  rw [← Complex.ofReal_cpow (norm_nonneg _), sub_zero]

end Per

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open MvPolynomial (eval pderiv)

open N3REC (Eqv GHo GEquiv)

section St

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]

variable {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

variable {P : MvPolynomial B ℂ} (hP : IsGood cs (m * χ.order + 2) P)

theorem red_th_free (hn : 2 ≤ Fintype.card B) (h0 : ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P ≠ 0) (th : C(KK hM χ hm2 hst hH, ℝ)) (hth : IsAng (fun x : KK hM χ hm2 hst hH => eval x.1 P) th) :
    ∃ Ph : C(KK hM χ hm2 hst hH, hP.Lev),
      (∀ x : KK hM χ hm2 hst hH, (Ph x).1 = (((‖eval x.1 P‖ ^ (-1 / ((m * χ.order + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.exp (((-(th x) / ((m * χ.order + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) • x.1) ∧
      IsGHE (GG cs (m * χ.order + 2)) Ph :=
  red_ang_free hM χ hm2 hst hH hn hP.hom (hP.goodF (by omega)) th (fun x => h0 x.1 x.2) hth

theorem red_re_free (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    ∃ Ph : C(KK hM χ hm2 hst hH, hP.Lev), (∀ x : KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ IsGHE (GG cs (m * χ.order + 2)) Ph := by
  haveI : NeZero (m * χ.order + 2) := ⟨by omega⟩
  let hF := hP.goodF (by omega : m * χ.order + 2 ≠ 0)
  refine ⟨hF.lam.comp (inc (Q := KK hM χ hm2 hst hH) (U := hF.U) hpos), fun x => ?_, fun g x => (hF.lam_eqv g (inc (Q := KK hM χ hm2 hst hH) (U := hF.U) hpos x)),
    red_pos_free hM χ hm2 hst hH hopf_all hP.hom hP.inv hF hpos⟩
  change ex (m * χ.order + 2) 0 (eval x.1 P) • x.1 = SETCMP.rho P (m * χ.order + 2) x.1
  unfold ex SETCMP.rho
  congr 2
  push_cast; ring

end St

end MILROT

end

noncomputable section

namespace MILROT

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP

open FUSSPL VIII11M FLATCHARTS HOMEON CONFN ENDN

open MvPolynomial (eval pderiv)

section Per

variable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}

variable (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

variable (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {Φ' : VC cs ≃ₜ VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')

theorem red_near_free {P Q : MvPolynomial B ℂ} (h1 : P.IsHomogeneous (m * χ.order + 2)) (h2 : ∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P)
    (h0 : ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P ≠ 0) (hQ : IsGood cs (m * χ.order + 2) Q)
    (h : 3 ≤ Fintype.card B ∨ (2 ≤ Fintype.card B ∧ ∃ th : C(KK hM χ hm2 hst hH, ℝ), IsAng (fun x : KK hM χ hm2 hst hH => eval x.1 P) th) ∨ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) :
    N3REC.GEquiv (GG cs (m * χ.order + 2)) (KK hM χ hm2 hst hH) hQ.Lev := by
  have hD : m * χ.order + 2 ≠ 0 := by omega
  have hcl := KC_closed hM χ hm2 hst hH
  have hsc : ∀ r : ℝ, 0 < r → ∀ z ∈ SETCMP.KC cs χ st m Φ', (r : ℂ) • z ∈ SETCMP.KC cs χ st m Φ' := fun r hr z hz => KC_real hM χ hm2 hst hH hr hz
  have hne : ∀ z ∈ SETCMP.KC cs χ st m Φ', z ≠ 0 := fun z hz => hz.1
  obtain ⟨ε, hε, hs⟩ := near_small h1 hcl hsc hne h0 Q hQ.hom
  have ev' : ∀ t z, eval z (P + MvPolynomial.C t * Q) = eval z P + t * eval z Q := fun t z => by rw [map_add, map_mul, MvPolynomial.eval_C]
  have hn0 : ∀ t : ℂ, ‖t‖ < ε → ∀ z ∈ SETCMP.KC cs χ st m Φ', eval z (P + MvPolynomial.C t * Q) ≠ 0 := fun t ht z hz h3 => by
    rw [ev'] at h3
    have h4 := hs t ht z hz
    rw [eq_neg_of_add_eq_zero_left h3, norm_neg] at h4
    exact lt_irrefl _ h4
  rcases h with h3 | ⟨hn, th, hth⟩ | hpos
  · obtain ⟨t, ht, hg⟩ := near_good (cs := cs) hD h1 h2 hQ hε
    obtain ⟨th, hth⟩ := red_i hM χ hm2 hst hH h3 _ (hn0 t ht)
    obtain ⟨Ph, -, h⟩ := red_th_free hM χ hm2 hst hH hg (by omega) (hn0 t ht) th hth
    exact h.gequiv.trans (lev_same hD hg hQ)
  · obtain ⟨t, ht, hg⟩ := near_good (cs := cs) hD h1 h2 hQ hε
    let K := KK hM χ hm2 hst hH
    have hr : ∀ x : K, 0 < (1 + t * eval x.1 Q / eval x.1 P).re := fun x => by
      have h5 := hs t ht x.1 x.2
      have h6 : ‖t * eval x.1 Q / eval x.1 P‖ < 1 := by rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 (h0 x.1 x.2))).2 h5
      have h7 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h6)).1
      rw [Complex.add_re, Complex.one_re]; linarith
    have hc : Continuous fun x : K => 1 + t * eval x.1 Q / eval x.1 P :=
      continuous_const.add ((continuous_const.mul ((ev_smooth Q).continuous.comp continuous_subtype_val)).div ((ev_smooth P).continuous.comp continuous_subtype_val) fun x => h0 x.1 x.2)
    let th' : C(K, ℝ) := ⟨fun x => th x + Complex.arg (1 + t * eval x.1 Q / eval x.1 P), th.continuous.add (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun x : K => 1 + t * eval x.1 Q / eval x.1 P) (g := Complex.arg) (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hr x)))) hc.continuousAt)⟩
    have hth' : IsAng (fun x : K => eval x.1 (P + MvPolynomial.C t * Q)) th' := fun x => by
      have h5 : eval x.1 (P + MvPolynomial.C t * Q) = eval x.1 P * (1 + t * eval x.1 Q / eval x.1 P) := by
        rw [ev']; have := h0 x.1 x.2; field_simp
      change eval x.1 (P + MvPolynomial.C t * Q) = (‖eval x.1 (P + MvPolynomial.C t * Q)‖ : ℂ) * Complex.exp (((th x + Complex.arg (1 + t * eval x.1 Q / eval x.1 P) : ℝ) : ℂ) * Complex.I)
      rw [h5, norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add, mul_mul_mul_comm]
      rw [show (‖1 + t * eval x.1 Q / eval x.1 P‖ : ℂ) * Complex.exp ((Complex.arg (1 + t * eval x.1 Q / eval x.1 P) : ℂ) * Complex.I) = 1 + t * eval x.1 Q / eval x.1 P from Complex.norm_mul_exp_arg_mul_I _]
      exact congrArg (· * _) (hth x)
    obtain ⟨Ph, -, h⟩ := red_th_free hM χ hm2 hst hH hg hn (hn0 t ht) th' hth'
    exact h.gequiv.trans (lev_same hD hg hQ)
  · obtain ⟨ε', hε', hs'⟩ := SETCMP.pos_open h1 hcl hsc hne hpos Q hQ.hom
    obtain ⟨t, ht, hg⟩ := near_good (cs := cs) hD h1 h2 hQ hε'
    obtain ⟨Ph, -, h⟩ := red_re_free hM χ hm2 hst hH hg (hs' t ht)
    exact h.gequiv.trans (lev_same hD hg hQ)

end Per

end MILROT

end

noncomputable section

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MvPolynomial (eval pderiv)

def UNIT_MILROTRED_free : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m)
    (st : B → B) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ'),
    ∀ P : MvPolynomial B ℂ, P.IsHomogeneous (m * χ.order + 2) → (∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) → (∀ z ∈ SETCMP.KC cs χ st m Φ', eval z P ≠ 0) →
    (3 ≤ Fintype.card B → ∃ th : C(MILROT.KK hM χ hm2 hst hH, ℝ), MILROT.IsAng (fun x : MILROT.KK hM χ hm2 hst hH => eval x.1 P) th) ∧
    (∀ hP : MILROT.IsGood cs (m * χ.order + 2) P, 2 ≤ Fintype.card B → ∀ th : C(MILROT.KK hM χ hm2 hst hH, ℝ), MILROT.IsAng (fun x : MILROT.KK hM χ hm2 hst hH => eval x.1 P) th →
      ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev),
        (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = (((‖eval x.1 P‖ ^ (-1 / ((m * χ.order + 2 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.exp (((-(th x) / ((m * χ.order + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) • x.1) ∧
        MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph) ∧
    (∀ hP : MILROT.IsGood cs (m * χ.order + 2) P, (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph) ∧
    ((3 ≤ Fintype.card B ∨ (2 ≤ Fintype.card B ∧ ∃ th : C(MILROT.KK hM χ hm2 hst hH, ℝ), MILROT.IsAng (fun x : MILROT.KK hM χ hm2 hst hH => eval x.1 P) th) ∨ ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) →
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (MILROT.KK hM χ hm2 hst hH) hQ.Lev ∧
        ∀ s : Bool, ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev)

theorem unitProof_MILROTRED_free : UNIT_MILROTRED_free := by
  intro B W _ _ M _ _ cs hM χ m hm2 st hst Φ' hH P h1 h2 h0
  refine ⟨fun h3 => MILROT.red_i hM χ hm2 hst hH h3 P h0, fun hP hn th hth => MILROT.red_th_free hM χ hm2 hst hH hP hn h0 th hth, fun hP hpos => MILROT.red_re_free hM χ hm2 hst hH hP hpos, fun h Q hQ => ?_⟩
  have hD : ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (MILROT.KK hM χ hm2 hst hH) hQ.Lev := fun Q hQ =>
    MILROT.red_near_free hM χ hm2 hst hH h1 h2 h0 hQ h
  refine ⟨hD Q hQ, fun s => ?_⟩
  have hE : ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q), MILROT.CpfEquiv χ m (MILROT.vtA hM χ hm2) (MILROT.vtA_rot hM χ hm2).inv hQ.Lev := fun Q hQ =>
    letI := MILROT.vtA hM χ hm2
    haveI : N3REC.GInv (MILROT.GG cs (m * χ.order + 2)) (MILROT.Kx χ m) := ⟨(MILROT.vtA_rot hM χ hm2).inv⟩
    (MILROT.cpf_cone hM χ hm2 hst hH).trans (hD Q hQ)
  cases s with
  | false => exact ⟨_, MILROT.vtA_rot hM χ hm2, hE Q hQ⟩
  | true => exact ⟨_, MILROT.vtB_rot hM χ hm2, MILROT.sign_two hM χ hm2 hQ (hE _ hQ.cj)⟩

end

end

section

set_option linter.all false

set_option autoImplicit false

noncomputable section

open Topology Filter Set

open F1 F16 F18 F74 CLJUMP CLSTAB CLCHART VIII10A CLHALF CLFOLDOPP MvPolynomial

def UNIT_MILPOS_free : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), F16.IsIrreducible M → ∀ (χ : Bicolouring cs) (m : ℕ), Odd m → 2 ≤ m → REDS.POSODDS.{0} (THMRED.gramOf M) m →
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q),
      (∀ s : Bool, ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev) ∧
      ∀ (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) (st : B → B) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)),
        ∃ (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ'), (SETCMP.KC cs χ st m Φ').Nonempty ∧
          ∃ (P : MvPolynomial (B) ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
            ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph

theorem unitProof_MILPOS_free : UNIT_MILPOS_free := by
  intro B W _ _ M _ _ cs hM χ m hm hm2 hPO Q hQ
  have hz : ∀ {K : Set (B → ℂ)} {P : MvPolynomial B ℂ}, (∀ z ∈ K, 0 < (eval z P).re) → ∀ z ∈ K, eval z P ≠ 0 := fun h z hz h0 => by
    have := h z hz; rw [h0] at this; exact lt_irrefl _ this
  refine ⟨?_, fun hM hm2 st hst => ?_⟩
  · letI : Quiver.{0} B := ⟨fun _ _ => Empty⟩
    haveI : (i j : B) → Fintype (i ⟶ j) := fun _ _ => (inferInstance : Fintype Empty)
    obtain ⟨st, hst⟩ := ENDN.st_ex hM χ
    obtain ⟨Φ', hH, -, -, -, -, -, P, h1, h2, hpos⟩ := SETCMP.pos_base cs hM χ m hm hm2 hPO st hst
    exact ((unitProof_MILROTRED_free B W M cs hM χ m hm2 st hst Φ' hH P h1 h2 (hz hpos)).2.2.2 (Or.inr (Or.inr hpos)) Q hQ).2
  · obtain ⟨Φ', hH, -, -, hsc, hcl, hne, P, h1, h2, hpos⟩ := SETCMP.pos_base cs hM χ m hm hm2 hPO st hst
    obtain ⟨ε, hε, hs⟩ := SETCMP.pos_open h1 hcl hsc (fun z hz => hz.1) hpos Q hQ.hom
    obtain ⟨t, ht, hg⟩ := MILROT.near_good (by omega : m * χ.order + 2 ≠ 0) h1 h2 hQ hε
    exact ⟨Φ', hH, hne, _, hg, hs t ht, (unitProof_MILROTRED_free B W M cs hM χ m hm2 st hst Φ' hH _ hg.hom hg.inv (hz (hs t ht))).2.2.1 hg (hs t ht)⟩

end

end

section

set_option linter.all false

set_option autoImplicit false

noncomputable section

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MvPolynomial (eval pderiv)

def UNIT_MILODDD_free : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : Bicolouring cs) (m : ℕ), Odd m → 2 ≤ m →
    (∀ (Q : MvPolynomial (Fin n) ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a), MILROT.CpfEquiv χ m a h.inv hQ.Lev) ∧
    ∀ (hM : F16.IsIrreducible (TYPED.coxD n)) (hm2 : 2 ≤ m) (st : Fin n → Fin n) (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (FUSSPL.Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)),
      ∃ (Φ' : VC cs ≃ₜ VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ'), (SETCMP.KC cs χ st m Φ').Nonempty ∧
        ∃ (P : MvPolynomial (Fin n) ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P), (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < (eval z P).re) ∧
          ∃ Ph : C(MILROT.KK hM χ hm2 hst hH, hP.Lev), (∀ x : MILROT.KK hM χ hm2 hst hH, (Ph x).1 = SETCMP.rho P (m * χ.order + 2) x.1) ∧ MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) Ph

theorem unitProof_MILODDD_free : UNIT_MILODDD_free := by
  intro n hn W _ _ cs χ m hm hm2'
  refine ⟨fun Q hQ => ?_, fun hM hm2 st hst => ?_⟩
  · have hM : F16.IsIrreducible (TYPED.coxD n) := TYPED.irrD (by omega)
    obtain ⟨st, hst⟩ := ENDN.st_ex hM χ
    obtain ⟨Φ', hH, hne, -, P, h1, h2, h3, hpos, -⟩ := unitProof_ODDDN n hn W cs χ m hm hm2' st hst
    exact ((unitProof_MILROTRED_free (Fin n) W _ cs hM χ m hm2' st hst Φ' hH P h1 h2 fun z hz h0 => by
      have := hpos z hz; rw [h0] at this; exact lt_irrefl _ this).2.2.2 (Or.inr (Or.inr hpos)) Q hQ).2
  · obtain ⟨Φ', hH, hne, -, P, h1, h2, h3, hpos, -⟩ := unitProof_ODDDN n hn W cs χ m hm hm2 st hst
    exact ⟨Φ', hH, hne, P, ⟨h1, h2, h3⟩, hpos, (unitProof_MILROTRED_free (Fin n) W _ cs hM χ m hm2 st hst Φ' hH P h1 h2 fun z hz h0 => by
      have := hpos z hz; rw [h0] at this; exact lt_irrefl _ this).2.2.1 ⟨h1, h2, h3⟩ hpos⟩

end

end

section

set_option linter.all false

set_option autoImplicit false

noncomputable section

open F1 F16 F18 F74 CLCHART VIII10A CLHALF CLFOLDOPP FUSSPL

open MvPolynomial (eval pderiv)

def UNIT_MILJOIN_free : Prop :=
  ∀ m : ℕ, Odd m → 2 ≤ m →
    (∀ r : ℕ, 1 ≤ r → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.A r) W) (χ : Bicolouring cs), MILJOIN.JoinAt cs χ m) ∧
    (∀ n : ℕ, 3 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : Bicolouring cs), MILJOIN.JoinAt cs χ m) ∧
    (∀ s : ℕ, 1 ≤ s → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W) (χ : Bicolouring cs), MILJOIN.JoinAt cs χ m) ∧
    ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W) (χ : Bicolouring cs), MILJOIN.JoinAt cs χ m

theorem MILJOIN.join_free {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : Odd m) (hm2 : 2 ≤ m) (hPO : REDS.POSODDS.{0} (THMRED.gramOf M) m) (hQ : ∃ Q, MILROT.IsGood cs (m * χ.order + 2) Q) : MILJOIN.JoinAt cs χ m := by
  have h := unitProof_MILPOS_free B W M cs hM χ m hm hm2 hPO
  refine ⟨hQ, fun Q hQ => (h Q hQ).1, ?_⟩
  obtain ⟨Q, hQ⟩ := hQ
  exact (h Q hQ).2

theorem unitProof_MILJOIN_free : UNIT_MILJOIN_free := by
  intro m hm hm2
  obtain ⟨gA, gB, gI, gH⟩ := unitProof_GOODFORM m (by omega)
  refine ⟨fun r hr W _ _ cs χ => ?_, fun n hn W _ _ cs χ => ?_, fun s hs W _ _ cs χ => ?_, fun W _ _ cs χ => ?_⟩
  · exact MILJOIN.join_free cs (DICTA.path_irreducible (by omega)) χ hm hm2 (ANPOS.levelone_A.{0} r hr m hm) (gA r hr W cs χ)
  · exact MILJOIN.join_free cs (MILJOIN.irr_B (by omega)) χ hm hm2 (L101LB.levelone_B.{0} n hn m hm) (gB n (by omega) W cs χ)
  · exact MILJOIN.join_free cs (MILJOIN.ord_I hs cs χ).1 χ hm hm2 (ANPOS.levelone_I.{0} s hs m hm) (gI s hs W cs χ)
  · exact MILJOIN.join_free cs irrH3x χ hm hm2 (DNPOS.posoddS_H3.{0} m hm) (gH W cs χ)

end

end

section

set_option linter.all false

set_option autoImplicit false

noncomputable section

namespace OddJoin

open F1 F16 N3REC HXP3T95HT

open MvPolynomial (eval pderiv rename)

open scoped TensorProduct

open RELABELAux (tE tE_apply tE_simpleRoot tE_eq_simpleRoot tE_eq_neg_simpleRoot ex_tE rep_tE form_tE col_tE prod_reindexCol mem_positiveRoots_tE mem_aPos_tE)

section Join

open UCore

def Cited_free : TypeName → Prop
  | .A _ | .B _ | .D _ | .I2 _ | .H3 => True
  | .E6 | .E7 | .E8 | .F4 | .H4 => N3CANC.JacobinskiSFC.{0}

theorem rows_free (T : TypeName) (hT : T.Valid) (hC : Cited_free T) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) : TypeOdd T m := by
  have hm2 : 2 ≤ m := by omega
  cases T with
  | A n => exact to_mat (T := .A n) (CoxeterMatrix.A n) (fun i j => rfl) fun W _ _ cs χ => of_join ((unitProof_MILJOIN_free m ho hm2).1 n hT W cs χ)
  | B n =>
    have hT' : 2 ≤ n := hT
    by_cases h : 3 ≤ n
    · exact to_mat (T := .B n) (CoxeterMatrix.B n) (fun i j => rfl) fun W _ _ cs χ => of_join ((unitProof_MILJOIN_free m ho hm2).2.1 n h W cs χ)
    · obtain rfl : n = 2 := by omega
      refine to_mat (T := .B 2) (CoxeterMatrix.I 2) (fun i j => ?_) fun W _ _ cs χ => of_join ((unitProof_MILJOIN_free m ho hm2).2.2.1 2 (by omega) W cs χ)
      revert i j
      change ∀ i j : Fin 2, (CoxeterMatrix.I 2).M i j = (CoxeterMatrix.B 2).M i j
      intro i j
      fin_cases i <;> fin_cases j <;> first | rfl | simp [CoxeterMatrix.I, CoxeterMatrix.B]
  | D n =>
    refine to_mat (T := .D n) (TYPED.coxD n) (SIGN1JOIN.hasEntries_D _ (fun i j h => ?_) fun i j hij h => ?_) fun W _ _ cs χ =>
      ⟨good_ex χ m (TYPED.irrD (by have : 4 ≤ n := hT; omega)) (by omega), (unitProof_MILODDD_free n hT W cs χ m ho hm2).1⟩
    · have hne : i ≠ j := fun h' => by subst h'; omega
      change (if i = j then 1 else if TYPED.adj n i j then 3 else 2) = 3
      exact (if_neg hne).trans (if_pos h)
    · change (if i = j then 1 else if TYPED.adj n i j then 3 else 2) = 2
      exact (if_neg hij).trans (if_neg h)
  | I2 k =>
    have hT' : 3 ≤ k := hT
    obtain ⟨s, rfl⟩ : ∃ s, k = s + 2 := ⟨k - 2, by omega⟩
    exact to_mat (T := .I2 (s + 2)) (CoxeterMatrix.I s) (fun i j => rfl) fun W _ _ cs χ => of_join ((unitProof_MILJOIN_free m ho hm2).2.2.1 s (by omega) W cs χ)
  | H3 => exact to_mat (T := .H3) CoxeterMatrix.H₃ (fun i j => rfl) fun W _ _ cs χ => of_join ((unitProof_MILJOIN_free m ho hm2).2.2.2 W cs χ)
  | E6 => exact to_mat (T := .E6) CoxeterMatrix.E₆ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TE6.irr (Fr1Oj.full_e6 hC) hm ho
  | E7 => exact to_mat (T := .E7) CoxeterMatrix.E₇ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TE7.irr (Fr1Oj.full_e7 hC) hm ho
  | E8 => exact to_mat (T := .E8) CoxeterMatrix.E₈ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TE8.irr (Fr1Oj.full_e8 hC) hm ho
  | F4 => exact to_mat (T := .F4) CoxeterMatrix.F₄ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TF4.irr (OddLow.full_f4 hC) hm ho
  | H4 => exact to_mat (T := .H4) CoxeterMatrix.H₄ (fun i j => rfl) fun W _ _ cs χ => bridge χ m L85Row.TH4.irr (OddLow.full_h4 hC) hm ho

/-- No cited theorem: the types `A_n, B_n, D_n, I_2(k), H_3`, every odd `m >= 3`. -/
theorem nocited_rows (T : TypeName) (hT : T.Valid) (h6 : T ≠ .E6) (h7 : T ≠ .E7) (h8 : T ≠ .E8) (h4 : T ≠ .F4) (h5 : T ≠ .H4)
    (m : ℕ) (hm : 3 ≤ m) (ho : Odd m) : TypeOdd T m :=
  rows_free T hT (by cases T <;> first | trivial | contradiction) m hm ho

end Join

end OddJoin

end

end
