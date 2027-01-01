/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step18.Basic
public import Library.ParkingComplex.Step44.MainOpt
public import Library.ParkingComplex.Step48.MainOpt
public import Library.ParkingComplex.Step49.MainOpt

@[expose] public section

/-!
# The product of the reflections of a facet is the Coxeter element

HAND PROOF. Let `f` be a face of the cluster complex of an irreducible factor. In the order of falling levels its roots are pairwise edges, because
compatible roots are edges (`lemma_edge`), so `B(x_a, b) = 0` for `a` before `b` (`facet_list`). By `Bw39.bw39` the product `u` of the reflections in
this order has `u ≤_T c` and `ℓ_T(u) = |f|`. If `|f| = n = ℓ_T(c)`, then `ℓ_T(u⁻¹ c) = 0`, so `u = c` (`prod_eq_cox`, `prod_facet`, `jvProd_facet`).
One more statement says that a reflection is not the identity, because its reflection length is `1`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F60

namespace StabFacAux

open F1 F16 F18

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- A reflection is not `1` (`l(t) = 1`). -/
theorem isReflection_ne_one (cs : CoxeterSystem M W) {t : W} (ht : cs.IsReflection t) : t ≠ 1 := by
  intro h
  have h1 := F48.RlApi.reflLength_of_isReflection cs ht
  rw [h, F48.RlApi.reflLength_one] at h1
  exact absurd h1 (by norm_num)

theorem prod_eq_cox [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs)
    (L : List (B →₀ ℝ)) (hroot : ∀ a ∈ L, a ∈ roots cs)
    (hpair : L.Pairwise (fun a b => F16.CoxeterMatrix.geometricForm M (xv χ a) b = 0))
    (hlen : L.length = Fintype.card B) :
    (L.map (rootRefl cs)).prod = χ.prod true * χ.prod false := by
  obtain ⟨habs, hred⟩ := F48.Bw39.bw39 cs χ L hroot hpair
  have hc := F48.Ncc.reflLength_cox cs χ
  rw [F48.RlApi.absLe_iff] at habs
  have h0 : F48.reflLength cs ((L.map (rootRefl cs)).prod⁻¹ * (χ.prod true * χ.prod false)) = 0 := by
    omega
  rwa [F48.RlApi.reflLength_eq_zero_iff, inv_mul_eq_one] at h0

section Factor

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup
  F18.CoxFactor.instFinite

theorem facet_list (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi) :
    (∀ a ∈ F48.JvList.jvList Q.chi f, a ∈ roots Q.cs) ∧
      (F48.JvList.jvList Q.chi f).Pairwise
        (fun a b => F16.CoxeterMatrix.geometricForm Q.M (xv Q.chi a) b = 0) ∧
      (F48.JvList.jvList Q.chi f).Nodup ∧
      (∀ a, a ∈ F48.JvList.jvList Q.chi f ↔ a ∈ f) ∧
      (F48.JvList.jvList Q.chi f).length = f.card := by
  have hL : F48.LevelsL1 Q.chi := F44.OptApi.levelsL1_at Q.cs Q.irr Q.chi
  have hC1 : F48.CompatC1 Q.chi := F49.compat_c1 Q.cs Q.chi
  obtain ⟨hsub, hcomp⟩ := (F16.CpfApi.mem_gammaC_iff Q.chi f).1 hf
  have hcl : ∀ a ∈ f, ∀ b ∈ f, a ≠ b → F48.exEdge Q.chi a b := fun a ha b hb hab =>
    (F48.lemma_edge Q.cs Q.irr Q.chi hL hC1 a b (hsub ha) (hsub hb) hab).1 (hcomp a ha b hb hab)
  exact ⟨fun a ha => F48.RootApi.mem_roots_of_mem_aPos Q.cs
      (hsub ((F48.JvList.mem_jvList Q.cs Q.chi hL hsub a).1 ha)),
    F48.Fc.pairwise_form_of_clique Q.cs Q.chi hL f hsub hcl,
    F48.JvList.jvList_nodup Q.cs Q.chi hL f,
    fun a => F48.JvList.mem_jvList Q.cs Q.chi hL hsub a,
    F48.JvList.length_jvList Q.cs Q.chi hL hsub⟩

/-- `prod_facet`: along the `x`-ordered enumeration of a facet `f` of `Γ` at an
irreducible factor, the ordered product of the root reflections is `c = c_b c_w` (`prod_eq_cox`). -/
theorem prod_facet (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) :
    ((F48.JvList.jvList Q.chi f).map (rootRefl Q.cs)).prod = Q.chi.prod true * Q.chi.prod false := by
  obtain ⟨hroot, hpair, -, -, hlen⟩ := facet_list Q f hf
  exact prod_eq_cox Q.cs Q.chi _ hroot hpair (hlen.trans hcard)

theorem jvProd_facet (Q : CoxFactor) (f : Finset (Q.B →₀ ℝ)) (hf : f ∈ gammaC Q.chi)
    (hcard : f.card = Fintype.card Q.B) :
    F48.jvProd Q.chi f = Q.chi.prod true * Q.chi.prod false := by
  rw [F48.JvList.jvProd_eq Q.cs Q.chi f]
  exact prod_facet Q f hf hcard

end Factor

end StabFacAux

end F60
