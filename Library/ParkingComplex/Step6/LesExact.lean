/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ParkingComplex.Step6.Defs

@[expose] public section

/-!
# Exactness of the long sequence of a pair

HAND PROOF. Let `A ⊆ B` be complexes. The file proves the exactness of the homology sequence of the pair at three places, from the rule `∂∂ = 0` and
the rules for extension by zero, restriction and lift, which it takes as hypotheses; a later file supplies them. Write a chain of `B` as its part on
`A` plus its part on `B \ A`. At `H_n(A)`: the boundary of the lift of a relative cycle bounds in `B`; and if a cycle `z` of `A` is `∂w` in `B`, then
the part of `w` on `B \ A` is a relative cycle, and its connecting class is `z` up to the boundary of the part of `w` on `A`. At `H_n(B)`: a cycle of
`A` has no part on `B \ A`; and if the part of a cycle `z` on `B \ A` is a relative boundary of `y`, then `z` minus the boundary of the lift of `y` is
a cycle of `A`. At `H_n(B, A)`: for a cycle `z` of `B` the boundary of its part on `B \ A` is minus the boundary of its part on `A`; and if the
connecting class of `x` is `∂y`, with `y` a chain of `A`, then the lift of `x` minus `y` is a cycle of `B` with the relative part `x`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

namespace F6.LesExact

open F1

attribute [local instance high] Finset.decidableDforallFinset

variable {V : Type} [LinearOrder V]

/-- Internal (suggested): a class of `homology K n` is zero iff its cycle is a boundary (`relHomology B A n` is
`homology (B \ A) n` by definition, so this covers it too, after `show`). -/
theorem mk_eq_zero_iff (K : Finset (Finset V)) (n : ℤ) (z : LinearMap.ker (bd K n (n - 1))) :
    (Submodule.Quotient.mk z : homology K n) = 0 ↔ (z : Chains K n) ∈ LinearMap.range (bd K (n + 1) n) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

/-- Internal (suggested): two classes of `homology K n` agree iff the cycles differ by a boundary. -/
theorem mk_eq_mk_iff (K : Finset (Finset V)) (n : ℤ) (z w : LinearMap.ker (bd K n (n - 1))) :
    (Submodule.Quotient.mk z : homology K n) = Submodule.Quotient.mk w ↔
      (z : Chains K n) - w ∈ LinearMap.range (bd K (n + 1) n) := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]

/-- Internal (suggested): index transport by `subst` on a variable (use with `n + 1 - 1` and `n`, `by ring`). -/
theorem relBd_zero_congr (A B : Finset (Finset V)) (m n k : ℤ) (h : n = k) (x : relChains B A m) :
    relBd B A m n x = 0 ↔ relBd B A m k x = 0 := by
  subst h
  rfl

/-- Internal: a relative class is zero iff its relative cycle is a relative boundary. -/
theorem rel_mk_eq_zero_iff (B A : Finset (Finset V)) (n : ℤ) (x : LinearMap.ker (relBd B A n (n - 1))) :
    (Submodule.Quotient.mk x : relHomology B A n) = 0 ↔
      (x : relChains B A n) ∈ LinearMap.range (relBd B A (n + 1) n) := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]

/-- Internal (transport T1): a boundary from degree `m` lies in the range of the boundary from any `m' = m`. -/
theorem bd_mem_range_congr (K : Finset (Finset V)) (m m' k : ℤ) (h : m = m') (c : Chains K m) :
    bd K m k c ∈ LinearMap.range (bd K m' k) := by
  subst h
  exact LinearMap.mem_range.2 ⟨c, rfl⟩

/-- Internal (transport T2): a boundary from degree `m'` is a boundary from any `m = m'`. -/
theorem exists_bd_congr (K : Finset (Finset V)) (m m' k : ℤ) (h : m = m') (c : Chains K m') :
    ∃ c' : Chains K m, bd K m k c' = bd K m' k c := by
  subst h
  exact ⟨c, rfl⟩

/-- Internal: extension by zero of a cycle of a complex `A ⊆ B` is a cycle of `B`. -/
theorem extZero_mem_ker {A B : Finset (Finset V)} (hA : IsComplex A) (hAB : A ⊆ B) (n : ℤ)
    (a : Chains A n) (ha : a ∈ LinearMap.ker (bd A n (n - 1))) :
    extZero A B n a ∈ LinearMap.ker (bd B n (n - 1)) := by
  rw [LinearMap.mem_ker, bd_extZero hA.2 hAB, LinearMap.mem_ker.1 ha, map_zero]

/-- Internal: the projection of a cycle of `B` is a relative cycle. -/
theorem relProj_mem_ker {A B : Finset (Finset V)} (hA : IsComplex A) (n : ℤ)
    (c : Chains B n) (hc : c ∈ LinearMap.ker (bd B n (n - 1))) :
    relProj B A n c ∈ LinearMap.ker (relBd B A n (n - 1)) := by
  rw [LinearMap.mem_ker, bd_relProj hA.2, LinearMap.mem_ker.1 hc, map_zero]

/-- Internal (BASE, first inclusion): `incl ∘ ∂ = 0`. -/
theorem base_le (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V))
    (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.range (connHom B A (n + 1) n) ≤ LinearMap.ker (inclHom A B n) := by
  intro h hh
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hh
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hc := hM.conn_spec A B hA hB hAB (n + 1) n rfl
  have hx1 := hc.1 x x.2
  have hlift := hS.bd_lift A B (n + 1) n (n + 1 - 1) (by ring) x (LinearMap.mem_ker.1 x.2)
  have hz : extZero A B n (connChain B A (n + 1) n x) ∈ LinearMap.ker (bd B n (n - 1)) := by
    rw [LinearMap.mem_ker, ← hlift]
    exact hBB B hB.2 (n + 1) n (n - 1) _
  rw [LinearMap.mem_ker, hc.2 x hx1, hM.incl_mk A B hA hAB n ⟨_, hx1⟩ hz, mk_eq_zero_iff]
  exact LinearMap.mem_range.2 ⟨_, hlift⟩

/-- Internal (BASE, second inclusion): a cycle of `A` that bounds in `B` is `∂` of a relative cycle. -/
theorem base_ge (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V)) (hA : IsComplex A)
    (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.ker (inclHom A B n) ≤ LinearMap.range (connHom B A (n + 1) n) := by
  intro h hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hz := extZero_mem_ker hA hAB n _ z.2
  rw [LinearMap.mem_ker, hM.incl_mk A B hA hAB n z hz, mk_eq_zero_iff] at hh
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hh
  have hw' : bd B (n + 1) n w = extZero A B n z := hw
  have hx0 : relBd B A (n + 1) n (relProj B A (n + 1) w) = 0 := by
    rw [bd_relProj hA.2, hw', hS.proj_ext]
  have hx : relProj B A (n + 1) w ∈ LinearMap.ker (relBd B A (n + 1) (n + 1 - 1)) :=
    LinearMap.mem_ker.2 ((relBd_zero_congr A B (n + 1) n (n + 1 - 1) (by ring) _).1 hx0)
  have hc := hM.conn_spec A B hA hB hAB (n + 1) n rfl
  have hx1 := hc.1 _ hx
  refine LinearMap.mem_range.2 ⟨Submodule.Quotient.mk ⟨_, hx⟩, ?_⟩
  rw [hc.2 ⟨_, hx⟩ hx1, mk_eq_mk_iff]
  have e1 : extZero (B \ A) B (n + 1) (relProj B A (n + 1) w) =
      w - extZero A B (n + 1) (extZero B A (n + 1) w) :=
    eq_sub_of_add_eq' (hS.decomp A B (n + 1) w).symm
  have key : connChain B A (n + 1) n (relProj B A (n + 1) w) =
      (z : Chains A n) - bd A (n + 1) n (extZero B A (n + 1) w) := by
    show extZero B A n (bd B (n + 1) n (extZero (B \ A) B (n + 1) (relProj B A (n + 1) w))) = _
    rw [e1, map_sub, map_sub, hw', bd_extZero hA.2 hAB, hS.res_ext A B hAB, hS.res_ext A B hAB]
  refine LinearMap.mem_range.2 ⟨-(extZero B A (n + 1) w), ?_⟩
  show bd A (n + 1) n (-(extZero B A (n + 1) w)) =
    connChain B A (n + 1) n (relProj B A (n + 1) w) - z
  rw [key, map_neg]
  abel

/-- Internal (TOTAL, first inclusion): `j ∘ incl = 0`. -/
theorem total_le (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V)) (hA : IsComplex A)
    (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.range (inclHom A B n) ≤ LinearMap.ker (relProjHom B A n) := by
  intro h hh
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz := extZero_mem_ker hA hAB n _ z.2
  have hz' : relProj B A n (extZero A B n z) ∈ LinearMap.ker (relBd B A n (n - 1)) := by
    rw [hS.proj_ext]
    exact Submodule.zero_mem _
  rw [LinearMap.mem_ker, hM.incl_mk A B hA hAB n z hz, hM.proj_mk A B hA hAB n ⟨_, hz⟩ hz',
    rel_mk_eq_zero_iff]
  refine LinearMap.mem_range.2 ⟨0, ?_⟩
  rw [map_zero]
  exact (hS.proj_ext A B n z).symm

/-- Internal (TOTAL, second inclusion): a cycle of `B` whose relative class vanishes comes from `A`. -/
theorem total_ge (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V))
    (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.ker (relProjHom B A n) ≤ LinearMap.range (inclHom A B n) := by
  intro h hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hz := relProj_mem_ker (A := A) hA n _ z.2
  rw [LinearMap.mem_ker, hM.proj_mk A B hA hAB n z hz, rel_mk_eq_zero_iff] at hh
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hh
  have hy' : relBd B A (n + 1) n y = relProj B A n z := hy
  obtain ⟨c, hc⟩ : ∃ c : Chains B n,
      c = (z : Chains B n) - bd B (n + 1) n (extZero (B \ A) B (n + 1) y) := ⟨_, rfl⟩
  have hρc : relProj B A n c = 0 := by
    rw [hc, map_sub, ← hS.relBd_eq A B (n + 1) n y, hy', sub_self]
  have hca := hS.ker_proj A B n c hρc
  have hcyc : bd B n (n - 1) c = 0 := by
    rw [hc, map_sub, LinearMap.mem_ker.1 z.2, hBB B hB.2, sub_zero]
  have ha : extZero B A n c ∈ LinearMap.ker (bd A n (n - 1)) := by
    rw [LinearMap.mem_ker]
    apply hS.ext_injective A B hAB (n - 1)
    rw [← bd_extZero hA.2 hAB, ← hca, hcyc, map_zero]
  have hεa : extZero A B n (extZero B A n c) ∈ LinearMap.ker (bd B n (n - 1)) := by
    rw [← hca]
    exact LinearMap.mem_ker.2 hcyc
  refine LinearMap.mem_range.2 ⟨Submodule.Quotient.mk ⟨_, ha⟩, ?_⟩
  rw [hM.incl_mk A B hA hAB n ⟨_, ha⟩ hεa, mk_eq_mk_iff]
  refine LinearMap.mem_range.2 ⟨-(extZero (B \ A) B (n + 1) y), ?_⟩
  show bd B (n + 1) n (-(extZero (B \ A) B (n + 1) y)) = extZero A B n (extZero B A n c) - z
  rw [← hca, hc, map_neg]
  abel

/-- Internal (REL, first inclusion): `∂ ∘ j = 0`. -/
theorem rel_le (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V))
    (hA : IsComplex A) (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.range (relProjHom B A n) ≤ LinearMap.ker (connHom B A n (n - 1)) := by
  intro h hh
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hh
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz := relProj_mem_ker (A := A) hA n _ z.2
  have e1 : extZero (B \ A) B n (relProj B A n z) =
      (z : Chains B n) - extZero A B n (extZero B A n z) :=
    eq_sub_of_add_eq' (hS.decomp A B n z).symm
  have key : connChain B A n (n - 1) (relProj B A n z) =
      bd A n (n - 1) (-(extZero B A n z)) := by
    show extZero B A (n - 1) (bd B n (n - 1) (extZero (B \ A) B n (relProj B A n z))) = _
    rw [e1, map_sub, LinearMap.mem_ker.1 z.2, bd_extZero hA.2 hAB, zero_sub, map_neg, map_neg,
      hS.res_ext A B hAB]
  have hx1 : connChain B A n (n - 1) (relProj B A n z) ∈ LinearMap.ker (bd A (n - 1) (n - 1 - 1)) := by
    rw [LinearMap.mem_ker, key]
    exact hBB A hA.2 n (n - 1) (n - 1 - 1) _
  have hc := hM.conn_spec A B hA hB hAB n (n - 1) (by ring)
  rw [LinearMap.mem_ker, hM.proj_mk A B hA hAB n z hz, hc.2 ⟨_, hz⟩ hx1, mk_eq_zero_iff]
  show connChain B A n (n - 1) (relProj B A n z) ∈ _
  rw [key]
  exact bd_mem_range_congr A n (n - 1 + 1) (n - 1) (by ring) _

/-- Internal (REL, second inclusion): a relative cycle with `∂ [x] = 0` is the projection of a cycle of `B`. -/
theorem rel_ge (hS : SesFacts V) (hM : LesMapFacts V) (A B : Finset (Finset V)) (hA : IsComplex A)
    (hB : IsComplex B) (hAB : A ⊆ B) (n : ℤ) :
    LinearMap.ker (connHom B A n (n - 1)) ≤ LinearMap.range (relProjHom B A n) := by
  intro h hh
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  have hc := hM.conn_spec A B hA hB hAB n (n - 1) (by ring)
  have hx1 := hc.1 x x.2
  rw [LinearMap.mem_ker, hc.2 x hx1, mk_eq_zero_iff] at hh
  obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hh
  obtain ⟨b, hb⟩ := exists_bd_congr A n (n - 1 + 1) (n - 1) (by ring) y
  have hb' : bd A n (n - 1) b = connChain B A n (n - 1) x := hb.trans hy
  have hlift := hS.bd_lift A B n (n - 1) (n - 1) rfl x (LinearMap.mem_ker.1 x.2)
  have hzc : extZero (B \ A) B n x - extZero A B n b ∈ LinearMap.ker (bd B n (n - 1)) := by
    rw [LinearMap.mem_ker, map_sub, hlift, bd_extZero hA.2 hAB, hb', sub_self]
  have hρ : relProj B A n (extZero (B \ A) B n x - extZero A B n b) = x := by
    rw [map_sub, hS.proj_lift, hS.proj_ext, sub_zero]
  have hz : relProj B A n (extZero (B \ A) B n x - extZero A B n b) ∈
      LinearMap.ker (relBd B A n (n - 1)) := by
    rw [hρ]
    exact x.2
  refine LinearMap.mem_range.2 ⟨Submodule.Quotient.mk ⟨_, hzc⟩, ?_⟩
  rw [hM.proj_mk A B hA hAB n ⟨_, hzc⟩ hz]
  exact congrArg Submodule.Quotient.mk (Subtype.ext hρ)

theorem exactBase_of (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) : ExactBaseProp V := by
  intro A B hA hB hAB n
  exact le_antisymm (base_le hBB hS hM A B hA hB hAB n) (base_ge hS hM A B hA hB hAB n)

theorem exactTotal_of (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) : ExactTotalProp V := by
  intro A B hA hB hAB n
  exact le_antisymm (total_le hS hM A B hA hAB n) (total_ge hBB hS hM A B hA hB hAB n)

theorem exactRel_of (hBB : BdBdProp V) (hS : SesFacts V) (hM : LesMapFacts V) : ExactRelProp V := by
  intro A B hA hB hAB n
  exact le_antisymm (rel_le hBB hS hM A B hA hB hAB n) (rel_ge hS hM A B hA hB hAB n)

end F6.LesExact
