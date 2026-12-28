/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ThirdParty.AlgebraicTopology.Homotopy.Hurewicz.Relative
public import Library.ThirdParty.Extra.AlgebraicTopology.Homotopy.RelativeHurewicz.FaceRelation

/-! Changed copy of a file of github.com/google-deepmind/formal-papers (PaperLib/AlgebraicTopology/Homotopy/RelativeHurewicz/Theorem.lean). -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicTopology Metric Set Topology TauCeti

namespace TauCeti.RelHomotopyGroup

/-- Universe-polymorphic integral relative Hurewicz homomorphism
`π_{n+2}(X, A, a₀) →+ H_{n+2}(X, A; ULift.{u} ℤ)`, sending `[p]` to `(hurewicz R (n + 1) [p]) 1`
for `R = ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)`. -/
def hurewiczULiftIntHom (X : BasedTopPair.{u}) (n : ℕ) :
    Additive (RelHomotopyGroup (Fin (n + 1)) X) →+
      ↑(X.pair.singularHomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2) :
        ModuleCat (ULift.{u} ℤ)) where
  toFun a := (hurewiczHom (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n a).hom 1
  map_zero' := by simp
  map_add' a b := by simp

/-- Explicit definitional unfolding of `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom`. -/
theorem hurewiczULiftIntHom_def (X : BasedTopPair.{u}) (n : ℕ)
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) X)) :
    hurewiczULiftIntHom X n a =
      (hurewiczHom (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n a).hom 1 := by
  rw [hurewiczULiftIntHom]; rfl

/-- Evaluation of `TauCeti.RelHomotopyGroup.hurewiczULiftIntHom` in terms of `hurewicz`. -/
@[simp, grind =]
theorem hurewiczULiftIntHom_apply (X : BasedTopPair.{u}) (n : ℕ)
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) X)) :
    hurewiczULiftIntHom X n a =
      (hurewicz (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 1) a.toMul).hom 1 := by
  rw [hurewiczULiftIntHom_def, hurewiczHom_apply]

/-- **Universe-polymorphic surjectivity of the relative Hurewicz homomorphism**: if `B ⊆ Y` is
path-connected, every point of `Y` is joined by a path to `B`, and `π_{k+1}(Y, B, b)` is trivial
for every `k < n + 1`, then `hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n` is surjective. -/
theorem surjective_hurewiczULiftIntHom {Y : TopCat.{u}} {B : Set Y}
    (b : B) {n : ℕ} (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a) (hB : IsPathConnected B)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Surjective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  let RZ := ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)
  have hex_apply (c : SingularCube (TopPair.ofSubset B).fst (n + 2))
      (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range (TopPair.ofSubset B).map))
      (x : ((cubeBoundaryPair.{u} (n + 2)).singularHomology RZ (n + 2) :
        ModuleCat (ULift.{u} ℤ))) :
      ∃ a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩),
        hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n a =
          TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) RZ (n + 2) x := by
    obtain ⟨a₀, ha₀⟩ := exists_hurewicz_eq_singularHomologyMap RZ b hB c hc
    let e := singularHomologyCubeBoundaryPairIso RZ (n + 2)
    let k : ℤ := (e.hom x).down
    have hk : k • e.inv (1 : ULift.{u} ℤ) = x := by
      have hm := map_zsmul e.inv.hom k (1 : ULift.{u} ℤ)
      change e.inv (k • 1) = k • e.inv 1 at hm
      have hk1 : k • (1 : ULift.{u} ℤ) = e.hom x := by ext; simp [k]
      rw [← hm, hk1, Iso.hom_inv_id_apply]
    refine ⟨k • Additive.ofMul a₀, ?_⟩
    rw [map_zsmul, hurewiczULiftIntHom_apply, toMul_ofMul, ha₀, ModuleCat.comp_apply, ← hk]
    exact (map_zsmul (TopPair.singularHomologyMap (cubeBoundaryPairHom c hc) RZ (n + 2)).hom k
      (e.inv 1)).symm
  have hex_cub (c : SingularCube (TopPair.ofSubset B).fst (n + 2))
      (hc : MapsTo c (Cube.boundary (Fin (n + 2))) (range (TopPair.ofSubset B).map)) :
      ∃ a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩),
        hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n a =
          (TopPair.singularCubicalHomologyIso (ULift.{u} ℤ) (TopPair.ofSubset B) (n + 2)).inv
            (((TopPair.ofSubset B).cubicalChainComplex (ULift.{u} ℤ)).homologyπ (n + 2)
              (TopPair.cubicalCycleOfCube (ULift.{u} ℤ) c hc)) := by
    rw [← homologyMap_cubeBoundaryPairHom_cubeBoundaryPairCycle (ULift.{u} ℤ) c hc,
      ← ModuleCat.comp_apply, TopPair.singularCubicalHomologyIso_inv_naturality,
      ModuleCat.comp_apply]
    exact hex_apply c hc _
  obtain ⟨D⟩ := nonempty_subspaceCubeDeformation_of_relHomotopyGroup (n := (n + 2 : ℕ)) h₀
    fun k hk a ↦ (subsingleton_iff_of_joined (N := Fin k)
      (X := ⟨TopPair.ofSubset B, b⟩) (hB.joinedIn _ b.property _ a.property).joined_subtype).1
        (h k (by
          have hk' : k + 1 < n + 2 := by exact_mod_cast hk
          omega))
  rw [← TopPair.range_ofSubset_map (B := B)] at D
  intro y
  let iso := TopPair.singularCubicalHomologyIso (ULift.{u} ℤ) (TopPair.ofSubset B) (n + 2)
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ _ (iso.hom y)
  let S := (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n).range.comap iso.inv.hom.toAddMonoidHom
  let T : Submodule (ULift.{u} ℤ)
      (((TopPair.ofSubset B).cubicalChainComplex (ULift.{u} ℤ)).homology (n + 2)) :=
    { S with
      smul_mem' k x hx := by
        rw [AddSubsemigroup.mem_carrier, AddSubmonoid.mem_toSubsemigroup,
          AddSubgroup.mem_toAddSubmonoid, AddSubgroup.mem_comap,
          LinearMap.toAddMonoidHom_coe] at hx ⊢
        rw [LinearMap.map_smul]
        obtain ⟨a, ha⟩ := hx
        refine ⟨k.down • a, ?_⟩
        rw [map_zsmul, ha]
        have hk_cast : k = (k.down : ULift.{u} ℤ) := by ext; simp
        conv_rhs => rw [hk_cast]
        exact (Int.cast_smul_eq_zsmul (ULift.{u} ℤ) k.down _).symm }
  have hmem := D.homologyπ_mem_of_cube (ULift.{u} ℤ) (m := n + 1)
    (by exact_mod_cast Nat.lt_succ_self _) T (fun c hc ↦ hex_cub c hc) z
  obtain ⟨a, ha⟩ := AddSubgroup.mem_comap.1 hmem
  rw [LinearMap.toAddMonoidHom_coe, hz, Iso.hom_inv_id_apply] at ha
  exact ⟨a, ha⟩

/-- **Universe-polymorphic injectivity of the relative Hurewicz homomorphism for a simply connected
subspace**: if `B ⊆ Y` is simply connected, every point of `Y` is joined by a path to `B`, and
`π_{k+1}(Y, B, b)` is trivial for all `k < n + 1`, then
`hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n` is injective (in every degree `n + 2 ≥ 2`, with no
connectivity assumption on `Y`). -/
theorem injective_hurewiczULiftIntHom_of_simplyConnected {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Injective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n) :=
  injective_hurewicz_ring_aux b (ULift.{u} ℤ) ULift.ringEquiv h₀ h
    (exists_singularCubicalHomologyIso_inv_cubeBoundaryPairCycle_ulift.{u} (n + 1))

/-- **Universe-polymorphic relative Hurewicz theorem for a simply connected subspace**: if
`B ⊆ Y` is simply connected, every point of `Y` is joined by a path to `B`, and `π_{k+1}(Y, B, b)`
is trivial for every `k < n + 1`, then `hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n` is
bijective. -/
theorem bijective_hurewiczULiftIntHom_of_simplyConnected {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Bijective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n) :=
  ⟨injective_hurewiczULiftIntHom_of_simplyConnected b h₀ h,
   surjective_hurewiczULiftIntHom b h₀ (isPathConnected_iff_pathConnectedSpace.2 inferInstance) h⟩

/-- **Universe-polymorphic relative Hurewicz isomorphism**
`π_{n+2}(Y, B, b) ≃+ H_{n+2}(Y, B; ULift.{u} ℤ)` for a simply connected subspace `B ⊆ Y`. -/
def hurewiczULiftAddEquivOfSimplyConnected {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) ≃+
      ↑((TopPair.ofSubset B).singularHomology (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2) :
        ModuleCat (ULift.{u} ℤ)) :=
  AddEquiv.ofBijective (hurewiczULiftIntHom ⟨TopPair.ofSubset B, b⟩ n)
    (bijective_hurewiczULiftIntHom_of_simplyConnected b h₀ h)

/-- Evaluation of `TauCeti.RelHomotopyGroup.hurewiczULiftAddEquivOfSimplyConnected`. -/
@[simp, grind =]
theorem hurewiczULiftAddEquivOfSimplyConnected_apply {Y : TopCat.{u}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩))
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)) :
    hurewiczULiftAddEquivOfSimplyConnected b h₀ h a =
      (hurewicz (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 1) a.toMul).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ a).trans (hurewiczULiftIntHom_apply _ n a)

section UniverseZero

/-- **Injectivity of the integral relative Hurewicz homomorphism**
`hurewiczIntHom : π_{n+2}(Y, B, b) →+ H_{n+2}(Y, B; ℤ)` for a simply connected subspace `B ⊆ Y` in
all degrees `n + 2 ≥ 2` (with no simple-connectivity assumption on `Y`). -/
theorem injective_hurewiczIntHom_of_simplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Injective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  have hinj := injective_hurewicz_ring_aux b ℤ (RingEquiv.refl ℤ) h₀ h
    (exists_singularCubicalHomologyIso_inv_homologyπ_cubeBoundaryPairCycle_eq_units_smul (n + 1))
  intro x y hxy; apply hinj; dsimp only
  rwa [hurewiczHom_apply, hurewiczHom_apply, ← hurewiczIntHom_apply, ← hurewiczIntHom_apply]

/-- **The relative Hurewicz theorem for a simply connected subspace**: if `B ⊆ Y` is simply
connected, every point of `Y` is joined by a path to `B`, and `π_{k+1}(Y, B, b)` is trivial for all
`k < n + 1`, then `hurewiczIntHom : π_{n+2}(Y, B, b) →+ H_{n+2}(Y, B; ℤ)` is bijective. -/
theorem bijective_hurewiczIntHom_of_simplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Function.Bijective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n) := by
  refine ⟨injective_hurewiczIntHom_of_simplyConnected b h₀ h, ?_⟩
  intro z
  obtain ⟨a, ha⟩ := surjective_hurewicz (n := n) b h₀
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance) (fun k hk ↦ h k (by omega)) z
  exact ⟨Additive.ofMul a, (hurewiczIntHom_apply _ n (Additive.ofMul a)).trans ha⟩

/-- **The relative Hurewicz isomorphism `π_{n+2}(Y, B, b) ≃+ H_{n+2}(Y, B; ℤ)`** for a simply
connected subspace `B ⊆ Y` in all degrees `n + 2 ≥ 2`. -/
def hurewiczAddEquivOfSimplyConnected {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩)) :
    Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩) ≃+
      ↑((TopPair.ofSubset B).singularHomology (ModuleCat.of ℤ ℤ) (n + 2) : ModuleCat ℤ) :=
  AddEquiv.ofBijective (hurewiczIntHom ⟨TopPair.ofSubset B, b⟩ n)
    (bijective_hurewiczIntHom_of_simplyConnected b h₀ h)

/-- Evaluation of `TauCeti.RelHomotopyGroup.hurewiczAddEquivOfSimplyConnected`. -/
@[simp, grind =]
theorem hurewiczAddEquivOfSimplyConnected_apply {Y : TopCat.{0}} {B : Set Y}
    [SimplyConnectedSpace B] (b : B) {n : ℕ}
    (h₀ : ∀ y : Y, ∃ a ∈ B, Joined y a)
    (h : ∀ k : ℕ, k < n + 1 →
      Subsingleton (RelHomotopyGroup (Fin k) ⟨TopPair.ofSubset B, b⟩))
    (a : Additive (RelHomotopyGroup (Fin (n + 1)) ⟨TopPair.ofSubset B, b⟩)) :
    hurewiczAddEquivOfSimplyConnected b h₀ h a =
      (hurewicz (ModuleCat.of ℤ ℤ) (n + 1) a.toMul).hom 1 :=
  (AddEquiv.ofBijective_apply _ _ a).trans (hurewiczIntHom_apply _ n a)

end UniverseZero

end TauCeti.RelHomotopyGroup

end
