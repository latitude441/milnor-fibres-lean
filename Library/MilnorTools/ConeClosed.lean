/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.PrevLink
public import Library.MilnorTools.ListOfFace

@[expose] public section

/-!
# The local fans of a facet and the coordinates of the doubled fan

HAND PROOF. (1) Take a complete simplicial fan with finitely many cones. The coordinates of a point with respect to a cone that contains it do not depend on the cone (`uniq`). On each closed cone they are linear, and the closed cones are finitely many, so they are continuous (`coord_ex`).
(2) The structure `PM` lists the properties of the linked pairs of facets that the proof uses. The two copies can be exchanged (`PM.dual`).
(3) Let A be a facet of the first copy (`local_fan`). For each B linked with A let G be the matrix that writes the rays of B in the rays of A. The columns of the matrices G span the maximal cones of a complete simplicial fan in ℝ^A. The matrix G has an inverse H, so the columns are independent. At each wall there is exactly one other facet. Its new column is minus the old column plus a combination of the other columns, so it is on the other side. The point (1,…,1) is only in the cone of the pair (A,A): each row of G and of H has one sign, so for such a B all entries of G and H are at least 0, and this gives B = A. The certificate theorem (all walls paired, one general point covered once) gives the fan.
(4) The facets of level m ≥ 2 have these properties. The coefficients do not depend on the lifts (`cf_eq`). G and H are inverse to each other (`GH_one`). The rows have one sign (`hV_row`, `gV_row`), by the rule for the rotation (`rot12`). The flips exist in the second place (`flipB_ex`) and, after a rotation (`flip_rot`), in the first place (`flipA_ex`). If G and H have no negative entry, then each column has one entry that is not 0. The form shows that this entry is 1, so the two facets are equal (`mono_eq`).
(5) The fan of the linked pairs is the doubled fan of an earlier file with new names for the vertices (`relabel`, `fan_Psi`). So each point has continuous coordinates of the two kinds. Two pairs at one point are joined by a chain of pairs at that point that change one ray at a time (`crd_all`).
(6) `flat1` puts these statements together in the statement `FLAT1`.

FIDELITY. This is a support file. The printed lemma on the local fans of a facet is stated in the file LocalFan of the folder MilnorSteps, with its fidelity statement. The present file has its proof.
-/

namespace FLATCHARTS

open F1

set_option linter.unusedSectionVars false

section Fan

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type} [LinearOrder ι] {r : ι → E} {Φ : Finset (Finset ι)}

theorem fmem {c : Finset ι} (hc : c ∈ facets Φ) : c ∈ Φ := (Finset.mem_filter.1 hc).1

/-- each face is in a facet -/
theorem to_facet {c : Finset ι} (hc : c ∈ Φ) : ∃ c' ∈ facets Φ, c ⊆ c' := by
  obtain ⟨c', h1, h2⟩ := Φ.exists_le_maximal hc
  exact ⟨c', Finset.mem_filter.2 ⟨h2.1, fun t ht hs => Finset.Subset.antisymm hs (h2.2 ht hs)⟩, h1⟩

variable (hF : F75.IsCompleteFan (⊤ : Submodule ℝ E) r Φ)

include hF

/-- the coordinates of a point are unique -/
theorem uniq {c c' : Finset ι} (hc : c ∈ Φ) (hc' : c' ∈ Φ) {l l' : ι → ℝ} (h0 : ∀ i, 0 ≤ l i) (h0' : ∀ i, 0 ≤ l' i) (hz : ∀ i, i ∉ c → l i = 0) (hz' : ∀ i, i ∉ c' → l' i = 0)
    (e : ∑ i ∈ c, l i • r i = ∑ i ∈ c', l' i • r i) : l = l' := by
  classical
  have h1 : ∑ i ∈ c, l i • r i ∈ F75.coneOf r (c ∩ c') := by
    rw [← hF.2.2.2.1 c hc c' hc']; exact ⟨⟨l, fun i _ => h0 i, rfl⟩, ⟨l', fun i _ => h0' i, e⟩⟩
  obtain ⟨k, -, ek⟩ := h1
  have key : ∀ {d : Finset ι} {p : ι → ℝ}, d ∈ Φ → c ∩ c' ⊆ d → (∀ i, i ∉ d → p i = 0) → ∑ i ∈ d, p i • r i = ∑ i ∈ c ∩ c', k i • r i → p = fun i => if i ∈ c ∩ c' then k i else 0 := by
    intro d p hd hs hp he
    have e2 : ∑ i ∈ c ∩ c', k i • r i = ∑ i ∈ d, (if i ∈ c ∩ c' then k i else 0) • r i := by
      rw [← Finset.sum_subset hs fun i _ hi => by rw [if_neg hi, zero_smul]]
      exact Finset.sum_congr rfl fun i hi => by rw [if_pos hi]
    have h3 := F76.Coord.coeff_eq_of_sum_eq (hF.2.2.1 d hd) (he.trans e2)
    funext i
    by_cases hi : i ∈ d
    · exact h3 i hi
    · rw [hp i hi, if_neg fun h => hi (hs h)]
  rw [key hc Finset.inter_subset_left hz ek, key hc' Finset.inter_subset_right hz' (e.symm.trans ek)]

variable [FiniteDimensional ℝ E]

/-- a linear function with given values on the rays of a maximal cone -/
theorem dual {c : Finset ι} (hc : c ∈ facets Φ) (t : ι → ℝ) : ∃ μ : E →ₗ[ℝ] ℝ, ∀ i ∈ c, μ (r i) = t i := by
  have hs' : ⊤ ≤ Submodule.span ℝ (Set.range fun v : c => r (v : ι)) := by
    rw [← HXT8.span_facet (E := (⊤ : Submodule ℝ E)) hF c hc]; exact Submodule.span_mono (by rintro _ ⟨v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩)
  let b := Module.Basis.mk (hF.2.2.1 c (fmem hc)) hs'
  refine ⟨b.constr ℝ fun i => t i, fun i hi => ?_⟩
  have h1 : b ⟨i, hi⟩ = r i := Module.Basis.mk_apply (hF.2.2.1 c (fmem hc)) hs' ⟨i, hi⟩
  rw [← h1]; exact b.constr_basis ℝ _ _

theorem crd {c : Finset ι} (hc : c ∈ facets Φ) (z : E) : ∃ a : ι → ℝ, z = ∑ i ∈ c, a i • r i := by
  classical
  obtain ⟨c0, hc0⟩ := (Submodule.mem_span_image_finset_iff_exists_fun ℝ (v := r) (s := c) (x := z)).1 (by rw [HXT8.span_facet (E := (⊤ : Submodule ℝ E)) hF c hc]; trivial)
  refine ⟨fun v => if h : v ∈ c then c0 ⟨v, h⟩ else 0, ?_⟩
  rw [← hc0, ← Finset.sum_coe_sort c fun v => (if h : v ∈ c then c0 ⟨v, h⟩ else 0) • r v]
  exact Finset.sum_congr rfl fun v _ => by simp

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

theorem cone_closed {c : Finset ι} (hc : c ∈ facets Φ) : IsClosed (F75.coneOf r c) := by
  classical
  choose μ hμ using fun i : ι => dual hF hc fun j => if j = i then 1 else 0
  have e : F75.coneOf r c = ⋂ i ∈ c, {z | 0 ≤ μ i z} := by
    have ev : ∀ (l : ι → ℝ), ∀ i ∈ c, μ i (∑ j ∈ c, l j • r j) = l i := fun l i hi => by
      rw [map_sum, Finset.sum_eq_single i (fun j hj hne => by rw [map_smul, hμ i j hj, if_neg hne, smul_zero]) (fun h => absurd hi h), map_smul, hμ i i hi, if_pos rfl, smul_eq_mul, mul_one]
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨l, hl, rfl⟩ i hi; rw [ev l i hi]; exact hl i hi
    · intro h
      obtain ⟨a, rfl⟩ := crd hF hc z
      exact ⟨a, fun i hi => by rw [← ev a i hi]; exact h i hi, rfl⟩
  rw [e]
  exact isClosed_biInter fun i _ => isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional _)

/-- the coordinates of the points in a complete simplicial fan: they exist and are continuous -/
theorem coord_ex : ∃ κ : E → ι → ℝ, (∀ i, Continuous fun z => κ z i) ∧ ∀ z, (∀ i, 0 ≤ κ z i) ∧ ∃ c ∈ facets Φ, (∀ i, i ∉ c → κ z i = 0) ∧ z = ∑ i ∈ c, κ z i • r i := by
  classical
  have h1 : ∀ z : E, ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∃ c ∈ facets Φ, (∀ i, i ∉ c → l i = 0) ∧ z = ∑ i ∈ c, l i • r i := by
    intro z
    obtain ⟨c, hc, l, hl, rfl⟩ := hF.2.2.2.2 z trivial
    obtain ⟨c', hc', hs⟩ := to_facet hc
    refine ⟨fun i => if i ∈ c then l i else 0, fun i => by dsimp only; split_ifs with h; exacts [hl i h, le_rfl], c', hc', fun i hi => if_neg fun h => hi (hs h), ?_⟩
    rw [← Finset.sum_subset hs fun i _ hi => by beta_reduce; rw [if_neg hi, zero_smul]]
    exact Finset.sum_congr rfl fun i hi => by beta_reduce; rw [if_pos hi]
  choose κ hκ using h1
  refine ⟨κ, fun i => ?_, hκ⟩
  refine LocallyFinite.continuous (f := fun c : facets Φ => F75.coneOf r (c : Finset ι)) (locallyFinite_of_finite _) ?_ (fun c => cone_closed hF c.2) fun c => ?_
  · refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨h0, c, hc, -, e⟩ := hκ z
    exact Set.mem_iUnion.2 ⟨⟨c, hc⟩, κ z, fun i _ => h0 i, e⟩
  · obtain ⟨μ, hμ⟩ := dual hF c.2 fun j => if j = i then 1 else 0
    have ev : ∀ z ∈ F75.coneOf r (c : Finset ι), κ z i = if i ∈ (c : Finset ι) then μ z else 0 := by
      rintro z ⟨l, hl, e⟩
      obtain ⟨h0, d, hd, h2, e'⟩ := hκ z
      have h3 := uniq hF (fmem hd) (fmem c.2) (l := κ z) (l' := fun j => if j ∈ (c : Finset ι) then l j else 0) h0 (fun j => by split_ifs with h; exacts [hl j h, le_rfl]) h2 (fun j hj => if_neg hj)
        (by rw [← e', e]; exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj])
      rw [h3]
      show (if i ∈ (c : Finset ι) then l i else 0) = _
      by_cases hi : i ∈ (c : Finset ι)
      · rw [if_pos hi, if_pos hi, e, map_sum, Finset.sum_eq_single i (fun j hj hne => by rw [map_smul, hμ j hj, if_neg hne, smul_zero]) (fun h => absurd hi h), map_smul, hμ i hi, if_pos rfl, smul_eq_mul, mul_one]
      · rw [if_neg hi, if_neg hi]
    by_cases hi : i ∈ (c : Finset ι)
    · exact (LinearMap.continuous_of_finiteDimensional μ).continuousOn.congr fun z hz => by rw [ev z hz, if_pos hi]
    · exact (continuousOn_const (c := (0:ℝ))).congr fun z hz => by rw [ev z hz, if_neg hi]

end Fan

end FLATCHARTS

namespace FLATCHARTS

open F1

set_option linter.unusedSectionVars false

/-- `1` for `true`, `-1` for `false` -/
def bsg (s : Bool) : ℝ := if s then 1 else -1

/-- The linked pairs of facets as an abstract model: vertices `X`, space `E`. It is self-dual (`PM.dual`). -/
structure PM (X E : Type) [LinearOrder X] [AddCommGroup E] [Module ℝ E] where
  F : Finset (Finset X)
  n : ℕ
  lk : Finset X → Finset X → Prop
  r1 : X → E
  r2 : X → E
  g : Finset X → X → X → ℝ
  h : Finset X → X → X → ℝ
  psi : E → X → ℝ
  phi : E → X → ℝ
  lkF : ∀ {A B}, lk A B → A ∈ F ∧ B ∈ F
  cd : ∀ {A}, A ∈ F → A.card = n
  self : ∀ {A}, A ∈ F → lk A A
  gs : ∀ {A}, A ∈ F → ∀ a ∈ A, ∀ b ∈ A, g A a b = if a = b then 1 else 0
  hs : ∀ {A}, A ∈ F → ∀ a ∈ A, ∀ b ∈ A, h A a b = if a = b then 1 else 0
  GH : ∀ {A B}, lk A B → ∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ B, g A a b * h B b a' = if a = a' then 1 else 0
  HG : ∀ {A B}, lk A B → ∀ b ∈ B, ∀ b' ∈ B, ∑ a ∈ A, h B b a * g A a b' = if b = b' then 1 else 0
  rg : ∀ {A B}, lk A B → ∀ a ∈ A, (∀ b ∈ B, 0 ≤ g A a b) ∨ ∀ b ∈ B, g A a b ≤ 0
  rh : ∀ {A B}, lk A B → ∀ b ∈ B, (∀ a ∈ A, 0 ≤ h B b a) ∨ ∀ a ∈ A, h B b a ≤ 0
  mono : ∀ {A B}, lk A B → (∀ a ∈ A, ∀ b ∈ B, 0 ≤ g A a b) → (∀ b ∈ B, ∀ a ∈ A, 0 ≤ h B b a) → A = B
  flA : ∀ {A}, A ∈ F → ∀ a ∈ A, ∀ s : Bool, ∃ (q : X) (c : X → ℝ), ∀ B, lk A B → (∀ b ∈ B, 0 ≤ bsg s * g A a b) →
    q ∉ A ∧ lk (insert q (A.erase a)) B ∧ (∀ b ∈ B, h B b q = -h B b a + ∑ e ∈ A.erase a, c e * h B b e) ∧
      ∀ A', lk A' B → A' ≠ A → A.erase a ⊆ A' → A' = insert q (A.erase a)
  flB : ∀ {B}, B ∈ F → ∀ b ∈ B, ∀ s : Bool, ∃ (q : X) (c : X → ℝ), ∀ A, lk A B → (∀ a ∈ A, 0 ≤ bsg s * h B b a) →
    q ∉ B ∧ lk A (insert q (B.erase b)) ∧ (∀ a ∈ A, g A a q = -g A a b + ∑ e ∈ B.erase b, c e * g A a e) ∧
      ∀ B', lk A B' → B' ≠ B → B.erase b ⊆ B' → B' = insert q (B.erase b)
  cov : ∀ z, ∃ A B, lk A B ∧ (∀ i, 0 ≤ psi z i) ∧ (∀ i, 0 ≤ phi z i) ∧ (∀ i, i ∉ A → psi z i = 0) ∧ (∀ i, i ∉ B → phi z i = 0) ∧
    z = ∑ a ∈ A, psi z a • r1 a + ∑ b ∈ B, phi z b • r2 b
  uni : ∀ {A B}, lk A B → ∀ (p q : X → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, i ∉ A → p i = 0) → (∀ i, i ∉ B → q i = 0) →
    ∀ z, z = ∑ a ∈ A, p a • r1 a + ∑ b ∈ B, q b • r2 b → psi z = p ∧ phi z = q
  gal : ∀ z, ∀ {A B A' B'}, lk A B → (∀ i, i ∉ A → psi z i = 0) → (∀ i, i ∉ B → phi z i = 0) → lk A' B' → (∀ i, i ∉ A' → psi z i = 0) → (∀ i, i ∉ B' → phi z i = 0) →
    Relation.ReflTransGen (fun P Q : Finset X × Finset X => (lk P.1 P.2 ∧ (∀ i, i ∉ P.1 → psi z i = 0) ∧ ∀ i, i ∉ P.2 → phi z i = 0) ∧
      (lk Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → psi z i = 0) ∧ ∀ i, i ∉ Q.2 → phi z i = 0) ∧
      ((P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card) ∨ (P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))) (A, B) (A', B')

namespace PM

variable {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E]

/-- the pair `(A, B)` is at `z`: `z` is in its cone -/
def At (P : PM X E) (z : E) (A B : Finset X) : Prop := P.lk A B ∧ (∀ i, i ∉ A → P.psi z i = 0) ∧ ∀ i, i ∉ B → P.phi z i = 0

/-- the model with the two copies exchanged -/
def dual (P : PM X E) : PM X E where
  F := P.F
  n := P.n
  lk A B := P.lk B A
  r1 := P.r2
  r2 := P.r1
  g := P.h
  h := P.g
  psi := P.phi
  phi := P.psi
  lkF h := (P.lkF h).symm
  cd := P.cd
  self := P.self
  gs := P.hs
  hs := P.gs
  GH h := P.HG h
  HG h := P.GH h
  rg h := P.rh h
  rh h := P.rg h
  mono h h1 h2 := (P.mono h h2 h1).symm
  flA := P.flB
  flB := P.flA
  cov z := by
    obtain ⟨A, B, h, h1, h2, h3, h4, h5⟩ := P.cov z
    exact ⟨B, A, h, h2, h1, h4, h3, h5.trans (add_comm _ _)⟩
  uni h p q h1 h2 h3 h4 z hz := (P.uni h q p h2 h1 h4 h3 z (hz.trans (add_comm _ _))).symm
  gal z A B A' B' h h1 h2 h' h1' h2' := by
    have key := P.gal z h h2 h1 h' h2' h1'
    refine key.lift Prod.swap ?_
    rintro ⟨A, B⟩ ⟨A', B'⟩ ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, h3⟩
    exact ⟨⟨a1, a3, a2⟩, ⟨b1, b3, b2⟩, h3.symm⟩

variable (P : PM X E)

theorem At_dual {z : E} {A B : Finset X} : P.dual.At z B A ↔ P.At z A B := ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

theorem psi0 (z : E) (i : X) : 0 ≤ P.psi z i := by obtain ⟨A, B, -, h, -⟩ := P.cov z; exact h i

theorem phi0 (z : E) (i : X) : 0 ≤ P.phi z i := P.dual.psi0 z i

theorem at_ex (z : E) : ∃ A B, P.At z A B := by obtain ⟨A, B, h, -, -, h1, h2, -⟩ := P.cov z; exact ⟨A, B, h, h1, h2⟩

variable {P}

/-- `z` from its coordinates, in each pair at `z` -/
theorem At.eq {z : E} {A B : Finset X} (h : P.At z A B) : z = ∑ a ∈ A, P.psi z a • P.r1 a + ∑ b ∈ B, P.phi z b • P.r2 b := by
  obtain ⟨A', B', h', -, -, h1, h2, e⟩ := P.cov z
  have aux : ∀ (p : X → ℝ) (r : X → E) (S S' : Finset X), (∀ i, i ∉ S → p i = 0) → (∀ i, i ∉ S' → p i = 0) → ∑ a ∈ S, p a • r a = ∑ a ∈ S', p a • r a := by
    intro p r S S' hS hS'
    exact (Finset.sum_subset (Finset.subset_union_left (s₂ := S')) fun i _ hi => by rw [hS i hi, zero_smul]).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := S)) fun i _ hi => by rw [hS' i hi, zero_smul]).symm
  conv_lhs => rw [e]
  rw [aux _ _ A' A h1 h.2.1, aux _ _ B' B h2 h.2.2]

/-- the sign of a row, as a `Bool` -/
theorem rgs {A B : Finset X} (h : P.lk A B) {a : X} (ha : a ∈ A) : ∃ s, ∀ b ∈ B, 0 ≤ bsg s * P.g A a b := by
  rcases P.rg h a ha with h1 | h1
  · exact ⟨true, fun b hb => by unfold bsg; simpa using h1 b hb⟩
  · exact ⟨false, fun b hb => by unfold bsg; simpa using h1 b hb⟩

theorem rhs {A B : Finset X} (h : P.lk A B) {b : X} (hb : b ∈ B) : ∃ s, ∀ a ∈ A, 0 ≤ bsg s * P.h B b a := rgs (P := P.dual) h hb

variable (P)

/-- the rays of the local fan at `A`: the columns of `G^(A,B)` -/
def rA (A : Finset X) (b : X) : A → ℝ := fun a => P.g A a b

open Classical in
/-- the cones of the local fan at `A` -/
noncomputable def FA (A : Finset X) : Finset (Finset X) := (P.F.filter (P.lk A)).biUnion Finset.powerset

variable {P}

theorem mem_FA {A c : Finset X} : c ∈ P.FA A ↔ ∃ B, P.lk A B ∧ c ⊆ B := by
  classical
  unfold FA
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨B, h, h1⟩ => ⟨B, h.2, h1⟩, fun ⟨B, h, h1⟩ => ⟨B, ⟨(P.lkF h).2, h⟩, h1⟩⟩

theorem fac_FA {A c : Finset X} : c ∈ facets (P.FA A) ↔ P.lk A c := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨B, h3, h4⟩ := mem_FA.1 h1
    rw [h2 B (mem_FA.2 ⟨B, h3, subset_rfl⟩) h4]; exact h3
  · intro h
    refine Finset.mem_filter.2 ⟨mem_FA.2 ⟨c, h, subset_rfl⟩, fun t ht hs => ?_⟩
    obtain ⟨B, h3, h4⟩ := mem_FA.1 ht
    have := Finset.eq_of_subset_of_card_le (hs.trans h4) (by rw [P.cd (P.lkF h3).2, P.cd (P.lkF h).2])
    exact Finset.Subset.antisymm hs (this ▸ h4)

/-- the linear form `q ↦ ∑ h_ba q_a` -/
noncomputable def lh (P : PM X E) (A B : Finset X) (b : X) : (A → ℝ) →ₗ[ℝ] ℝ := ∑ a : A, P.h B b a • LinearMap.proj a

theorem lh_ap (A B : Finset X) (b : X) (q : A → ℝ) : P.lh A B b q = ∑ a : A, P.h B b a * q a := by
  unfold lh; rw [LinearMap.sum_apply]; rfl

theorem lh_r {A B : Finset X} (h : P.lk A B) {b b' : X} (hb : b ∈ B) (hb' : b' ∈ B) : P.lh A B b (P.rA A b') = if b = b' then 1 else 0 := by
  rw [lh_ap, ← P.HG h b hb b' hb', ← Finset.sum_coe_sort A]; rfl

/-- **Lemma 1.1**, the local fan at `A` -/
theorem local_fan {A : Finset X} (hA : A ∈ P.F) : F75.IsCompleteFan (⊤ : Submodule ℝ (A → ℝ)) (P.rA A) (P.FA A) := by
  classical
  have hli : ∀ {B}, P.lk A B → LinearIndependent ℝ (fun b : B => P.rA A (b : X)) := fun {B} h => by
    rw [Fintype.linearIndependent_iff]
    intro l hl b
    have h1 := congrArg (P.lh A B b) hl
    rw [map_sum, map_zero, Finset.sum_eq_single b (fun j _ hj => by rw [map_smul, lh_r h b.2 j.2, if_neg fun e => hj (Subtype.ext e.symm), smul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      map_smul, lh_r h b.2 b.2, if_pos rfl, smul_eq_mul, mul_one] at h1
    exact h1
  have h1p : ((fun _ => 1 : A → ℝ)) = ∑ b ∈ A, (1:ℝ) • P.rA A b := by
    funext a
    rw [Finset.sum_apply, Finset.sum_eq_single (a : X)]
    · rw [Pi.smul_apply, smul_eq_mul, one_mul]; unfold rA; rw [P.gs hA a a.2 a a.2, if_pos rfl]
    · intro b hb hne; rw [Pi.smul_apply]; unfold rA; rw [P.gs hA a a.2 b hb, if_neg fun e => hne e.symm, smul_zero]
    · exact fun h => absurd a.2 h
  have honly : ∀ {B}, P.lk A B → (fun _ => 1 : A → ℝ) ∈ F75.coneOf (P.rA A) B → A = B := by
    rintro B h ⟨l, hl, e⟩
    have e1 : ∀ a ∈ A, ∑ b ∈ B, l b * P.g A a b = 1 := fun a ha => by
      have := congrFun e ⟨a, ha⟩
      rw [Finset.sum_apply] at this
      exact this.symm
    have hg : ∀ a ∈ A, ∀ b ∈ B, 0 ≤ P.g A a b := fun a ha => by
      rcases P.rg h a ha with h2 | h2
      · exact h2
      · exfalso
        have := Finset.sum_nonpos fun b hb => mul_nonpos_of_nonneg_of_nonpos (hl b hb) (h2 b hb)
        rw [e1 a ha] at this; linarith
    refine P.mono h hg fun b hb => ?_
    rcases P.rh h b hb with h2 | h2
    · exact h2
    ·
      have h3 := congrArg (P.lh A B b) e
      rw [map_sum, Finset.sum_eq_single b (fun j hj hne => by rw [map_smul, lh_r h hb hj, if_neg fun e => hne e.symm, smul_zero]) (fun h => absurd hb h),
        map_smul, lh_r h hb hb, if_pos rfl, smul_eq_mul, mul_one, lh_ap] at h3
      have h4 : ∑ a : A, P.h B b a * 1 = 0 := le_antisymm (Finset.sum_nonpos fun a _ => by rw [mul_one]; exact h2 a a.2) (h3 ▸ hl b hb)
      have h5 := (Finset.sum_eq_zero_iff_of_nonpos fun a _ => by rw [mul_one]; exact h2 a a.2).1 h4
      intro a ha
      have := h5 ⟨a, ha⟩ (Finset.mem_univ _)
      rw [mul_one] at this; exact this.ge
  have hc0 : (fun _ => 1 : A → ℝ) ∈ F75.coneOf (P.rA A) A := ⟨fun _ => 1, fun _ _ => zero_le_one, h1p⟩
  refine F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 (A → ℝ) X ⊤ (P.rA A) (P.FA A) {
    complex := ⟨mem_FA.2 ⟨A, P.self hA, Finset.empty_subset _⟩, fun s hs t ht => by
      obtain ⟨B, h1, h2⟩ := mem_FA.1 hs; exact mem_FA.2 ⟨B, h1, ht.trans h2⟩⟩
    card_eq := fun c hc => by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, P.cd hA, P.cd (P.lkF (fac_FA.1 hc)).2]
    indep := fun c hc => hli (fac_FA.1 hc)
    mem := fun _ _ _ _ => trivial
    closed := fun c hc b hb => by
      have h := fac_FA.1 hc
      obtain ⟨s, hs⟩ := rhs h hb
      obtain ⟨q, k, hq⟩ := P.flB (P.lkF h).2 b hb s
      obtain ⟨h1, h2, -, h3⟩ := hq A h hs
      refine ⟨insert q (c.erase b), ⟨fac_FA.2 h2, fun e => h1 (e ▸ Finset.mem_insert_self _ _), Finset.subset_insert _ _⟩, fun c' ⟨h4, h5, h6⟩ => h3 c' (fac_FA.1 h4) h5 h6⟩
    sep := fun c hc b hb c' hc' hne hs => by
      have h := fac_FA.1 hc
      obtain ⟨s, hs'⟩ := rhs h hb
      obtain ⟨q, k, hq⟩ := P.flB (P.lkF h).2 b hb s
      obtain ⟨h1, h2, h2', h3⟩ := hq A h hs'
      obtain rfl := h3 c' (fac_FA.1 hc') hne hs
      refine ⟨P.lh A c b, by rw [lh_r h hb hb, if_pos rfl], fun b' hb' => by rw [lh_r h hb (Finset.mem_of_mem_erase hb'), if_neg fun e => (Finset.ne_of_mem_erase hb') e.symm], fun b' hb' hn => ?_⟩
      obtain rfl : b' = q := (Finset.mem_insert.1 hb').resolve_right fun h => hn (Finset.mem_of_mem_erase h)
      have e : P.rA A b' = -P.rA A b + ∑ e ∈ c.erase b, k e • P.rA A e := by
        funext a
        rw [Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
        exact h2' a a.2
      rw [e, map_add, map_neg, lh_r h hb hb, if_pos rfl, map_sum, Finset.sum_eq_zero fun j hj => by
        rw [map_smul, lh_r h hb (Finset.mem_of_mem_erase hj), if_neg fun e => (Finset.ne_of_mem_erase hj) e.symm, smul_zero]]
      norm_num
    p := fun _ => 1
    p_mem := trivial
    p_generic := fun c hc s hs hp => by
      obtain rfl := honly (fac_FA.1 hc) (F76.Coord.coneOf_mono hs.1 hp)
      rw [h1p] at hp
      exact F76.Coord.sum_not_mem_coneOf_of_ssubset (hli (P.self hA)) (l := fun _ => 1) (fun _ _ => one_pos) hs hp
    cover := ⟨A, ⟨fac_FA.2 (P.self hA), hc0⟩, fun c ⟨h1, h2⟩ => (honly (fac_FA.1 h1) h2).symm⟩ }

end PM

end FLATCHARTS

namespace FLATCHARTS

open F1

set_option linter.unusedSectionVars false

attribute [local instance] FUSSRED.Cop.linearOrder

section Relabel

variable {E : Type} [AddCommGroup E] [Module ℝ E] {I J : Type} [LinearOrder I] [LinearOrder J] {r : I → E} {r' : J → E} {Φ : Finset (Finset I)} {Ψ : Finset (Finset J)}

theorem cone_img {θ : J → I} {c : Finset J} (hi : ∀ a ∈ c, ∀ a' ∈ c, θ a = θ a' → a = a') (hr : ∀ a ∈ c, r' a = r (θ a)) : F75.coneOf r' c = F75.coneOf r (c.image θ) := by
  classical
  have e : ∀ l : I → ℝ, ∑ a ∈ c.image θ, l a • r a = ∑ a ∈ c, l (θ a) • r' a := fun l => by
    rw [Finset.sum_image fun a ha a' ha' h => hi a ha a' ha' h]; exact Finset.sum_congr rfl fun a ha => by rw [hr a ha]
  ext z
  constructor
  · rintro ⟨l, hl, rfl⟩
    by_cases hc : c.Nonempty
    · obtain ⟨a0, ha0⟩ := hc
      let l' : I → ℝ := fun i => if h : ∃ a ∈ c, θ a = i then l h.choose else 0
      have hl' : ∀ a ∈ c, l' (θ a) = l a := fun a ha => by
        have h : ∃ a' ∈ c, θ a' = θ a := ⟨a, ha, rfl⟩
        simp only [l']; rw [dif_pos h]; exact congrArg l (hi _ h.choose_spec.1 a ha h.choose_spec.2)
      refine ⟨l', fun i hi' => ?_, ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi'; rw [hl' a ha]; exact hl a ha
      · rw [e]; exact Finset.sum_congr rfl fun a ha => by rw [hl' a ha]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hc]; exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨fun a => l (θ a), fun a ha => hl _ (Finset.mem_image_of_mem _ ha), e l⟩

/-- new names for the rays of a complete fan -/
theorem relabel (hF : F75.IsCompleteFan (⊤ : Submodule ℝ E) r Φ) (θ : J → I) (h0 : ∅ ∈ Ψ) (hd : ∀ c ∈ Ψ, ∀ c' ⊆ c, c' ∈ Ψ) (h1 : ∀ c ∈ Ψ, c.image θ ∈ Φ) (h2 : ∀ d ∈ Φ, ∃ c ∈ Ψ, c.image θ = d)
    (h3 : ∀ c ∈ Ψ, ∀ c' ∈ Ψ, ∀ a ∈ c, ∀ a' ∈ c', θ a = θ a' → a = a') (h4 : ∀ c ∈ Ψ, ∀ a ∈ c, r' a = r (θ a)) : F75.IsCompleteFan (⊤ : Submodule ℝ E) r' Ψ := by
  classical
  have hc : ∀ c ∈ Ψ, F75.coneOf r' c = F75.coneOf r (c.image θ) := fun c h => cone_img (h3 c h c h) (h4 c h)
  refine ⟨⟨h0, hd⟩, fun _ _ _ _ => trivial, fun c h => ?_, fun c h c' h' => ?_, fun z _ => ?_⟩
  · have hli := hF.2.2.1 _ (h1 c h)
    have := hli.comp (fun a : c => (⟨θ a, Finset.mem_image_of_mem _ a.2⟩ : c.image θ)) fun a a' e => Subtype.ext (h3 c h c h a a.2 a' a'.2 (congrArg Subtype.val e))
    convert this using 1
    funext a; exact h4 c h a a.2
  · rw [hc c h, hc c' h', hF.2.2.2.1 _ (h1 c h) _ (h1 c' h'), hc _ (hd c h _ Finset.inter_subset_left)]
    congr 1
    ext i
    simp only [Finset.mem_inter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨a', ha', e⟩⟩
      obtain rfl := h3 c h c' h' a ha a' ha' e.symm
      exact ⟨a, ⟨ha, ha'⟩, rfl⟩
    · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, ⟨a, ha', rfl⟩⟩
  · obtain ⟨d, hd', hz⟩ := hF.2.2.2.2 z trivial
    obtain ⟨c, h, rfl⟩ := h2 d hd'
    exact ⟨c, h, by rw [hc c h]; exact hz⟩

end Relabel

section Two

variable {X : Type} [LinearOrder X]

/-- the vertices of a pair, in the two copies -/
noncomputable def pr (A B : Finset X) : Finset (FUSSRED.Cop Bool X) := A.image (FUSSRED.Cop.mk false) ∪ B.image (FUSSRED.Cop.mk true)

theorem mem_pr {A B : Finset X} {j : FUSSRED.Cop Bool X} : j ∈ pr A B ↔ (j.cp = false ∧ j.vx ∈ A) ∨ (j.cp = true ∧ j.vx ∈ B) := by
  obtain ⟨b, v⟩ := j
  unfold pr
  simp only [Finset.mem_union, Finset.mem_image, FUSSRED.Cop.mk.injEq]
  constructor
  · rintro (⟨a, h, h1, rfl⟩ | ⟨a, h, h1, rfl⟩)
    · exact Or.inl ⟨h1.symm, h⟩
    · exact Or.inr ⟨h1.symm, h⟩
  · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
    · exact Or.inl ⟨v, h, h1.symm, rfl⟩
    · exact Or.inr ⟨v, h, h1.symm, rfl⟩

theorem mem_pr1 {A B : Finset X} {v : X} : (⟨false, v⟩ : FUSSRED.Cop Bool X) ∈ pr A B ↔ v ∈ A := by rw [mem_pr]; simp

theorem mem_pr2 {A B : Finset X} {v : X} : (⟨true, v⟩ : FUSSRED.Cop Bool X) ∈ pr A B ↔ v ∈ B := by rw [mem_pr]; simp

theorem pr_disj (A B : Finset X) : Disjoint (A.image (FUSSRED.Cop.mk false)) (B.image (FUSSRED.Cop.mk true)) := by
  rw [Finset.disjoint_left]; intro j h h'
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 h'
  exact Bool.false_ne_true (congrArg FUSSRED.Cop.cp e).symm

theorem mk_inj (b : Bool) : Function.Injective (FUSSRED.Cop.mk b : X → FUSSRED.Cop Bool X) := fun _ _ h => congrArg FUSSRED.Cop.vx h

theorem sum_pr {N : Type} [AddCommMonoid N] (A B : Finset X) (f : FUSSRED.Cop Bool X → N) : ∑ j ∈ pr A B, f j = ∑ a ∈ A, f ⟨false, a⟩ + ∑ b ∈ B, f ⟨true, b⟩ := by
  unfold pr
  rw [Finset.sum_union (pr_disj A B), Finset.sum_image fun a _ b _ h => mk_inj _ h, Finset.sum_image fun a _ b _ h => mk_inj _ h]

theorem card_pr (A B : Finset X) : (pr A B).card = A.card + B.card := by
  unfold pr
  rw [Finset.card_union_of_disjoint (pr_disj A B), Finset.card_image_of_injective _ (mk_inj _), Finset.card_image_of_injective _ (mk_inj _)]

theorem inter_pr (A B A' B' : Finset X) : pr A B ∩ pr A' B' = pr (A ∩ A') (B ∩ B') := by
  ext ⟨b, v⟩
  cases b
  · rw [Finset.mem_inter, mem_pr1, mem_pr1, mem_pr1, Finset.mem_inter]
  · rw [Finset.mem_inter, mem_pr2, mem_pr2, mem_pr2, Finset.mem_inter]

theorem pr_inj {A B A' B' : Finset X} (h : pr A B = pr A' B') : A = A' ∧ B = B' :=
  ⟨Finset.ext fun v => by rw [← mem_pr1 (B := B), h, mem_pr1], Finset.ext fun v => by rw [← mem_pr2 (A := A), h, mem_pr2]⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- the vectors of the two copies -/
def rj (r1 r2 : X → E) (j : FUSSRED.Cop Bool X) : E := if j.cp then r2 j.vx else r1 j.vx

variable [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

/-- the coordinates of the points in the fan of the pairs -/
theorem glob {lk : Finset X → Finset X → Prop} {n : ℕ} (hn : ∀ {A B}, lk A B → A.card = n ∧ B.card = n) {r1 r2 : X → E} {Ψ : Finset (Finset (FUSSRED.Cop Bool X))}
    (hfac : ∀ c, c ∈ facets Ψ ↔ ∃ A B, lk A B ∧ c = pr A B) (hF : F75.IsCompleteFan (⊤ : Submodule ℝ E) (rj r1 r2) Ψ) :
    ∃ psi phi : E → X → ℝ, (∀ i, Continuous fun z => psi z i) ∧ (∀ i, Continuous fun z => phi z i) ∧
      (∀ z, ∃ A B, lk A B ∧ (∀ i, 0 ≤ psi z i) ∧ (∀ i, 0 ≤ phi z i) ∧ (∀ i, i ∉ A → psi z i = 0) ∧ (∀ i, i ∉ B → phi z i = 0) ∧ z = ∑ a ∈ A, psi z a • r1 a + ∑ b ∈ B, phi z b • r2 b) ∧
      (∀ {A B}, lk A B → ∀ (p q : X → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, i ∉ A → p i = 0) → (∀ i, i ∉ B → q i = 0) →
        ∀ z, z = ∑ a ∈ A, p a • r1 a + ∑ b ∈ B, q b • r2 b → psi z = p ∧ phi z = q) ∧
      ∀ z, ∀ {A B A' B'}, lk A B → (∀ i, i ∉ A → psi z i = 0) → (∀ i, i ∉ B → phi z i = 0) → lk A' B' → (∀ i, i ∉ A' → psi z i = 0) → (∀ i, i ∉ B' → phi z i = 0) →
        Relation.ReflTransGen (fun P Q : Finset X × Finset X => (lk P.1 P.2 ∧ (∀ i, i ∉ P.1 → psi z i = 0) ∧ ∀ i, i ∉ P.2 → phi z i = 0) ∧
          (lk Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → psi z i = 0) ∧ ∀ i, i ∉ Q.2 → phi z i = 0) ∧
          ((P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card) ∨ (P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))) (A, B) (A', B') := by
  classical
  obtain ⟨κ, k1, k2⟩ := coord_ex hF
  have es : ∀ (A B : Finset X) (l : FUSSRED.Cop Bool X → ℝ), ∑ j ∈ pr A B, l j • rj r1 r2 j = ∑ a ∈ A, l ⟨false, a⟩ • r1 a + ∑ b ∈ B, l ⟨true, b⟩ • r2 b := fun A B l => by
    rw [sum_pr]; simp [rj]
  have cone_iff : ∀ z A B, lk A B → (z ∈ F75.coneOf (rj r1 r2) (pr A B) ↔ (∀ i, i ∉ A → κ z ⟨false, i⟩ = 0) ∧ ∀ i, i ∉ B → κ z ⟨true, i⟩ = 0) := by
    intro z A B h
    have hc := (hfac _).2 ⟨A, B, h, rfl⟩
    obtain ⟨h0, d, hd, h3, h4⟩ := k2 z
    constructor
    · rintro ⟨l, hl, e⟩
      have h5 := uniq hF (fmem hd) (fmem hc) (l := κ z) (l' := fun j => if j ∈ pr A B then l j else 0) h0 (fun j => by split_ifs with h; exacts [hl j h, le_rfl]) h3 (fun j hj => if_neg hj)
        (by rw [← h4, e]; exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj])
      rw [h5]
      exact ⟨fun i hi => if_neg fun h => hi (mem_pr1.1 h), fun i hi => if_neg fun h => hi (mem_pr2.1 h)⟩
    · rintro ⟨h5, h6⟩
      refine ⟨κ z, fun j _ => h0 j, ?_⟩
      conv_lhs => rw [h4]
      have hz : ∀ j, j ∉ pr A B → κ z j = 0 := by
        rintro ⟨b, v⟩ hj
        cases b
        · exact h5 v fun h => hj (mem_pr1.2 h)
        · exact h6 v fun h => hj (mem_pr2.2 h)
      exact (Finset.sum_subset (Finset.subset_union_left (s₂ := pr A B)) fun i _ hi => by rw [h3 i hi, zero_smul]).trans
        (Finset.sum_subset (Finset.subset_union_right (s₁ := d)) fun i _ hi => by rw [hz i hi, zero_smul]).symm
  refine ⟨fun z v => κ z ⟨false, v⟩, fun z v => κ z ⟨true, v⟩, fun i => k1 _, fun i => k1 _, fun z => ?_, ?_, ?_⟩
  · obtain ⟨h0, d, hd, h3, h4⟩ := k2 z
    obtain ⟨A, B, h, rfl⟩ := (hfac d).1 hd
    exact ⟨A, B, h, fun _ => h0 _, fun _ => h0 _, fun i hi => h3 _ fun h => hi (mem_pr1.1 h), fun i hi => h3 _ fun h => hi (mem_pr2.1 h), by rw [← es]; exact h4⟩
  · intro A B h p q hp hq hA hB z hz
    obtain ⟨h0, d, hd, h3, h4⟩ := k2 z
    have hc := (hfac _).2 ⟨A, B, h, rfl⟩
    have h5 := uniq hF (fmem hd) (fmem hc) (l := κ z) (l' := fun j => if j.cp then q j.vx else p j.vx) h0 (fun j => by split_ifs; exacts [hq _, hp _]) h3
      (by
        rintro ⟨b, v⟩ hj
        cases b
        · exact hA v fun h => hj (mem_pr1.2 h)
        · exact hB v fun h => hj (mem_pr2.2 h))
      (by rw [← h4, es, hz]; simp)
    exact ⟨funext fun v => by show κ z _ = _; rw [h5]; rfl, funext fun v => by show κ z _ = _; rw [h5]; rfl⟩
  · intro z A B A' B' h h1 h2 h' h1' h2'
    have key := CLSTAB.gallery hF z ((hfac _).2 ⟨A, B, h, rfl⟩) ((hfac _).2 ⟨A', B', h', rfl⟩) ((cone_iff z A B h).2 ⟨h1, h2⟩) ((cone_iff z A' B' h').2 ⟨h1', h2'⟩)
    let R := fun P Q : Finset X × Finset X => (lk P.1 P.2 ∧ (∀ i, i ∉ P.1 → κ z ⟨false, i⟩ = 0) ∧ ∀ i, i ∉ P.2 → κ z ⟨true, i⟩ = 0) ∧
          (lk Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → κ z ⟨false, i⟩ = 0) ∧ ∀ i, i ∉ Q.2 → κ z ⟨true, i⟩ = 0) ∧
          ((P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card) ∨ (P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))
    suffices ∀ d, Relation.ReflTransGen _ (pr A B) d → ∃ Q : Finset X × Finset X, d = pr Q.1 Q.2 ∧ Relation.ReflTransGen R (A, B) Q by
      obtain ⟨⟨Q1, Q2⟩, e, hQ⟩ := this _ key
      obtain ⟨rfl, rfl⟩ := pr_inj e
      exact hQ
    intro d hd
    induction hd with
    | refl => exact ⟨(A, B), rfl, .refl⟩
    | @tail d d' _ hs ih =>
      obtain ⟨⟨P1, P2⟩, rfl, hP⟩ := ih
      obtain ⟨g1, g2, g3, g4, g5⟩ := hs
      obtain ⟨P1', P2', g6, e⟩ := (hfac _).1 g1
      obtain ⟨rfl, rfl⟩ := pr_inj e
      obtain ⟨Q1, Q2, g7, rfl⟩ := (hfac _).1 g2
      refine ⟨(Q1, Q2), rfl, hP.tail ⟨⟨g6, (cone_iff z _ _ g6).1 g3⟩, ⟨g7, (cone_iff z _ _ g7).1 g4⟩, ?_⟩⟩
      rw [inter_pr, card_pr, card_pr] at g5
      replace g5 : (P1 ∩ Q1).card + (P2 ∩ Q2).card + 1 = P1.card + P2.card := g5
      obtain ⟨n1, n2⟩ : P1.card = n ∧ P2.card = n := hn g6
      obtain ⟨n3, n4⟩ : Q1.card = n ∧ Q2.card = n := hn g7
      have l1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := P1) (s₂ := Q1))
      have l2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := P2) (s₂ := Q2))
      have full : ∀ {S S' : Finset X}, S.card = n → S'.card = n → (S ∩ S').card = n → S = S' := fun hS hS' hi => by
        have e1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hS, hi] : _ ≤ (_ ∩ _ : Finset X).card)
        have e2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hS', hi] : _ ≤ (_ ∩ _ : Finset X).card)
        exact e1.symm.trans e2
      by_cases hc : (P1 ∩ Q1).card = n
      · exact Or.inl ⟨full n1 n3 hc, by show (P2 ∩ Q2).card + 1 = P2.card; omega⟩
      · exact Or.inr ⟨full n2 n4 (by show (P2 ∩ Q2).card = n; omega), by show (P1 ∩ Q1).card + 1 = P1.card; omega⟩

end Two

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `r` is the coefficient of `d_a` in the expansion of `d_b` in the `d_e`, `e` a lift of the `m`-cluster of the facet `A` in the window `[t_b + δ, t_b + δ + L - 1]`, for the lift `a` in this window. -/
def IsCf (χ : Bicolouring cs) (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) (r : ℝ) : Prop :=
  ∃ C y f, Fct χ st m C y f A ∧ ∃ x ∈ C, ∃ z y', IsPl χ z ∧ a = cl χ st m x (y x) ∧ b = cl χ st m z y' ∧ z.1 + δ ≤ x.1 ∧ x.1 ≤ z.1 + δ + Lp χ m - 1 ∧
    ∃ G : ℤ × B → ℝ, dv χ z = ∑ e ∈ Wn χ m C (z.1 + δ), G e • dv χ e ∧ r = G x

open Classical in
/-- the coefficient of `IsCf` -/
noncomputable def cf (χ : Bicolouring cs) (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) : ℝ :=
  if h : ∃ r, IsCf χ st m δ A a b r then h.choose else 0

end Defs

section Bas

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))}

include hM hst hm in
/-- the coefficient does not depend on the lifts -/
theorem cf_eq {δ : ℤ} (hA : Fct χ st m C y f A) {x z : ℤ × B} (hx : x ∈ C) (hz : IsPl χ z) (h0 : z.1 + δ ≤ x.1) (h1 : x.1 ≤ z.1 + δ + LL - 1) {G : ℤ × B → ℝ}
    (hG : dv χ z = ∑ e ∈ Wn χ m C (z.1 + δ), G e • dv χ e) (v : V) : cf χ st m δ A (cl χ st m x (y x)) (cl χ st m z v) = G x := by
  have hex : ∃ r, IsCf χ st m δ A (cl χ st m x (y x)) (cl χ st m z v) r := ⟨_, C, y, f, hA, x, hx, z, v, hz, rfl, rfl, h0, h1, G, hG, rfl⟩
  unfold cf
  rw [dif_pos hex]
  obtain ⟨C1, y1, f1, hA1, x1, hx1, z1, v1, hz1, e1, e2, g0, g1, G1, hG1, e3⟩ := hex.choose_spec
  rw [e3]
  obtain ⟨rfl, hy, -⟩ := fct_uniq hM χ hm hst hA hA1
  obtain ⟨k, k1, -⟩ := (cl_iff hM χ hst).1 e1
  obtain ⟨k', k1', -⟩ := (cl_iff hM χ hst).1 e2
  have t1 : x1.1 = x.1 + k * LL := by rw [k1]; rfl
  have t2 : z1.1 = z.1 + k' * LL := by rw [k1']; rfl
  have hC := hA.clu.1
  have ek : x1 = shk χ st m k' x := by
    refine SL_win hM χ (st := st) (m := m) ?_ ?_ ?_
    · exact SL_trans hM χ hst (SL_symm hM χ hst ⟨k, k1⟩) ⟨k', rfl⟩
    · have : (shk χ st m k' x).1 = x.1 + k' * LL := rfl
      rw [this]; omega
    · have : (shk χ st m k' x).1 = x.1 + k' * LL := rfl
      rw [this]; omega
  have mv : ∀ e, dv χ (shk χ st m k' e) = VIII11M.sg (m * k') • ρ cs (gg ^ k') (dv χ e) := fun e => by rw [dv_sh hM χ hst, sgv_sg]
  have es : ∑ e ∈ Wn χ m C (z1.1 + δ), G1 e • dv χ e = ∑ e ∈ Wn χ m C (z.1 + δ), G1 (shk χ st m k' e) • dv χ (shk χ st m k' e) := by
    refine Finset.sum_nbij' (shk χ st m (-k')) (shk χ st m k') (fun e he => ?_) (fun e he => ?_) (fun e _ => ?_) (fun e _ => ?_) (fun e _ => ?_)
    · obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he
      have : (shk χ st m (-k') e).1 = e.1 - k' * LL := by rw [sh_fst' χ]; ring
      exact (mem_Wn χ).2 ⟨hC.sh e p1 _, by rw [this]; omega, by rw [this]; omega⟩
    · obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 he
      have : (shk χ st m k' e).1 = e.1 + k' * LL := rfl
      exact (mem_Wn χ).2 ⟨hC.sh e p1 _, by rw [this]; omega, by rw [this]; omega⟩
    · rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
    · rw [sh_sh' hM χ hst, neg_add_cancel, sh_zero']
    · rw [sh_sh' hM χ hst, add_neg_cancel, sh_zero']
  have h3 : dv χ z = ∑ e ∈ Wn χ m C (z.1 + δ), G1 (shk χ st m k' e) • dv χ e := by
    have h4 : VIII11M.sg (m * k') • ρ cs (gg ^ k') (dv χ z) = VIII11M.sg (m * k') • ρ cs (gg ^ k') (∑ e ∈ Wn χ m C (z.1 + δ), G1 (shk χ st m k' e) • dv χ e) := by
      rw [← mv z, ← k1', hG1, es, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [mv, map_smul, smul_comm]
    have h5 := congrArg (ρ cs (gg ^ k')⁻¹) (smul_right_injective V (sg_ne ((m:ℤ) * k')) h4)
    rwa [rho_inv, rho_inv] at h5
  have h6 := FIVEFLIPS.uniq_exp hM χ (m := m) hC (h3.symm.trans hG) x ((mem_Wn χ).2 ⟨hx, h0, h1⟩)
  rw [ek]; exact h6

include hM hst in
/-- a vertex of a facet has a lift in each window -/
theorem vlift (hA : Fct χ st m C y f A) (s : ℤ) {v : Cl} (hv : v ∈ A) : ∃ a ∈ Wn χ m C s, v = cl χ st m a (y a) := by
  obtain ⟨a, ha, rfl⟩ := (hA.vec v).1 hv
  obtain ⟨k, h1, h2⟩ := win_ex hM χ (st := st) (m := m) s a
  exact ⟨_, (mem_Wn χ).2 ⟨hA.clu.1.sh a ha k, h1, h2⟩, (FIVEFLIPS.vtx_lift hM χ hst hA ha k).symm⟩

include hM hst in
theorem cl_inj {a : ℤ × B} {u v : V} (h : cl χ st m a u = cl χ st m a v) : u = v := by
  obtain ⟨k, h1, h2⟩ := (cl_iff hM χ hst).1 h
  have h3 : a.1 = a.1 + k * LL := congrArg Prod.fst h1
  have h4 := L_pos hM χ (m := m)
  have hk : k = 0 := by
    have : k * LL = 0 := by omega
    exact (mul_eq_zero.1 this).resolve_right h4.ne'
  rw [h2, hk, mul_zero, sgv_even (by simp)]

include hM hst in
theorem cl_win {s : ℤ} {a a' : ℤ × B} (ha : a ∈ Wn χ m C s) (ha' : a' ∈ Wn χ m C s) {u v : V} (h : cl χ st m a u = cl χ st m a' v) : a = a' := by
  obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h
  exact win_ne hM χ ((mem_Wn χ).1 ha).2 ((mem_Wn χ).1 ha').2 ⟨k, h1⟩

include hM hst in
/-- the vertices of a facet are given by the lifts in a window -/
theorem A_img (hA : Fct χ st m C y f A) (s : ℤ) : A = (fun a => cl χ st m a (y a)) '' (Wn χ m C s : Set (ℤ × B)) := by
  ext v; constructor
  · intro h; obtain ⟨a, ha, rfl⟩ := vlift hM χ hst hA s h; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact (hA.vec _).2 ⟨a, ((mem_Wn χ).1 (Finset.mem_coe.1 ha)).1, rfl⟩

include hM hst in
theorem A_fin (hA : Fct χ st m C y f A) : A.Finite := by
  rw [A_img hM χ hst hA 0]; exact (Finset.finite_toSet _).image _

include hM hst hm in
theorem A_card {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) : A.card = Fintype.card B := by
  classical
  have e : A = (Wn χ m C 0).image fun a => cl χ st m a (y a) := Finset.coe_injective (by rw [Finset.coe_image]; exact A_img hM χ hst hA 0)
  rw [← cl_card hM χ hm hst hA.clu 0, e]
  exact Finset.card_image_of_injOn fun a ha a' ha' h => cl_win hM χ hst ha ha' h

include hM hst hm in
/-- there are finitely many facets -/
theorem Fcs_fin : (Fcs χ st m).Finite := by
  classical
  let S : Finset (Finset (ℤ × B)) := (Finset.Icc (0:ℤ) (0 + LL - 1) ×ˢ (Finset.univ : Finset B)).powerset
  refine ((S.finite_toSet.prod (Set.finite_univ (α := W))).image fun p => fac χ st m (orb χ st m p.1) p.2 0).subset ?_
  rintro A ⟨C, g, hC, rfl⟩
  refine ⟨(Wn χ m C 0, g), ⟨Finset.mem_coe.2 (Finset.mem_powerset.2 fun a ha => ?_), trivial⟩, ?_⟩
  · obtain ⟨-, h1, h2⟩ := (mem_Wn χ).1 ha
    exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, Finset.mem_univ _⟩
  · show fac χ st m (orb χ st m (Wn χ m C 0)) g 0 = _
    rw [orb_Wn hM χ hst hC.1]

/-- a linear order of the classes (any order will do) -/
@[instance_reducible]
noncomputable def clo (B : Type) : LinearOrder (Set ((ℤ × B) × (B →₀ ℝ))) := IsWellOrder.linearOrder WellOrderingRel

/-- equality of classes, from this order -/
@[instance_reducible]
noncomputable def cdec (B : Type) : DecidableEq (Set ((ℤ × B) × (B →₀ ℝ))) := fun a b => (clo B).toDecidableEq a b

open Classical in
/-- the facets, as finite sets -/
noncomputable def Fs (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Finset (Finset Cl) :=
  if h : (Fcs χ st m).Finite then h.toFinset.image fun A => if h : A.Finite then h.toFinset else ∅ else ∅

include hM hst hm in
theorem mem_Fs {A : Finset Cl} : A ∈ Fs χ st m ↔ (A : Set Cl) ∈ Fcs χ st m := by
  classical
  have hf : ∀ A ∈ Fcs χ st m, A.Finite := fun A hA => by obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA; exact A_fin hM χ hst h
  unfold Fs
  rw [dif_pos (Fcs_fin hM χ hm hst), Finset.mem_image]
  constructor
  · rintro ⟨A', h, rfl⟩
    have h' := (Set.Finite.mem_toFinset _).1 h
    rw [dif_pos (hf A' h'), Set.Finite.coe_toFinset]; exact h'
  · intro h
    exact ⟨A, (Set.Finite.mem_toFinset _).2 h, by rw [dif_pos (hf _ h)]; exact Finset.coe_injective (Set.Finite.coe_toFinset _)⟩

include hM hst hm in
theorem fct_of {A : Finset Cl} (hA : A ∈ Fs χ st m) : ∃ C y f, Fct χ st m C y f (A : Set Cl) := fcs_ex hM χ hm hst ((mem_Fs hM χ hm hst).1 hA)

end Bas

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The entry `G^(A,A')_ab`**, `a` a vertex of the facet `A`, `b` a vertex of `A'`: the coefficient of `d_a` in the expansion `d_b = ∑ G_eb d_e`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`. It depends only on `A` and `b`. -/
noncomputable def gV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) : ℝ := cf χ st m (1 - Lp χ m) A a b

/-- **The entry `H^(A,A')_ba`**, `a` a vertex of the facet `A`, `b` a vertex of `A'`: the coefficient of `d_b` in the expansion `d_a = ∑ H_ea d_e`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`. It depends only on `A'` and `a`. -/
noncomputable def hV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (b a : Set ((ℤ × B) × (B →₀ ℝ))) : ℝ := cf χ st m 0 A' b a

/-- `(A, A')` is a linked pair of facets -/
def LK (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop :=
  (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m ∧ (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m ∧ Linked χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ))))

end Defs

section Mat

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

variable {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))} {G K : ℤ × B → ℤ × B → ℝ}

include hM hst hm in
theorem gV_eq (hA : Fct χ st m C y f A) (hG : IsG χ m C D G) (hD : ∀ b ∈ D, IsPl χ b) {a b : ℤ × B} (hb : b ∈ D) (ha : a ∈ Wn χ m C (b.1 - LL + 1)) (v : V) :
    gV χ st m A (cl χ st m a (y a)) (cl χ st m b v) = G a b := by
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha
  exact cf_eq hM χ hm hst hA p1 (hD b hb) (by omega) (by omega) (G := fun e => G e b) (by rw [show b.1 + (1 - LL) = b.1 - LL + 1 by ring]; exact hG b hb) v

include hM hst hm in
theorem hV_eq (hA' : Fct χ st m D y' f' A') (hK : IsK χ m C D K) (hC : ∀ a ∈ C, IsPl χ a) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ Wn χ m D a.1) (v : V) :
    hV χ st m A' (cl χ st m b (y' b)) (cl χ st m a v) = K b a := by
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 hb
  exact cf_eq hM χ hm hst hA' p1 (hC a ha) (by omega) (by omega) (G := fun e => K e a) (by rw [add_zero]; exact hK a ha) v

include hM hst in
theorem lif_vtx (hA : Fct χ st m C y f A) {a : ℤ × B} (ha : a ∈ C) (s : ℤ) : cl χ st m (lif χ st m s a) (y (lif χ st m s a)) = cl χ st m a (y a) := FIVEFLIPS.vtx_lift hM χ hst hA ha _

include hM hst hm in
theorem gV_lif (hA : Fct χ st m C y f A) (hG : IsG χ m C D G) (hD : ∀ b ∈ D, IsPl χ b) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D) (v : V) :
    gV χ st m A (cl χ st m a (y a)) (cl χ st m b v) = G (lif χ st m (b.1 - LL + 1) a) b := by
  rw [← lif_vtx hM χ hst hA ha (b.1 - LL + 1)]
  exact gV_eq hM χ hm hst hA hG hD hb (lif_mem hM χ hA.clu.1 _ ha) v

include hM hst hm in
theorem hV_lif (hA' : Fct χ st m D y' f' A') (hK : IsK χ m C D K) (hC : ∀ a ∈ C, IsPl χ a) {a b : ℤ × B} (ha : a ∈ C) (hb : b ∈ D) (v : V) :
    hV χ st m A' (cl χ st m b (y' b)) (cl χ st m a v) = K (lif χ st m a.1 b) a := by
  rw [← lif_vtx hM χ hst hA' hb a.1]
  exact hV_eq hM χ hm hst hA' hK hC ha (lif_mem hM χ hA'.clu.1 _ hb) v

include hM hst in
theorem sum_A {A : Finset Cl} (hA : Fct χ st m C y f (A : Set Cl)) {x : B → ℤ × B} (hx : Enu χ st m C x) {N : Type} [AddCommMonoid N] (F : Cl → N) :
    ∑ v ∈ A, F v = ∑ i, F (cl χ st m (x i) (y (x i))) := by
  classical
  have e : A = Finset.univ.image fun i => cl χ st m (x i) (y (x i)) := Finset.coe_injective (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact vert_rng hM χ hst hA hx)
  rw [e, Finset.sum_image fun a _ b _ h => vert_inj hM χ hst hA hx h]

include hM hst in
theorem enu_vtx {A : Set Cl} (hA : Fct χ st m C y f A) {x : B → ℤ × B} (hx : Enu χ st m C x) {v : Cl} (hv : v ∈ A) : ∃ i, v = cl χ st m (x i) (y (x i)) := by
  rw [vert_rng hM χ hst hA hx] at hv; obtain ⟨i, rfl⟩ := hv; exact ⟨i, rfl⟩

include hM hst hm2 in
/-- `G H = 1`, `H G = 1` -/
theorem GH_one {A A' : Finset Cl} (h : LK χ st m A A') :
    (∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ A', gV χ st m A a b * hV χ st m A' b a' = if a = a' then 1 else 0) ∧
    ∀ b ∈ A', ∀ b' ∈ A', ∑ a ∈ A, hV χ st m A' b a * gV χ st m A a b' = if b = b' then 1 else 0 := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  have hml := lk_ml1 hM χ hm hst hA hA' h.2.2
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  obtain ⟨x, hx⟩ := enu_ex hM χ hm hst hA.clu
  obtain ⟨z, hz⟩ := enu_ex hM χ hm hst hA'.clu
  have e1 := GK_one χ hM hst hm2 hA.clu.1 hA'.clu.1 hml hG hK hx hz
  have e2 : Km χ st m K x z * Gm χ st m G x z = 1 := mul_eq_one_comm.1 e1
  have g1 : ∀ i j, gV χ st m A (cl χ st m (x i) (y (x i))) (cl χ st m (z j) (y' (z j))) = Gm χ st m G x z i j := fun i j => gV_lif hM χ hm hst hA hG hA'.clu.1.pl (hx.1 i) (hz.1 j) _
  have g2 : ∀ i j, hV χ st m A' (cl χ st m (z j) (y' (z j))) (cl χ st m (x i) (y (x i))) = Km χ st m K x z j i := fun i j => hV_lif hM χ hm hst hA' hK hA.clu.1.pl (hx.1 i) (hz.1 j) _
  constructor
  · intro a ha a' ha'
    obtain ⟨i, rfl⟩ := enu_vtx hM χ hst hA hx (Finset.mem_coe.2 ha)
    obtain ⟨i', rfl⟩ := enu_vtx hM χ hst hA hx (Finset.mem_coe.2 ha')
    rw [sum_A hM χ hst hA' hz]
    simp only [g1, g2]
    have := congrFun (congrFun e1 i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [this]
    exact if_congr ⟨fun h => by rw [h], fun h => vert_inj hM χ hst hA hx h⟩ rfl rfl
  · intro a ha a' ha'
    obtain ⟨i, rfl⟩ := enu_vtx hM χ hst hA' hz (Finset.mem_coe.2 ha)
    obtain ⟨i', rfl⟩ := enu_vtx hM χ hst hA' hz (Finset.mem_coe.2 ha')
    rw [sum_A hM χ hst hA hx]
    simp only [g1, g2]
    have := congrFun (congrFun e2 i) i'
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [this]
    exact if_congr ⟨fun h => by rw [h], fun h => vert_inj hM χ hst hA' hz h⟩ rfl rfl

include hM hst hm in
/-- the matrix of `(A, A)` is `1` -/
theorem cf_self {A : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) {δ : ℤ} (h0 : δ ≤ 0) (h1 : 0 ≤ δ + LL - 1) : ∀ a ∈ A, ∀ b ∈ A, cf χ st m δ (A : Set Cl) a b = if a = b then 1 else 0 := by
  classical
  obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
  intro a ha b hb
  obtain ⟨b0, hb0, rfl⟩ := (h.vec b).1 hb
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst h (b0.1 + δ) ha
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
  have hw : b0 ∈ Wn χ m C (b0.1 + δ) := (mem_Wn χ).2 ⟨hb0, by omega, by omega⟩
  rw [cf_eq hM χ hm hst h p1 (h.clu.1.pl b0 hb0) p2 p3 (G := fun e => if e = b0 then 1 else 0) (by simp [hw]) (y b0)]
  exact if_congr ⟨fun h => by rw [h], fun e => cl_win hM χ hst ha0 hw e⟩ rfl rfl

include hM hst hm2 in
/-- each row of `H` has one sign -/
theorem hV_row {A A' : Finset Cl} (h : LK χ st m A A') : ∀ b ∈ A', (∀ a ∈ A, 0 ≤ hV χ st m A' b a) ∨ ∀ a ∈ A, hV χ st m A' b a ≤ 0 := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := (hA'.vec b).1 hb
  have key : ∀ a ∈ A, ∃ a0 ∈ Wn χ m C (b0.1 - LL + 1), hV χ st m A' (cl χ st m b0 (y' b0)) a = K b0 a0 := fun a ha => by
    obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
    obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
    exact ⟨a0, ha0, hV_eq hM χ hm hst hA' hK hA.clu.1.pl p1 ((mem_Wn χ).2 ⟨hb0, by omega, by omega⟩) _⟩
  rcases K_row χ hM hm2 hst hA hA' h.2.2 hK hb0 with h1 | h1
  · exact Or.inl fun a ha => by obtain ⟨a0, h2, e⟩ := key a ha; rw [e]; exact h1 a0 h2
  · exact Or.inr fun a ha => by obtain ⟨a0, h2, e⟩ := key a ha; rw [e]; exact h1 a0 h2

include hM hst hm in
/-- the coefficient of one vector for two windows -/
theorem cf_win (hA : Fct χ st m C y f A) {z : ℤ × B} (hz : IsPl χ z) {δ δ' : ℤ} {c : ℤ × B → ℝ} (hc : dv χ z = ∑ e ∈ Wn χ m C (z.1 + δ), c e • dv χ e)
    (hs : ∀ e ∈ Wn χ m C (z.1 + δ), c e ≠ 0 → z.1 + δ' ≤ e.1 ∧ e.1 ≤ z.1 + δ' + LL - 1) {a : Cl} (ha : a ∈ A) (v v' : V) :
    cf χ st m δ' A a (cl χ st m z v) = cf χ st m δ A a (cl χ st m z v') := by
  classical
  let c' : ℤ × B → ℝ := fun e => if e ∈ Wn χ m C (z.1 + δ) then c e else 0
  have hc' : dv χ z = ∑ e ∈ Wn χ m C (z.1 + δ'), c' e • dv χ e := by
    rw [hc]
    have e1 : ∑ e ∈ Wn χ m C (z.1 + δ), c e • dv χ e = ∑ e ∈ Wn χ m C (z.1 + δ), c' e • dv χ e := Finset.sum_congr rfl fun e he => by simp only [c', if_pos he]
    rw [e1]
    refine Finset.sum_congr_of_eq_on_inter (fun e he hn => ?_) (fun e he hn => ?_) fun e _ _ => rfl
    · by_cases h : c e = 0
      · simp only [c', if_pos he, h, zero_smul]
      · exact absurd ((mem_Wn χ).2 ⟨((mem_Wn χ).1 he).1, hs e he h⟩) hn
    · simp only [c', if_neg hn, zero_smul]
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (z.1 + δ) ha
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
  rw [cf_eq hM χ hm hst hA p1 hz p2 p3 hc v']
  obtain ⟨a1, ha1, e1⟩ := vlift hM χ hst hA (z.1 + δ') ((hA.vec _).2 ⟨a0, p1, rfl⟩)
  obtain ⟨q1, q2, q3⟩ := (mem_Wn χ).1 ha1
  rw [e1, cf_eq hM χ hm hst hA q1 hz q2 q3 hc' v]
  by_cases h : a1 ∈ Wn χ m C (z.1 + δ)
  · obtain rfl := cl_win hM χ hst ha0 h e1
    simp only [c', if_pos h]
  · simp only [c', if_neg h]
    by_contra hn
    have h2 : a0 ∈ Wn χ m C (z.1 + δ') := (mem_Wn χ).2 ⟨p1, hs a0 ha0 fun e => hn e.symm⟩
    obtain rfl := cl_win hM χ hst h2 ha1 e1
    exact h ha0

include hM hst hm in
/-- the coefficients of `d_(dn z) = - d_z` -/
theorem cf_neg (hA : Fct χ st m C y f A) {z : ℤ × B} (hz : IsPl χ z) {δ : ℤ} {a : Cl} (ha : a ∈ A) (v v' : V) :
    cf χ st m δ A a (cl χ st m (dn χ st z) v) = -cf χ st m (δ - χ.order) A a (cl χ st m z v') := by
  have t : (dn χ st z).1 = z.1 - χ.order := rfl
  have t' : (dn χ st z).1 + δ = z.1 + (δ - χ.order) := by rw [t]; ring
  obtain ⟨c, hc⟩ := d_span hM χ hm hst hA.clu (z.1 + (δ - χ.order)) (dv χ z)
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (z.1 + (δ - χ.order)) ha
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
  rw [cf_eq hM χ hm hst hA p1 hz p2 p3 hc v', cf_eq hM χ hm hst hA p1 (dn_pl hM χ hst hz) (by omega) (by omega) (G := fun e => -c e) (by
    rw [dv_dn hM χ hst, t', hc, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => (neg_smul _ _).symm) v]

include hM hst hm in
/-- the facet `R^-1 A'`; `R^-1` is the map `VIII11M.Rm` -/
theorem fct_dn (hA' : Fct χ st m D y' f' A') : ∃ E w k, Fct χ st m E w k (Rm χ st '' A') ∧ (∀ b ∈ D, dn χ st b ∈ E ∧ w (dn χ st b) = -y' b) ∧ ∀ e ∈ E, up χ st e ∈ D := by
  obtain ⟨E, w, k, hE⟩ := fcs_ex hM χ hm hst (fcs_R hM χ hm hst (fct_mem χ hM hm hst hA'))
  refine ⟨E, w, k, hE, fun b hb => ?_, fun e he => ?_⟩
  · have h1 : cl χ st m (dn χ st b) (-y' b) ∈ Rm χ st '' A' := ⟨_, (hA'.vec _).2 ⟨b, hb, rfl⟩, Rm_cl hM χ hst b (y' b)⟩
    obtain ⟨e, he, h2⟩ := (hE.vec _).1 h1
    obtain ⟨j, h3, -⟩ := (cl_iff hM χ hst).1 h2
    have h4 : dn χ st b ∈ E := by
      have := hE.clu.1.sh e he (-j)
      rwa [h3, sh_sh' hM χ hst, neg_add_cancel, sh_zero'] at this
    refine ⟨h4, cl_inj hM χ (m := m) hst (a := dn χ st b) ?_⟩
    rw [h2, ← FIVEFLIPS.vtx_lift hM χ hst hE h4 j, ← h3]
  · obtain ⟨v, hv, h1⟩ := (hE.vec _).2 ⟨e, he, rfl⟩
    obtain ⟨b, hb, rfl⟩ := (hA'.vec v).1 hv
    rw [Rm_cl hM χ hst] at h1
    obtain ⟨j, h3, -⟩ := (cl_iff hM χ hst).1 h1
    rw [h3, sh_dn hM χ hst, up_dn hM χ hst]
    exact hA'.clu.1.sh b hb j

include hM hst hm in
theorem cf_rot (hA' : Fct χ st m D y' f' A') {z : ℤ × B} (hz : IsPl χ z) {δ : ℤ} {b : Cl} (hb : b ∈ A') (v v' : V) :
    cf χ st m δ (Rm χ st '' A') (Rm χ st b) (cl χ st m z v) = -cf χ st m (δ + χ.order) A' b (cl χ st m z v') := by
  obtain ⟨E, w, k, hE, hw, hu⟩ := fct_dn hM χ hm hst hA'
  obtain ⟨c, hc⟩ := d_span hM χ hm hst hA'.clu (z.1 + (δ + χ.order)) (dv χ z)
  obtain ⟨b0, hb0, rfl⟩ := vlift hM χ hst hA' (z.1 + (δ + χ.order)) hb
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 hb0
  have t : ∀ b : ℤ × B, (dn χ st b).1 = b.1 - χ.order := fun _ => rfl
  have t' : ∀ b : ℤ × B, (up χ st b).1 = b.1 + χ.order := fun _ => rfl
  rw [cf_eq hM χ hm hst hA' p1 hz p2 p3 hc v', Rm_cl hM χ hst, ← (hw b0 p1).2]
  have hc' : dv χ z = ∑ e ∈ Wn χ m E (z.1 + δ), (-c (up χ st e)) • dv χ e := by
    rw [hc]
    refine Finset.sum_nbij' (dn χ st) (up χ st) (fun e he => ?_) (fun e he => ?_) (fun e _ => up_dn hM χ hst e) (fun e _ => dn_up hM χ hst e) (fun e _ => ?_)
    · obtain ⟨q1, q2, q3⟩ := (mem_Wn χ).1 he
      exact (mem_Wn χ).2 ⟨(hw e q1).1, by rw [t]; omega, by rw [t]; omega⟩
    · obtain ⟨q1, q2, q3⟩ := (mem_Wn χ).1 he
      exact (mem_Wn χ).2 ⟨hu e q1, by rw [t']; omega, by rw [t']; omega⟩
    · rw [up_dn hM χ hst, dv_dn hM χ hst, smul_neg, neg_smul, neg_neg]
  rw [cf_eq hM χ hm hst hE (hw b0 p1).1 hz (by rw [t]; omega) (by rw [t]; omega) hc' v, up_dn hM χ hst]

include hM hst hm2 in
/-- **(1.2)** -/
theorem rot12 {A A' : Finset Cl} (h : LK χ st m A A') {a b : Cl} (ha : a ∈ A) (hb : b ∈ A') :
    gV χ st m (Rm χ st '' (A' : Set Cl)) (Rm χ st b) a = -hV χ st m A' b a ∧ hV χ st m A a (Rm χ st b) = -gV χ st m A a b := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hA'⟩ := fcs_ex hM χ hm hst h.2.1
  have hml := lk_ml1 hM χ hm hst hA hA' h.2.2
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hA'.clu C
  have h2 := two_h hM χ hm2
  have h3 := ord_pos hM χ
  constructor
  · obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
    unfold gV hV
    rw [cf_rot hM χ hm hst hA' (hA.clu.1.pl a0 ha0) hb _ (y a0)]
    congr 1
    refine cf_win hM χ hm hst hA' (hA.clu.1.pl a0 ha0) (c := fun e => K e a0) (by rw [add_zero]; exact hK a0 ha0) (fun e he hn => ?_) hb _ _
    have := K_rng hM χ hA'.clu.1 hml hK ha0 (by rwa [add_zero] at he) hn
    omega
  · obtain ⟨b0, hb0, rfl⟩ := (hA'.vec b).1 hb
    unfold gV hV
    rw [Rm_cl hM χ hst, cf_neg hM χ hm hst hA (hA'.clu.1.pl b0 hb0) ha _ (y' b0)]
    congr 1
    have hw : b0.1 + (1 - LL) = b0.1 - LL + 1 := by ring
    refine cf_win hM χ hm hst hA (hA'.clu.1.pl b0 hb0) (c := fun e => G e b0) (by rw [hw]; exact hG b0 hb0) (fun e he hn => ?_) ha _ _
    have := G_rng hM χ hA.clu.1 hml hA'.clu.1.pl hG hb0 (by rwa [hw] at he) hn
    omega

end Mat

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

theorem sg_not (s : Bool) : bsg (!s) = -bsg s := by cases s <;> simp [bsg]

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the new vertex `[q; ∑ c_e y_e - y_a]` of the change of a facet at the vertex `[a; y_a]`; `q` is the next or the previous complement and `g e` is `c_e` -/
noncomputable def nwv (χ : Bicolouring cs) (st : B → B) (m : ℕ) (y : ℤ × B → B →₀ ℝ) (a q : ℤ × B) (g : (ℤ × B) →₀ ℝ) : Set ((ℤ × B) × (B →₀ ℝ)) :=
  cl χ st m q ((g.sum fun e r => r • y e) - y a)

open Classical in
/-- the coefficient `c_v` for the vertex `v`: it is `c_e` if `v = [e; y_e]` for a lift `e` in the support, and `0` if there is no such lift -/
noncomputable def cfe (χ : Bicolouring cs) (st : B → B) (m : ℕ) (y : ℤ × B → B →₀ ℝ) (g : (ℤ × B) →₀ ℝ) (v : Set ((ℤ × B) × (B →₀ ℝ))) : ℝ :=
  ∑ e ∈ g.support, if cl χ st m e (y e) = v then g e else 0

end Defs

section Flips

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "gg" => (Bicolouring.prod χ false * Bicolouring.prod χ true)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
/-- the change of the second member of a linked pair, with the next complement if the row `b` of `H` is `≥ 0` and the previous one if it is `≤ 0` -/
theorem flipB_ex {A' : Finset Cl} {D : Set (ℤ × B)} {y' : ℤ × B → V} {f' : ℤ → W} (hB : Fct χ st m D y' f' (A' : Set Cl)) {b0 : ℤ × B} (hb0 : b0 ∈ D) (s : Bool) {q0 : ℤ × B} {c0 : ℝ} {g : (ℤ × B) →₀ ℝ}
    (hq : if s then FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m D b0) b0 q0 c0 g else FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m D b0) q0 b0 c0 g) :
    ∀ A, LK χ st m A A' → (∀ a ∈ A, 0 ≤ bsg s * hV χ st m (A' : Set Cl) (cl χ st m b0 (y' b0)) a) →
    nwv χ st m y' b0 q0 g ∉ A' ∧ LK χ st m A (insert (nwv χ st m y' b0 q0 g) (A'.erase (cl χ st m b0 (y' b0)))) ∧
      (∀ a ∈ A, gV χ st m (A : Set Cl) a (nwv χ st m y' b0 q0 g) = -gV χ st m (A : Set Cl) a (cl χ st m b0 (y' b0)) + ∑ e ∈ A'.erase (cl χ st m b0 (y' b0)), cfe χ st m y' g e * gV χ st m (A : Set Cl) a e) ∧
      ∀ A'', LK χ st m A A'' → A'' ≠ A' → A'.erase (cl χ st m b0 (y' b0)) ⊆ A'' → A'' = insert (nwv χ st m y' b0 q0 g) (A'.erase (cl χ st m b0 (y' b0))) := by
  classical
  have hm : 1 ≤ m := by omega
  have hsup : ∀ e ∈ g.support, e ∈ FIVEFLIPS.Rem χ st m D b0 := by
    cases s
    · rw [if_neg (by simp)] at hq; exact fun e he => (hq.sup e he).1
    · rw [if_pos rfl] at hq; exact fun e he => (hq.sup e he).1
  set b : Cl := cl χ st m b0 (y' b0) with hbdef
  let φ : ℤ × B → Cl := fun e => cl χ st m e (y' e)
  have hφ : ∀ e ∈ FIVEFLIPS.Rem χ st m D b0, φ e ∈ A'.erase b := fun e he => by
    refine Finset.mem_erase.2 ⟨fun h => he.2 ?_, Finset.mem_coe.1 ((hB.vec _).2 ⟨e, he.1, rfl⟩)⟩
    obtain ⟨k, h1, -⟩ := (cl_iff hM χ hst).1 h
    exact SL_symm hM χ hst ⟨k, h1⟩
  set q : Cl := nwv χ st m y' b0 q0 g with hqdef
  intro A h hs
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  obtain ⟨K, hK⟩ := K_ex hM χ hm hst hB.clu C
  obtain ⟨⟨E, ⟨hE1, hE2, hE3, hE4⟩, hEu⟩, -, -, hfl⟩ := (FIVEFLIPS.flip2 χ hM hm2 hst C y f _ D y' f' _ G K hA hB h.2.2 hG hK).2 b0 hb0
  obtain ⟨D₁, y₁, f₁, hE⟩ := fcs_ex hM χ hm hst hE1
  obtain ⟨G₁, hG₁⟩ := G_ex hM χ hm hst hA.clu D₁
  have hKs : ∀ a0 ∈ C, 0 ≤ b0.1 - a0.1 → b0.1 - a0.1 ≤ LL - 1 → 0 ≤ bsg s * K b0 a0 := fun a0 ha0 h0 h1 => by
    rw [← hV_eq hM χ hm hst hB hK hA.clu.1.pl ha0 ((mem_Wn χ).2 ⟨hb0, by omega, by omega⟩) (y a0)]
    exact hs _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨a0, ha0, rfl⟩))
  have hF : FIVEFLIPS.Flip χ st m C D D₁ y' y₁ G G₁ b0 q0 g := by
    have h1 := hfl D₁ y₁ f₁ E G₁ hE hE2 hE3 hE4 hG₁
    cases s
    · rw [if_neg (by simp)] at hq
      exact h1.2 (fun a0 ha0 h0 h1 => by have := hKs a0 ha0 h0 h1; simp only [bsg] at this; norm_num at this; exact this) q0 c0 g hq
    · rw [if_pos rfl] at hq
      exact h1.1 (fun a0 ha0 h0 h1 => by have := hKs a0 ha0 h0 h1; simp only [bsg] at this; norm_num at this; exact this) q0 c0 g hq
  have hq0 : q0 ∈ D₁ := by rw [hF.clu]; exact FIVEFLIPS.mem_add χ q0
  have eq : q = cl χ st m q0 (y₁ q0) := by rw [hF.new, hqdef]; rfl
  have eE : E = ((insert q (A'.erase b) : Finset Cl) : Set Cl) := by
    ext v
    rw [Finset.mem_coe, Finset.mem_insert]
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := (hE.vec v).1 hv
      have hx' := hx
      rw [hF.clu] at hx'
      rcases hx' with hx' | ⟨k, rfl⟩
      · right; rw [hF.old x hx']; exact hφ x hx'
      · left; rw [FIVEFLIPS.vtx_lift hM χ hst hE hq0 k, eq]
    · rintro (rfl | hv)
      · rw [eq]; exact (hE.vec _).2 ⟨q0, hq0, rfl⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hv
        exact hE4 ⟨h2, h1⟩
  have hn : q ∉ A' := fun h1 => by
    have h2 : insert q (A'.erase b) ⊆ A' := Finset.insert_subset h1 (Finset.erase_subset _ _)
    have h3 := Finset.eq_of_subset_of_card_le h2 (by rw [A_card hM χ hm hst hB, A_card hM χ hm hst (eE ▸ hE)])
    exact hE3 (by rw [eE, h3])
  refine ⟨hn, ⟨h.1, eE ▸ hE1, eE ▸ hE2⟩, fun a ha => ?_, fun A'' h1 h2 h3 => ?_⟩
  · obtain ⟨a0, ha0, rfl⟩ := (hA.vec a).1 ha
    have e1 : gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) q = G₁ (lif χ st m (q0.1 - LL + 1) a0) q0 := gV_lif hM χ hm hst hA hG₁ hE.clu.1.pl ha0 hq0 _
    have e2 : gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) b = G (lif χ st m (b0.1 - LL + 1) a0) b0 := gV_lif hM χ hm hst hA hG hB.clu.1.pl ha0 hb0 _
    rw [e1, hF.col a0 ha0, e2]
    congr 1
    have e3 : ∀ v ∈ A'.erase b, cfe χ st m y' g v * gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) v =
        ∑ e ∈ g.support, if φ e = v then g e * gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) (φ e) else 0 := fun v _ => by
      unfold cfe
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : φ e = v
      · rw [if_pos h, if_pos h, h]
      · rw [if_neg h, if_neg h, zero_mul]
    rw [Finset.sum_congr rfl e3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq, if_pos (hφ e (hsup e he)), gV_lif hM χ hm hst hA hG hB.clu.1.pl ha0 (hsup e he).1]
  · have := hEu (A'' : Set Cl) ⟨h1.2.1, h1.2.2, fun e => h2 (Finset.coe_injective e), fun v ⟨hv, hv'⟩ => Finset.mem_coe.2 (h3 (Finset.mem_erase.2 ⟨hv', hv⟩))⟩
    exact Finset.coe_injective (this.trans eE)

include hM hst hm2 in
/-- the change of the second member of a linked pair -/
theorem flipB {A' : Finset Cl} (hA'F : (A' : Set Cl) ∈ Fcs χ st m) {b : Cl} (hb : b ∈ A') (s : Bool) : ∃ (q : Cl) (c : Cl → ℝ), ∀ A, LK χ st m A A' → (∀ a ∈ A, 0 ≤ bsg s * hV χ st m (A' : Set Cl) b a) →
    q ∉ A' ∧ LK χ st m A (insert q (A'.erase b)) ∧ (∀ a ∈ A, gV χ st m (A : Set Cl) a q = -gV χ st m (A : Set Cl) a b + ∑ e ∈ A'.erase b, c e * gV χ st m (A : Set Cl) a e) ∧
      ∀ A'', LK χ st m A A'' → A'' ≠ A' → A'.erase b ⊆ A'' → A'' = insert q (A'.erase b) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst hA'F
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  obtain ⟨⟨b₁, c₁, g₁, hn⟩, ⟨b₂, c₂, g₂, hp⟩, -⟩ := FIVEFLIPS.flip1 χ hM hm2 hst D hB.clu b0 hb0
  cases s
  · exact ⟨_, _, flipB_ex hM χ hm2 hst hB hb0 false (q0 := b₂) (c0 := c₂) (g := g₂) (by rw [if_neg (by simp)]; exact hp)⟩
  · exact ⟨_, _, flipB_ex hM χ hm2 hst hB hb0 true (q0 := b₁) (c0 := c₁) (g := g₁) (by rw [if_pos rfl]; exact hn)⟩

include hM hst hm2 in
/-- a linked pair with `G ≥ 0` and `H ≥ 0` is `(A, A)` -/
theorem mono_eq {A A' : Finset Cl} (h : LK χ st m A A') (h1 : ∀ a ∈ A, ∀ b ∈ A', 0 ≤ gV χ st m (A : Set Cl) a b) (h2 : ∀ b ∈ A', ∀ a ∈ A, 0 ≤ hV χ st m (A' : Set Cl) b a) : A = A' := by
  classical
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  have hml := lk_ml1 hM χ hm hst hA hB h.2.2
  obtain ⟨G, hG⟩ := G_ex hM χ hm hst hA.clu D
  refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) (by rw [A_card hM χ hm hst hA, A_card hM χ hm hst hB])
  have gh := (GH_one hM χ hm2 hst h).1
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [gh a ha a ha, if_pos rfl]; exact one_ne_zero)
  have hg : 0 < gV χ st m (A : Set Cl) a b := lt_of_le_of_ne (h1 a ha b hb) fun e => hne (by rw [← e, zero_mul])
  have hh : hV χ st m (A' : Set Cl) b a ≠ 0 := fun e => hne (by rw [e, mul_zero])
  have h0 : ∀ a' ∈ A, a' ≠ a → gV χ st m (A : Set Cl) a' b = 0 := fun a' ha' hn => by
    have h3 := gh a' ha' a ha
    rw [if_neg hn] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun b' hb' => mul_nonneg (h1 a' ha' b' hb') (h2 b' hb' a ha)).1 h3 b hb
    exact (mul_eq_zero.1 h4).resolve_right hh
  obtain ⟨b0, hb0, rfl⟩ := (hB.vec b).1 hb
  obtain ⟨a0, ha0, rfl⟩ := vlift hM χ hst hA (b0.1 - LL + 1) ha
  obtain ⟨p1, p2, p3⟩ := (mem_Wn χ).1 ha0
  have hz := hG b0 hb0
  rw [Finset.sum_eq_single a0 (fun e he hn => by
    rw [← gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 he (y' b0), h0 _ (Finset.mem_coe.1 ((hA.vec _).2 ⟨e, ((mem_Wn χ).1 he).1, rfl⟩)) fun e1 => hn (cl_win hM χ hst he ha0 e1), zero_smul]) fun hn => absurd ha0 hn] at hz
  have hr : 0 < G a0 b0 := by rw [← gV_eq hM χ hm hst hA hG hB.clu.1.pl hb0 ha0 (y' b0)]; exact hg
  have pa := hA.clu.1.pl a0 p1
  have pb := hB.clu.1.pl b0 hb0
  have hl : lv χ b0 = G a0 b0 • lv χ a0 := gam_inj hM χ hm hst (by
    rw [← dl hM χ pb, hz, dl hM χ pa, map_smul, smul_sub])
  have hb1 : ∀ x : ℤ × B, bk χ x x = 1 := fun x => by rw [e1 hM χ rfl, if_pos rfl]
  have hr1 : G a0 b0 = 1 := by
    have h3 := hb1 b0
    have h4 := hb1 a0
    unfold bk at h3 h4
    rw [hz, hl, map_smul, map_smul, LinearMap.smul_apply, h4, smul_eq_mul, smul_eq_mul, mul_one] at h3
    nlinarith
  rw [hr1, one_smul] at hl
  have hb2 : bk χ a0 b0 = 1 := by unfold bk; rw [hl]; exact hb1 a0
  have hrg := G_rng hM χ hA.clu.1 hml hB.clu.1.pl hG hb0 ha0 hr.ne'
  have ht : a0.1 = b0.1 := by
    by_contra hn
    have := FIVEFLIPS.bk_np hM χ pa pb (by omega) (by omega)
    linarith
  have hab : a0 = b0 := by
    rw [e1 hM χ ht.symm] at hb2
    by_contra hn
    rw [if_neg hn] at hb2; exact zero_ne_one hb2
  obtain ⟨u, hu1, hu2, -⟩ := lk_pair hM χ hm hst hA hB h.2.2 p1 hb0 (by omega) (by omega)
  have : cl χ st m a0 (y a0) = cl χ st m b0 (y' b0) := by rw [hu1, hu2, hab]
  rw [this]; exact hb

/-- `R^-1 A'`; `R^-1` is the map `VIII11M.Rm` -/
noncomputable def RF (χ : Bicolouring cs) (st : B → B) (A : Finset Cl) : Finset Cl := A.image (Rm χ st)

theorem coe_RF (A : Finset Cl) : (RF χ st A : Set Cl) = Rm χ st '' (A : Set Cl) := by unfold RF; rw [Finset.coe_image]

include hM hst hm2 in
theorem lk_RF {A A' : Finset Cl} (hA : (A : Set Cl) ∈ Fcs χ st m) (hA' : (A' : Set Cl) ∈ Fcs χ st m) : LK χ st m (RF χ st A') A ↔ LK χ st m A A' := by
  have hm : 1 ≤ m := by omega
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨hA, hA', fun v hv v' hv' => ?_⟩
    have Vv := fcs_vtx χ hA hv
    have Vv' := fcs_vtx χ hA' hv'
    have h1 : LkV χ st m (Rm χ st v') v := h _ (by rw [coe_RF]; exact ⟨v', hv', rfl⟩) v hv
    have VR := vR hM χ hst Vv'
    have h2 := lk_S hM χ hm hst h1
    rw [S2_eq] at h2
    have h3 := lk_R hM χ hm hst h2
    rw [R_Ri hM χ hst (vS1 hM χ Vv)] at h3
    have h4 := lk_S hM χ hm hst h3
    rwa [S2_eq, S1_S1 χ Vv, S1_S1 χ VR, Ri_R hM χ hst Vv'] at h4
  · rintro ⟨-, -, h⟩
    refine ⟨by rw [coe_RF]; exact fcs_R hM χ hm hst hA', hA, fun v hv v' hv' => ?_⟩
    rw [coe_RF] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact lk_R hM χ hm hst (h v' hv' u hu)

include hM hst hm2 in
/-- each row of `G` has one sign -/
theorem gV_row {A A' : Finset Cl} (h : LK χ st m A A') : ∀ a ∈ A, (∀ b ∈ A', 0 ≤ gV χ st m (A : Set Cl) a b) ∨ ∀ b ∈ A', gV χ st m (A : Set Cl) a b ≤ 0 := by
  intro a ha
  have h' := (lk_RF hM χ hm2 hst h.1 h.2.1).2 h
  have key : ∀ b ∈ A', hV χ st m (A : Set Cl) a (Rm χ st b) = -gV χ st m (A : Set Cl) a b := fun b hb => (rot12 hM χ hm2 hst h ha hb).2
  rcases hV_row hM χ hm2 hst h' a ha with h1 | h1
  · exact Or.inr fun b hb => by have := h1 _ (Finset.mem_image_of_mem _ hb); rw [key b hb] at this; linarith
  · exact Or.inl fun b hb => by have := h1 _ (Finset.mem_image_of_mem _ hb); rw [key b hb] at this; linarith

include hM hst hm2 in
/-- a flip of the second member gives one of the first member, by the rotation -/
theorem flip_rot {A : Finset Cl} {a : Cl} (ha : a ∈ A) (s : Bool) {q : Cl} {c : Cl → ℝ} (hq : ∀ A₀, LK χ st m A₀ A → (∀ a₀ ∈ A₀, 0 ≤ bsg (!s) * hV χ st m (A : Set Cl) a a₀) →
    q ∉ A ∧ LK χ st m A₀ (insert q (A.erase a)) ∧ (∀ a₀ ∈ A₀, gV χ st m (A₀ : Set Cl) a₀ q = -gV χ st m (A₀ : Set Cl) a₀ a + ∑ e ∈ A.erase a, c e * gV χ st m (A₀ : Set Cl) a₀ e) ∧
      ∀ A'', LK χ st m A₀ A'' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert q (A.erase a)) :
    ∀ A', LK χ st m A A' → (∀ b ∈ A', 0 ≤ bsg s * gV χ st m (A : Set Cl) a b) →
    q ∉ A ∧ LK χ st m (insert q (A.erase a)) A' ∧ (∀ b ∈ A', hV χ st m (A' : Set Cl) b q = -hV χ st m (A' : Set Cl) b a + ∑ e ∈ A.erase a, c e * hV χ st m (A' : Set Cl) b e) ∧
      ∀ A'', LK χ st m A'' A' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert q (A.erase a) := by
  intro A' h hs
  have h' := (lk_RF hM χ hm2 hst h.1 h.2.1).2 h
  obtain ⟨h1, h2, h3, h4⟩ := hq (RF χ st A') h' fun x hx => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    rw [(rot12 hM χ hm2 hst h ha hb).2, sg_not, neg_mul_neg]; exact hs b hb
  have h5 := (lk_RF hM χ hm2 hst h2.2.1 h.2.1).1 h2
  refine ⟨h1, h5, fun b hb => ?_, fun A'' g1 g2 g3 => h4 A'' ((lk_RF hM χ hm2 hst g1.1 h.2.1).2 g1) g2 g3⟩
  have e := h3 _ (Finset.mem_image_of_mem _ hb)
  rw [coe_RF, (rot12 hM χ hm2 hst h5 (Finset.mem_insert_self _ _) hb).1, (rot12 hM χ hm2 hst h ha hb).1,
    Finset.sum_congr rfl fun x hx => by rw [(rot12 hM χ hm2 hst h (Finset.mem_of_mem_erase hx) hb).1]] at e
  simp only [mul_neg, Finset.sum_neg_distrib] at e
  linarith

include hM hst hm2 in
/-- the change of the first member of a linked pair -/
theorem flipA {A : Finset Cl} (hAF : (A : Set Cl) ∈ Fcs χ st m) {a : Cl} (ha : a ∈ A) (s : Bool) : ∃ (q : Cl) (c : Cl → ℝ), ∀ A', LK χ st m A A' → (∀ b ∈ A', 0 ≤ bsg s * gV χ st m (A : Set Cl) a b) →
    q ∉ A ∧ LK χ st m (insert q (A.erase a)) A' ∧ (∀ b ∈ A', hV χ st m (A' : Set Cl) b q = -hV χ st m (A' : Set Cl) b a + ∑ e ∈ A.erase a, c e * hV χ st m (A' : Set Cl) b e) ∧
      ∀ A'', LK χ st m A'' A' → A'' ≠ A → A.erase a ⊆ A'' → A'' = insert q (A.erase a) := by
  obtain ⟨q, c, hq⟩ := flipB hM χ hm2 hst hAF ha (!s)
  exact ⟨q, c, flip_rot hM χ hm2 hst ha s hq⟩

include hM hst hm2 in
/-- the change of the first member, with the previous complement if the row `a` of `G` is `≥ 0` and the next one if it is `≤ 0` (1.2) -/
theorem flipA_ex {A : Finset Cl} {C : Set (ℤ × B)} {y : ℤ × B → V} {f : ℤ → W} (hA : Fct χ st m C y f (A : Set Cl)) {a0 : ℤ × B} (ha0 : a0 ∈ C) (s : Bool) {q0 : ℤ × B} {c0 : ℝ} {g : (ℤ × B) →₀ ℝ}
    (hq : if s then FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a0) q0 a0 c0 g else FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m C a0) a0 q0 c0 g) :
    ∀ A', LK χ st m A A' → (∀ b ∈ A', 0 ≤ bsg s * gV χ st m (A : Set Cl) (cl χ st m a0 (y a0)) b) →
    nwv χ st m y a0 q0 g ∉ A ∧ LK χ st m (insert (nwv χ st m y a0 q0 g) (A.erase (cl χ st m a0 (y a0)))) A' ∧
      (∀ b ∈ A', hV χ st m (A' : Set Cl) b (nwv χ st m y a0 q0 g) = -hV χ st m (A' : Set Cl) b (cl χ st m a0 (y a0)) + ∑ e ∈ A.erase (cl χ st m a0 (y a0)), cfe χ st m y g e * hV χ st m (A' : Set Cl) b e) ∧
      ∀ A'', LK χ st m A'' A' → A'' ≠ A → A.erase (cl χ st m a0 (y a0)) ⊆ A'' → A'' = insert (nwv χ st m y a0 q0 g) (A.erase (cl χ st m a0 (y a0))) :=
  flip_rot hM χ hm2 hst (A := A) (a := cl χ st m a0 (y a0)) (Finset.mem_coe.1 ((hA.vec _).2 ⟨a0, ha0, rfl⟩)) s (flipB_ex hM χ hm2 hst hA ha0 (!s) (q0 := q0) (c0 := c0) (g := g) (by cases s <;> simpa using hq))

end Flips

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

/-- the usual topology of the real space with the basis `B` -/
@[instance_reducible]
noncomputable def vtop (B : Type) : TopologicalSpace (B →₀ ℝ) := TopologicalSpace.induced (fun v => (v : B → ℝ)) inferInstance

section Top

variable (B : Type)

attribute [local instance] vtop

/-- the coordinate map -/
noncomputable def toFun' : (B →₀ ℝ) →ₗ[ℝ] (B → ℝ) := Finsupp.lcoeFun

theorem vtop_grp : IsTopologicalAddGroup (B →₀ ℝ) := topologicalAddGroup_induced (toFun' B)

theorem vtop_smul : ContinuousSMul ℝ (B →₀ ℝ) := continuousSMul_induced (toFun' B)

theorem vtop_t2 : T2Space (B →₀ ℝ) := T2Space.of_injective_continuous (f := fun v : B →₀ ℝ => (v : B → ℝ)) DFunLike.coe_injective continuous_induced_dom

end Top

section Defs

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- `z = ∑ p_a r_1(a) + ∑ q_b r_2(b)` with `p, q ≥ 0`, `p` zero off `A` and `q` zero off `A'`, for a linked pair `(A, A')` of facets: `p` and `q` are the coordinates of the point `z` of `cone(A, A')` -/
def IsCrd (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) (p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) : Prop :=
  ∃ A A', LK χ st m A A' ∧ (∀ v, 0 ≤ p v) ∧ (∀ v, 0 ≤ q v) ∧ (∀ v, v ∉ A → p v = 0) ∧ (∀ v, v ∉ A' → q v = 0) ∧
    z = ∑ a ∈ A, p a • rv χ m false a + ∑ b ∈ A', q b • rv χ m true b

open Classical in
/-- **`ψ(z)`**, the first coordinate vector of `z` -/
noncomputable def psiV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
  if h : ∃ p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ), IsCrd χ st m z p.1 p.2 then h.choose.1 else 0

open Classical in
/-- **`φ(z)`**, the second coordinate vector of `z` -/
noncomputable def phiV (χ : Bicolouring cs) (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
  if h : ∃ p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ), IsCrd χ st m z p.1 p.2 then h.choose.2 else 0

end Defs

section Glob

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

attribute [local instance high] Finset.decidableDforallFinset

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder FUSSRED.Cop.linearOrder

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

open Classical in
/-- the sets of rays of the cones of the fan -/
noncomputable def Psi (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Finset (Finset (FUSSRED.Cop Bool Cl)) :=
  ((Fs χ st m ×ˢ Fs χ st m).filter fun p => LK χ st m p.1 p.2).biUnion fun p => (pr p.1 p.2).powerset

include hM hst hm2 in
theorem mem_Psi {c : Finset (FUSSRED.Cop Bool Cl)} : c ∈ Psi χ st m ↔ ∃ A A', LK χ st m A A' ∧ c ⊆ pr A A' := by
  have hm : 1 ≤ m := by omega
  unfold Psi
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Prod.exists]
  exact ⟨fun ⟨A, A', h, h1⟩ => ⟨A, A', h.2, h1⟩, fun ⟨A, A', h, h1⟩ => ⟨A, A', ⟨⟨(mem_Fs hM χ hm hst).2 h.1, (mem_Fs hM χ hm hst).2 h.2.1⟩, h⟩, h1⟩⟩

include hM hst hm2 in
theorem LK_card {A A' : Finset Cl} (h : LK χ st m A A') : A.card = Fintype.card B ∧ A'.card = Fintype.card B := by
  have hm : 1 ≤ m := by omega
  obtain ⟨C, y, f, hA⟩ := fcs_ex hM χ hm hst h.1
  obtain ⟨D, y', f', hB⟩ := fcs_ex hM χ hm hst h.2.1
  exact ⟨A_card hM χ hm hst hA, A_card hM χ hm hst hB⟩

include hM hst hm2 in
theorem fac_Psi {c : Finset (FUSSRED.Cop Bool Cl)} : c ∈ facets (Psi χ st m) ↔ ∃ A A', LK χ st m A A' ∧ c = pr A A' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨A, A', h3, h4⟩ := (mem_Psi hM χ hm2 hst).1 h1
    exact ⟨A, A', h3, h2 _ ((mem_Psi hM χ hm2 hst).2 ⟨A, A', h3, subset_rfl⟩) h4⟩
  · rintro ⟨A, A', h, rfl⟩
    refine Finset.mem_filter.2 ⟨(mem_Psi hM χ hm2 hst).2 ⟨A, A', h, subset_rfl⟩, fun t ht hs => ?_⟩
    obtain ⟨E, E', h3, h4⟩ := (mem_Psi hM χ hm2 hst).1 ht
    have c1 := LK_card hM χ hm2 hst h
    have c2 := LK_card hM χ hm2 hst h3
    have := Finset.eq_of_subset_of_card_le (hs.trans h4) (by rw [card_pr, card_pr, c1.1, c1.2, c2.1, c2.2])
    exact Finset.Subset.antisymm hs (this ▸ h4)

include hM hst hm2 in
theorem fan_Psi : F75.IsCompleteFan (⊤ : Submodule ℝ (V × V)) (rj (rv χ m false) (rv χ m true)) (Psi χ st m) := by
  classical
  have hm : 1 ≤ m := by omega
  have hω := VIII11J.om_fw (cs := cs)
  have hst' : ∀ i, ρ cs (F16.longest cs Set.univ) (simpleRoot i) = -simpleRoot (st i) := by rw [VIII11J.lon_Fw hM χ]; exact hst
  obtain ⟨vt, hV⟩ := FUSSFAN.mdl_ex cs hM χ (m := m) hm
  obtain ⟨hcert⟩ := FUSSFAN.cert cs χ hM hV hm2
  have hF := F76.CertSound.fanCertSound_core F78.FanPlug.fanCert_plug.1 F78.FanPlug.fanCert_plug.2.1 F78.FanPlug.fanCert_plug.2.2 _ _ _ _ _ hcert
  let θ : FUSSRED.Cop Bool Cl → FUSSRED.Cop Bool (FUSS.FussVtx B) := fun j => ⟨j.cp, VIII11C.Ps cs χ vt j.vx⟩
  have co : ∀ A A', LK χ st m A A' → ∃ A0 A0', FUSSFAN.Pr cs χ m vt A0 A0' ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt (A : Set Cl) A0 ∧ VIII11C.Co cs χ (VIII11J.om M) st m vt (A' : Set Cl) A0' := fun A A' h => by
    obtain ⟨C, D, h1⟩ := (VIII11J.lkp_iff hM χ hst hm (A : Set Cl) (A' : Set Cl)).2 h
    exact VIII11C.lkp_pr cs χ hM hω hst' hm2 hV h1
  have isV : ∀ c ∈ Psi χ st m, ∀ j ∈ c, VIII11C.IsV cs χ (VIII11J.om M) st m j.vx := fun c hc j hj => by
    obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    obtain ⟨A0, A0', -, k1, k2⟩ := co A A' h
    rcases mem_pr.1 (h1 hj) with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact k1.1 _ h2
    · exact k2.1 _ h2
  refine relabel hF θ ?_ (fun c hc c' hs => ?_) (fun c hc => ?_) (fun d hd => ?_) (fun c hc c' hc' a ha a' ha' e => ?_) (fun c hc a ha => ?_)
  · obtain ⟨d, hd, -⟩ := hF.2.2.2.2 0 trivial
    obtain ⟨A0, A0', hP, -⟩ := (FUSSFAN.mem_Xi cs χ).1 hd
    obtain ⟨C, D, A, A', h1, -, -⟩ := VIII11C.pr_lkp cs χ hM hω hst' hm2 hV hP
    have h2 := (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h1⟩
    obtain ⟨C1, y1, f1, g1⟩ := fcs_ex hM χ hm hst h2.1
    obtain ⟨C2, y2, f2, g2⟩ := fcs_ex hM χ hm hst h2.2.1
    have n1 := A_fin hM χ hst g1
    have n2 := A_fin hM χ hst g2
    exact (mem_Psi hM χ hm2 hst).2 ⟨n1.toFinset, n2.toFinset, by unfold LK; rw [n1.coe_toFinset, n2.coe_toFinset]; exact h2, Finset.empty_subset _⟩
  · obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    exact (mem_Psi hM χ hm2 hst).2 ⟨A, A', h, hs.trans h1⟩
  · obtain ⟨A, A', h, h1⟩ := (mem_Psi hM χ hm2 hst).1 hc
    obtain ⟨A0, A0', hP, k1, k2⟩ := co A A' h
    refine (FUSSFAN.mem_Xi cs χ).2 ⟨A0, A0', hP, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    rw [FUSSFAN.mem_cc]
    rcases mem_pr.1 (h1 hj) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl ⟨h2, (k1.2 _).2 ⟨_, h3, rfl⟩⟩
    · exact Or.inr ⟨h2, (k2.2 _).2 ⟨_, h3, rfl⟩⟩
  · obtain ⟨A0, A0', hP, hs⟩ := (FUSSFAN.mem_Xi cs χ).1 hd
    obtain ⟨C, D, A, A', h1, k1, k2⟩ := VIII11C.pr_lkp cs χ hM hω hst' hm2 hV hP
    have h2 := (VIII11J.lkp_iff hM χ hst hm A A').1 ⟨C, D, h1⟩
    obtain ⟨C1, y1, f1, g1⟩ := fcs_ex hM χ hm hst h2.1
    obtain ⟨C2, y2, f2, g2⟩ := fcs_ex hM χ hm hst h2.2.1
    have n1 := A_fin hM χ hst g1
    have n2 := A_fin hM χ hst g2
    refine ⟨(pr n1.toFinset n2.toFinset).filter fun j => θ j ∈ d, (mem_Psi hM χ hm2 hst).2 ⟨n1.toFinset, n2.toFinset, by unfold LK; rw [n1.coe_toFinset, n2.coe_toFinset]; exact h2, Finset.filter_subset _ _⟩, ?_⟩
    ext i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact (Finset.mem_filter.1 hj).2
    · intro hi
      obtain ⟨b, w⟩ := i
      rcases (FUSSFAN.mem_cc).1 (hs hi) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · obtain ⟨v, hv, rfl⟩ := (k1.2 _).1 h4
        exact ⟨⟨b, v⟩, Finset.mem_filter.2 ⟨mem_pr.2 (Or.inl ⟨h3, n1.mem_toFinset.2 hv⟩), hi⟩, rfl⟩
      · obtain ⟨v, hv, rfl⟩ := (k2.2 _).1 h4
        exact ⟨⟨b, v⟩, Finset.mem_filter.2 ⟨mem_pr.2 (Or.inr ⟨h3, n2.mem_toFinset.2 hv⟩), hi⟩, rfl⟩
  · obtain ⟨b, v⟩ := a
    obtain ⟨b', v'⟩ := a'
    have e1 : b = b' := congrArg FUSSRED.Cop.cp e
    have e2 : VIII11C.Ps cs χ vt v = VIII11C.Ps cs χ vt v' := congrArg FUSSRED.Cop.vx e
    have e3 : v = v' := VIII11C.Ps_inj cs χ hM hω hst' hV (isV c hc _ ha) (isV c' hc' _ ha') e2
    rw [e1, e3]
  · obtain ⟨b, v⟩ := a
    have h1 := VIII11C.rv_Ps cs χ hM hω hst' hV (isV c hc _ ha) b
    rw [VIII11J.rv_rv χ b v] at h1
    show (if b then rv χ m true v else rv χ m false v) = _
    cases b
    · exact h1
    · exact h1

include hM hst hm2 in
/-- the coordinates of the points of the fan: they exist, are unique and are continuous, and two pairs at `z` are joined at `z` -/
theorem crd_all : (∀ i, Continuous fun z => psiV χ st m z i) ∧ (∀ i, Continuous fun z => phiV χ st m z i) ∧
      (∀ z, ∃ A B, LK χ st m A B ∧ (∀ i, 0 ≤ psiV χ st m z i) ∧ (∀ i, 0 ≤ phiV χ st m z i) ∧ (∀ i, i ∉ A → psiV χ st m z i = 0) ∧ (∀ i, i ∉ B → phiV χ st m z i = 0) ∧
        z = ∑ a ∈ A, psiV χ st m z a • rv χ m false a + ∑ b ∈ B, phiV χ st m z b • rv χ m true b) ∧
      (∀ {A B}, LK χ st m A B → ∀ (p q : Cl → ℝ), (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, i ∉ A → p i = 0) → (∀ i, i ∉ B → q i = 0) →
        ∀ z, z = ∑ a ∈ A, p a • rv χ m false a + ∑ b ∈ B, q b • rv χ m true b → psiV χ st m z = p ∧ phiV χ st m z = q) ∧
      ∀ z, ∀ {A B A' B'}, LK χ st m A B → (∀ i, i ∉ A → psiV χ st m z i = 0) → (∀ i, i ∉ B → phiV χ st m z i = 0) → LK χ st m A' B' → (∀ i, i ∉ A' → psiV χ st m z i = 0) → (∀ i, i ∉ B' → phiV χ st m z i = 0) →
        Relation.ReflTransGen (fun P Q : Finset Cl × Finset Cl => (LK χ st m P.1 P.2 ∧ (∀ i, i ∉ P.1 → psiV χ st m z i = 0) ∧ ∀ i, i ∉ P.2 → phiV χ st m z i = 0) ∧
          (LK χ st m Q.1 Q.2 ∧ (∀ i, i ∉ Q.1 → psiV χ st m z i = 0) ∧ ∀ i, i ∉ Q.2 → phiV χ st m z i = 0) ∧
          ((P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card) ∨ (P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))) (A, B) (A', B') := by
  obtain ⟨psi, phi, h1, h2, h3, h4, h5⟩ := glob (E := V × V) (lk := LK χ st m) (n := Fintype.card B) (fun h => LK_card hM χ hm2 hst h) (fun c => fac_Psi hM χ hm2 hst) (fan_Psi hM χ hm2 hst)
  have e : ∀ z, psiV χ st m z = psi z ∧ phiV χ st m z = phi z := fun z => by
    have hex : ∃ p : (Cl → ℝ) × (Cl → ℝ), IsCrd χ st m z p.1 p.2 := by
      obtain ⟨A, B', h, g1, g2, g3, g4, g5⟩ := h3 z
      exact ⟨(psi z, phi z), A, B', h, g1, g2, g3, g4, g5⟩
    obtain ⟨A, B', h, g1, g2, g3, g4, g5⟩ := hex.choose_spec
    have := h4 h _ _ g1 g2 g3 g4 z g5
    unfold psiV phiV
    rw [dif_pos hex, dif_pos hex]
    exact ⟨this.1.symm, this.2.symm⟩
  have e1 : psiV χ st m = psi := funext fun z => (e z).1
  have e2 : phiV χ st m = phi := funext fun z => (e z).2
  rw [e1, e2]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- the model of the linked pairs of the facets of `CPF^(m)(W)` -/
noncomputable def MP : PM Cl (V × V) where
  F := Fs χ st m
  n := Fintype.card B
  lk := LK χ st m
  r1 := rv χ m false
  r2 := rv χ m true
  g A := gV χ st m (A : Set Cl)
  h A := hV χ st m (A : Set Cl)
  psi := psiV χ st m
  phi := phiV χ st m
  lkF h := ⟨(mem_Fs hM χ (by omega) hst).2 h.1, (mem_Fs hM χ (by omega) hst).2 h.2.1⟩
  cd h := by obtain ⟨C, y, f, hA⟩ := fct_of hM χ (by omega) hst h; exact A_card hM χ (by omega) hst hA
  self h := by
    have h' := (mem_Fs hM χ (by omega) hst).1 h
    obtain ⟨C, y, f, hA⟩ := fct_of hM χ (by omega) hst h
    exact ⟨h', h', lk_self hM χ (by omega) hst hA⟩
  gs h a ha b hb := cf_self hM χ (by omega) hst ((mem_Fs hM χ (by omega) hst).1 h) (by have := L_pos hM χ (m := m); omega) (by omega) a ha b hb
  hs h a ha b hb := cf_self hM χ (by omega) hst ((mem_Fs hM χ (by omega) hst).1 h) le_rfl (by have := L_pos hM χ (m := m); omega) a ha b hb
  GH h := (GH_one hM χ hm2 hst h).1
  HG h := (GH_one hM χ hm2 hst h).2
  rg h := gV_row hM χ hm2 hst h
  rh h := hV_row hM χ hm2 hst h
  mono h := mono_eq hM χ hm2 hst h
  flA h a ha s := flipA hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 h) ha s
  flB h b hb s := flipB hM χ hm2 hst ((mem_Fs hM χ (by omega) hst).1 h) hb s
  cov := (crd_all hM χ hm2 hst).2.2.1
  uni := (crd_all hM χ hm2 hst).2.2.2.1
  gal := (crd_all hM χ hm2 hst).2.2.2.2

end Glob

end FLATCHARTS

namespace FLATCHARTS

open F1 F16 FUSSPL VIII11M

set_option linter.unusedSectionVars false

set_option linter.unusedVariables false

set_option linter.unusedFintypeInType false

/-- the set of all faces of the cones in `S` -/
def FanOf {E : Type} [AddCommGroup E] [Module ℝ E] (S : Set (Set E)) : Set (Set E) := {F | ∃ T ∈ S, IsFaceOf F T}

section Stmt1

variable {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- the cone `G^(A,A')(ℝ_≥0^A')` in `ℝ^A` -/
def CG (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Set (A → ℝ) :=
  {q | ∃ p : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, (∀ b ∈ A', 0 ≤ p b) ∧ ∀ a : A, q a = ∑ b ∈ A', gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * p b}

/-- the cone `H^(A,A')(ℝ_≥0^A)` in `ℝ^A'` -/
def CH (χ : Bicolouring cs) (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) : Set (A' → ℝ) :=
  {q | ∃ p : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ, (∀ a ∈ A, 0 ≤ p a) ∧ ∀ b : A', q b = ∑ a ∈ A, hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a * p a}

open Classical in
/-- **Lemma 1.1**, the local fans, with the matrices `G`, `H` -/
def FLAT1 (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) : Prop :=
  (∀ A ∈ Fcs χ st m, A.Finite ∧ A.ncard = Fintype.card B) ∧
  (∀ C y f A D y' f' A' G K, Fct χ st m C y f A → Fct χ st m D y' f' A' → Linked χ st m A A' → IsG χ m C D G → IsK χ m C D K → ∀ a ∈ C, ∀ b ∈ D, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ Lp χ m - 1 →
    gV χ st m A (cl χ st m a (y a)) (cl χ st m b (y' b)) = G a b ∧ hV χ st m A' (cl χ st m b (y' b)) (cl χ st m a (y a)) = K b a) ∧
  (∀ A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), LK χ st m A A' →
    (∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ A', gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b * hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a' = if a = a' then 1 else 0) ∧
    ∀ b ∈ A', ∀ b' ∈ A', ∑ a ∈ A, hV χ st m (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) b a * gV χ st m (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) a b' = if b = b' then 1 else 0) ∧
  (∀ A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
    VIII11J.IsCSFan (FanOf {T | ∃ A', LK χ st m A A' ∧ T = CG χ st m A A'}) ∧ VIII11J.maxC (FanOf {T | ∃ A', LK χ st m A A' ∧ T = CG χ st m A A'}) = {T | ∃ A', LK χ st m A A' ∧ T = CG χ st m A A'} ∧
      (∀ A', LK χ st m A A' → IsSimp (CG χ st m A A') (Fintype.card B)) ∧ ∀ A' A'', LK χ st m A A' → LK χ st m A A'' → CG χ st m A A' = CG χ st m A A'' → A' = A'') ∧
  ∀ A' : Finset (Set ((ℤ × B) × (B →₀ ℝ))), (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ∈ Fcs χ st m →
    VIII11J.IsCSFan (FanOf {T | ∃ A, LK χ st m A A' ∧ T = CH χ st m A A'}) ∧ VIII11J.maxC (FanOf {T | ∃ A, LK χ st m A A' ∧ T = CH χ st m A A'}) = {T | ∃ A, LK χ st m A A' ∧ T = CH χ st m A A'} ∧
      (∀ A, LK χ st m A A' → IsSimp (CH χ st m A A') (Fintype.card B)) ∧ ∀ A A'', LK χ st m A A' → LK χ st m A'' A' → CH χ st m A A' = CH χ st m A'' A' → A = A''

end Stmt1

/-- the local fan of the model as a set of cones -/
theorem PM.local_cs {X E : Type} [LinearOrder X] [AddCommGroup E] [Module ℝ E] (P : PM X E) {A : Finset X} (hA : A ∈ P.F) :
    VIII11J.IsCSFan (FanOf {T | ∃ A', P.lk A A' ∧ T = F75.coneOf (P.rA A) A'}) ∧ VIII11J.maxC (FanOf {T | ∃ A', P.lk A A' ∧ T = F75.coneOf (P.rA A) A'}) = {T | ∃ A', P.lk A A' ∧ T = F75.coneOf (P.rA A) A'} ∧
      (∀ A', P.lk A A' → IsSimp (F75.coneOf (P.rA A) A') P.n) ∧ ∀ A' A'', P.lk A A' → P.lk A A'' → F75.coneOf (P.rA A) A' = F75.coneOf (P.rA A) A'' → A' = A'' := by
  have hF := PM.local_fan hA
  have e : FanOf {T | ∃ A', P.lk A A' ∧ T = F75.coneOf (P.rA A) A'} = VIII11J.pts (P.rA A) (P.FA A) := by
    ext σ; constructor
    · rintro ⟨_, ⟨A', h, rfl⟩, h1⟩
      obtain ⟨c', h2, rfl⟩ := (VIII11J.face_iff hF (fmem (PM.fac_FA.2 h)) σ).1 h1
      exact ⟨c', VIII11J.down hF (fmem (PM.fac_FA.2 h)) h2, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨A', h, h1⟩ := PM.mem_FA.1 hc
      exact ⟨_, ⟨A', h, rfl⟩, (VIII11J.face_iff hF (fmem (PM.fac_FA.2 h)) _).2 ⟨c, h1, rfl⟩⟩
  rw [e]
  refine ⟨VIII11J.csfan hF, ?_, fun A' h => (VIII11J.simp_iff hF (fmem (PM.fac_FA.2 h)) _).2 (P.cd (P.lkF h).2), fun A' A'' h h' h1 => (VIII11J.eq_iff hF (fmem (PM.fac_FA.2 h)) (fmem (PM.fac_FA.2 h'))).1 h1⟩
  ext σ
  rw [VIII11J.max_iff hF σ]
  exact exists_congr fun c => and_congr_left fun _ => PM.fac_FA

section Prf1

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

variable (hM : IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "V" => (B →₀ ℝ)

local notation "LL" => Lp χ m

local notation "Cl" => Set ((ℤ × B) × (B →₀ ℝ))

attribute [local instance] clo vtop vtop_grp vtop_smul vtop_t2

attribute [local instance high] cdec

variable (hst : ∀ i, ρ cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))

include hM hst hm2 in
theorem flat1 : FLAT1 cs χ st m := by
  have hm : 1 ≤ m := by omega
  have cg : ∀ A A' : Finset Cl, CG χ st m A A' = F75.coneOf ((MP hM χ hm2 hst).rA A) A' := fun A A' => by
    ext q
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [funext_iff]
    refine forall_congr' fun a => ?_
    rw [Finset.sum_apply]
    refine Eq.congr_right (Finset.sum_congr rfl fun b _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  have ch : ∀ A A' : Finset Cl, CH χ st m A A' = F75.coneOf ((MP hM χ hm2 hst).dual.rA A') A := fun A A' => by
    ext q
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [funext_iff]
    refine forall_congr' fun a => ?_
    rw [Finset.sum_apply]
    refine Eq.congr_right (Finset.sum_congr rfl fun b _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  refine ⟨fun A hA => ?_, fun C y f A D y' f' A' G K hA hA' h hG hK a ha b hb h0 h1 => ⟨?_, ?_⟩, fun A A' h => ?_, fun A hA => ?_, fun A' hA => ?_⟩
  · obtain ⟨C, y, f, h⟩ := fcs_ex hM χ hm hst hA
    have h1 := A_fin hM χ hst h
    refine ⟨h1, ?_⟩
    rw [Set.ncard_eq_toFinset_card _ h1]
    exact A_card hM χ hm hst (C := C) (y := y) (f := f) (by rw [h1.coe_toFinset]; exact h)
  · exact gV_eq hM χ hm hst hA hG hA'.clu.1.pl hb ((mem_Wn χ).2 ⟨ha, by omega, by omega⟩) _
  · exact hV_eq hM χ hm hst hA' hK hA.clu.1.pl ha ((mem_Wn χ).2 ⟨hb, by omega, by omega⟩) _
  · obtain ⟨h1, h2⟩ := GH_one hM χ hm2 hst h
    exact ⟨fun a ha a' ha' => by convert h1 a ha a' ha', fun a ha a' ha' => by convert h2 a ha a' ha'⟩
  · have := (MP hM χ hm2 hst).local_cs ((mem_Fs hM χ hm hst).2 hA)
    simp only [cg]; exact this
  · have := (MP hM χ hm2 hst).dual.local_cs (A := A') ((mem_Fs hM χ hm hst).2 hA)
    simp only [ch]
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩

end Prf1

end FLATCHARTS
