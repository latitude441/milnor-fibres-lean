/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MilnorTools.ColOmOther
public import Library.MilnorTools.RankMapField
public import Library.MilnorTools.ConjZp
public import Library.MilnorTools.SignFan
public import Library.MilnorTools.FrameDisjoint

@[expose] public section

/-!
# The signed count of the faces that a rotation times a group element keeps

HAND PROOF. The statement `Count` for a real subspace `Y`: the sum of `(-1)^(number of orbits)` over the faces over `Y` that `T = R^k w` keeps is `(-(mh+1))^d`, where `2d` is the real dimension of the eigenspace of `T` over `Y`.
(1) A change of the exponent. There is a number `u`, prime to the order of the action, such that `uk` has the form `hk' = lL + A`, `rA = L`, with `L = mh + 2` (`exists_multM`). Each of `T` and `T^u` is a power of the other on the vertices, so they keep the same faces and have the same orbits (`fix_congr`, `orb_pow`). The dimension of the eigenspace does not change for such a power.
(2) Faces as sets of places. A face is given by a set `C` of pairwise compatible places in a window of `L` times and a group element `g`. The set `C` is compatible if and only if the ordered product of its reflections lies below the Coxeter element and has length `|C|` (`cm_iff`). The map `T` moves the places by `A` times, modulo `L`. It keeps the face if and only if it keeps `C` and the element `g⁻¹ w g` times an explicit element lies in the stabilizer of the weights of `C` (`fixed_iff`).
(3) A stable set `C` is determined by its places in the first `A` times, and any set of reflections there that is stable under a power of the Coxeter element occurs (`CX`). The orbits of `T` on the face are the orbits of this power on the first sector (`orbit_count`). Counting the group elements `g` by cosets of the stabilizer gives the sum over the first sectors (`sum_sectors`).
(4) The theorem on sector sums for noncrossing products evaluates this sum as a power of `1 - L` (`count_all`), and the exponent is the dimension of the eigenspace (`finrank_eigS`, `eig_inv`). This is the count on the whole space (`fullcount`).
(5) From the whole space to a flat (`count_flat`). Among the elements `p` that fix the flat pointwise take one for which the eigenspace of `wp` is smallest. If a solution for `wp` were not over the flat, one more reflection would make the space smaller (`drop_step`, `exists_p`). So all solutions for `wp` are over the flat. The sum of the rays of a face that `R^k wp` keeps is such a solution. An element that fixes the flat fixes this sum, and in a complete simplicial fan the sum of the rays determines the face (`fanP`; the cases `m = 1` and `m ≥ 2` use two different fans). So the face is over the flat. There `wp` and `w` agree, and the two counts are the same.

FIDELITY. This is a support file. It states no printed result of the paper. The group is irreducible and `m ≥ 1`. In the count over a flat no condition that `w` keeps the flat is needed.
-/

namespace N3Mixed

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

attribute [local instance] FUSS.FussVtx.linearOrder

variable {B W : Type} [Group W] {M : CoxeterMatrix B}

/-- The flat of a set `E` of group elements: the points that each element of `E` fixes. -/
noncomputable def flatOf (cs : CoxeterSystem M W) (E : Set W) : Submodule ℝ (B →₀ ℝ) :=
  ⨅ q ∈ E, LinearMap.ker (F16.CoxeterSystem.geometricRepresentation cs q - 1)

open Classical in
/-- The number of orbits of `g` on a finite set that `g` keeps. -/
noncomputable def orbN {X : Type} (g : X → X) (t : Finset X) : ℕ :=
  (t.image fun v => (Finset.range t.card).image fun i => g^[i] v).card

open Classical in
/-- The mixed count over the space `Y` for the map `R^k w`. -/
def Count [Fintype B] [Finite W] (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) (w : W) (k : ℕ) : Prop :=
  ∑ t ∈ (cpfmOn cs χ m Y).filter (fun t => t.image (rotT χ m (k, w)) = t), (-1 : ℤ) ^ orbN (rotT χ m (k, w)) t =
    (-((m : ℤ) * (χ.order : ℤ) + 1)) ^ (Module.finrank ℝ (eigS χ m Y {(k, w)}) / 2)

/-- The count on the whole space. -/
def FULLCOUNT : Prop :=
  ∀ (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W), IsIrreducible M →
    ∀ (χ : Bicolouring cs) (m : ℕ), 1 ≤ m → ∀ (w : W) (k : ℕ), Count cs χ m ⊤ w k

end N3Mixed

namespace N3Mixed

open Finset F1 F16 F48 RT Conj86

open scoped Classical

section Orbits

variable {X Y : Type} {g : X → X} {t : Finset X}

theorem it_mem (h : t.image g = t) (n : ℕ) {v : X} (hv : v ∈ t) : g^[n] v ∈ t := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply', ← h]; exact mem_image_of_mem _ ih

theorem g_inj (h : t.image g = t) : Set.InjOn g t := card_image_iff.1 (by rw [h])

theorem exists_per (h : t.image g = t) {v : X} (hv : v ∈ t) : ∃ p, 0 < p ∧ p ≤ t.card ∧ g^[p] v = v := by
  have hinj : ∀ n, ∀ a ∈ t, ∀ b ∈ t, g^[n] a = g^[n] b → a = b := by
    intro n
    induction n with
    | zero => intro a _ b _ h; exact h
    | succ n ih =>
      intro a ha b hb hab
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hab
      exact ih a ha b hb (g_inj h (it_mem h n ha) (it_mem h n hb) hab)
  obtain ⟨i, hi, j, hj, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := range (t.card + 1)) (t := t)
    (by rw [card_range]; omega) (f := fun i => g^[i] v) (fun i _ => it_mem h i hv)
  rw [mem_range] at hi hj
  have key : ∀ i j, i < j → j < t.card + 1 → g^[i] v = g^[j] v → ∃ p, 0 < p ∧ p ≤ t.card ∧ g^[p] v = v := by
    intro i j hij hj he
    refine ⟨j - i, by omega, by omega, ?_⟩
    refine hinj i _ (it_mem h _ hv) _ hv ?_
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact he.symm
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 hj he
  · exact key j i h1 hi he.symm

theorem reach_lt (h : t.image g = t) {v : X} (hv : v ∈ t) (n : ℕ) : ∃ i < t.card, g^[i] v = g^[n] v := by
  obtain ⟨p, h0, h1, h2⟩ := exists_per h hv
  refine ⟨n % p, (Nat.mod_lt _ h0).trans_le h1, ?_⟩
  exact Function.IsPeriodicPt.iterate_mod_apply (show Function.IsPeriodicPt g p v from h2) n

theorem reach_symm (h : t.image g = t) {v v' : X} (hv : v ∈ t) (hr : ∃ n, g^[n] v = v') : ∃ n, g^[n] v' = v := by
  obtain ⟨n, rfl⟩ := hr
  obtain ⟨p, h0, h1, h2⟩ := exists_per h hv
  refine ⟨p * n - n, ?_⟩
  have h3 : n ≤ p * n := Nat.le_mul_of_pos_left n h0
  rw [← Function.iterate_add_apply, show p * n - n + n = p * n by omega, mul_comm]
  have : Function.IsPeriodicPt g p v := h2
  exact this.const_mul n

theorem reach_trans {a b c : X} (h1 : ∃ n, g^[n] a = b) (h2 : ∃ n, g^[n] b = c) : ∃ n, g^[n] a = c := by
  obtain ⟨n, rfl⟩ := h1; obtain ⟨k, rfl⟩ := h2
  exact ⟨k + n, by rw [Function.iterate_add_apply]⟩

theorem orb_set (h : t.image g = t) {v : X} (hv : v ∈ t) (y : X) : (y ∈ (range t.card).image fun i => g^[i] v) ↔ ∃ n, g^[n] v = y := by
  rw [mem_image]
  constructor
  · rintro ⟨i, _, h⟩; exact ⟨i, h⟩
  · rintro ⟨n, rfl⟩; obtain ⟨i, hi, h2⟩ := reach_lt h hv n; exact ⟨i, mem_range.2 hi, h2⟩

/-- the number of orbits is the number of values of a complete invariant -/
theorem orbN_inv (h : t.image g = t) (I : X → Y) (h1 : ∀ v ∈ t, I (g v) = I v)
    (h2 : ∀ v ∈ t, ∀ v' ∈ t, I v = I v' → ∃ n, g^[n] v = v') : orbN g t = (t.image I).card := by
  have h3 : ∀ n, ∀ v ∈ t, I (g^[n] v) = I v := by
    intro n v hv
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h1 _ (it_mem h n hv), ih]
  unfold orbN
  apply RT.card_image_congr
  intro a ha b hb
  constructor
  · intro he
    have : b ∈ (range t.card).image fun i => g^[i] a := by rw [he]; exact (orb_set h hb b).2 ⟨0, rfl⟩
    obtain ⟨n, hn⟩ := (orb_set h ha b).1 this
    rw [← hn, h3 n a ha]
  · intro he
    ext y
    rw [orb_set h ha, orb_set h hb]
    have h4 := h2 a ha b hb he
    exact ⟨reach_trans (reach_symm h ha h4), reach_trans h4⟩

/-- the number of orbits is the number of classes of the relation "one is a power of the other" -/
theorem orbN_congr {g' : X → X} (h : t.image g = t) (h' : t.image g' = t)
    (he : ∀ v ∈ t, ∀ y, (∃ n, g^[n] v = y) ↔ ∃ n, g'^[n] v = y) : orbN g t = orbN g' t := by
  unfold orbN
  congr 1
  apply image_congr
  intro v hv
  dsimp only
  ext y
  rw [orb_set h hv, orb_set h' hv, he v hv]

theorem orbN_img {T : Y → Y} {φ : X → Y} (h : t.image g = t) (hφ : Set.InjOn φ t) (hT : ∀ v ∈ t, T (φ v) = φ (g v)) :
    orbN T (t.image φ) = orbN g t := by
  have h1 : ∀ n, ∀ v ∈ t, T^[n] (φ v) = φ (g^[n] v) := by
    intro n v hv
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hT _ (it_mem h n hv), Function.iterate_succ_apply']
  unfold orbN
  rw [card_image_of_injOn hφ, image_image]
  apply RT.card_image_congr
  intro a ha b hb
  have e : ∀ v ∈ t, ((fun v => (range t.card).image fun i => T^[i] v) ∘ φ) v = ((range t.card).image fun i => g^[i] v).image φ := by
    intro v hv
    rw [image_image]; exact image_congr fun i _ => h1 i v hv
  rw [e a ha, e b hb]
  have hs : ∀ v ∈ t, ((range t.card).image fun i => g^[i] v) ⊆ t := by
    intro v hv y hy; obtain ⟨i, _, rfl⟩ := mem_image.1 hy; exact it_mem h i hv
  constructor
  · intro hh
    apply Finset.coe_injective
    refine hφ.image_eq_image_iff (coe_subset.2 (hs a ha)) (coe_subset.2 (hs b hb)) |>.1 ?_
    rw [← coe_image, ← coe_image, hh]
  · intro hh; rw [hh]

end Orbits

/-- the arithmetic of `R^k`: `h k = l L + A`, `r A = L`, `L = mh + 2` -/
structure SecM (h m k l r A : ℕ) : Prop where
  hA : 0 < A
  hr : 0 < r
  hrA : r * A = m * h + 2
  hk : h * k = l * (m * h + 2) + A

theorem SecM.modA {h m k l r A : ℕ} (S : SecM h m k l r A) : 2 * l + A ≡ 0 [MOD h] := by
  have h1 : h ∣ (l * m) * h + (2 * l + A) := ⟨k, by rw [S.hk]; ring⟩
  exact (Nat.modEq_zero_iff_dvd).mpr ((Nat.dvd_add_right (Dvd.intro_left _ rfl)).mp h1)

theorem SecM.modl {h m k l r A : ℕ} (S : SecM h m k l r A) : 2 * (l * r + 1) ≡ 0 [MOD h] := by
  have h2 : r * (h * k) = (m * h + 2) * (l * r + 1) := by rw [S.hk, ← S.hrA]; ring
  have h1 : h ∣ (m * (l * r + 1)) * h + 2 * (l * r + 1) := ⟨r * k, by
    have : (m * (l * r + 1)) * h + 2 * (l * r + 1) = (m * h + 2) * (l * r + 1) := by ring
    rw [this, ← h2]; ring⟩
  exact (Nat.modEq_zero_iff_dvd).mpr ((Nat.dvd_add_right (Dvd.intro_left _ rfl)).mp h1)

theorem SecM.leL {h m k l r A : ℕ} (S : SecM h m k l r A) : A ≤ m * h + 2 := by
  rw [← S.hrA]; exact Nat.le_mul_of_pos_left A S.hr

theorem exists_multM (h m k N : ℕ) (hh : 0 < h) (hN : 0 < N) (hLN : m * h + 2 ∣ N) :
    ∃ u l r A, u.Coprime N ∧ SecM h m (u * k + (m * h + 2)) l r A := by
  set L := m * h + 2 with hL
  have hL0 : 0 < L := by omega
  set A := Nat.gcd (h * k) L with hA
  have hA0 : 0 < A := Nat.gcd_pos_of_pos_right _ hL0
  obtain ⟨r, hr⟩ : A ∣ L := Nat.gcd_dvd_right _ _
  obtain ⟨a, ha⟩ : A ∣ h * k := Nat.gcd_dvd_left _ _
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0, mul_zero] at hr; omega
    · exact h0
  have hcop : Nat.Coprime a r := by
    have h1 : Nat.gcd (A * a) (A * r) = A := by rw [← ha, ← hr]
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hA0 (by rw [h1, mul_one])
  have hrN : r ∣ N := (Dvd.intro_left A hr.symm).trans hLN
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hrN ((ZMod.unitOfCoprime a hcop)⁻¹)
  set u := (U : ZMod N).val with hu
  have hucop : u.Coprime N := ZMod.val_coe_unit_coprime U
  have hur : (u : ZMod r) = ((ZMod.unitOfCoprime a hcop)⁻¹ : (ZMod r)ˣ) := by
    have h1 := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) hU
    simp only [ZMod.unitsMap_val] at h1
    rw [← h1, hu, ZMod.natCast_val]
  have hdvd : r ∣ (a * u + r) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
    push_cast
    rw [hur, ← ZMod.coe_unitOfCoprime a hcop, Units.mul_inv]; simp
  obtain ⟨z, hz⟩ := hdvd
  have hz' : a * u + r = r * z + 1 := by omega
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  refine ⟨u, z + h', r, A, hucop, hA0, hr0, by rw [mul_comm]; exact hr.symm, ?_⟩
  change (h' + 1) * (u * k + L) = (z + h') * L + A
  have h3 : (h' + 1) * k * u + L = L * z + A := by
    have e1 : (h' + 1) * k * u + L = A * (a * u + r) := by rw [ha, hr]; ring
    have e2 : A * (a * u + r) = A * r * z + A := by rw [hz']; ring
    rw [e1, e2, ← hr]
  calc (h' + 1) * (u * k + L) = ((h' + 1) * k * u + L) + h' * L := by ring
    _ = _ := by rw [h3]; ring

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

local notation "bf" => F16.CoxeterMatrix.geometricForm

structure PM (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) where
  P : ℤ × B → Prop
  dd : ℤ × B → (B →₀ ℝ)
  ll : ℤ × B → (B →₀ ℝ)
  V : ℤ × B → (B →₀ ℝ) → FUSS.FussVtx B
  sh : ℤ → ℤ × B → ℤ × B
  up : ℤ × B → ℤ × B
  root : ∀ x, P x → dd x ∈ roots cs
  xv_d : ∀ x, P x → xv χ (dd x) = ll x
  sh_t : ∀ k x, (sh k x).1 = x.1 + k * ((m : ℤ) * χ.order + 2)
  sh_zero : ∀ x, sh 0 x = x
  sh_P : ∀ k x, P x → P (sh k x)
  sh_d : ∀ k x, dd (sh k x) = FUSSPL.sgv (m * k) (σr cs (cox χ ^ k) (dd x))
  sh_l : ∀ k x, ll (sh k x) = FUSSPL.sgv (m * k) (σr cs (cox χ ^ k) (ll x))
  up_t : ∀ x, (up x).1 = x.1 + χ.order
  up_P : ∀ x, P x → P (up x)
  up_d : ∀ x, dd (up x) = -dd x
  up_l : ∀ x, ll (up x) = -ll x
  s_inj : ∀ x y, P x → P y → x.1 = y.1 → rootRefl cs (dd x) = rootRefl cs (dd y) → x = y
  s_mem : ∀ x, P x → ∀ t : ℕ, x.1 = (t : ℤ) → rootRefl cs (dd x) ∈ Ts χ t
  s_sur : ∀ (t : ℕ), ∀ s ∈ Ts χ t, ∃ x, P x ∧ x.1 = (t : ℤ) ∧ rootRefl cs (dd x) = s
  orth : ∀ x y, P x → P y → x.1 = y.1 → x ≠ y → bf M (dd x) (ll y) = 0
  V_eq : ∀ x x', P x → P x' → ∀ g g' : W, V x (σr cs g (ll x)) = V x' (σr cs g' (ll x')) ↔
    ∃ k : ℤ, x' = sh k x ∧ σr cs g' (ll x') = FUSSPL.sgv (m * k) (σr cs g (ll x))
  V_act : ∀ x, P x → ∀ g w : W, R3EVEN.fuAct cs w (V x (σr cs g (ll x))) = V x (σr cs (w * g) (ll x))
  V_R : ∀ x, P x → ∀ g : W, R3EVEN.fuR χ m (V x (σr cs g (ll x))) = V (up x) (-σr cs g (ll x))
  faces : ∀ f, f ∈ P1OF.cpfL cs χ m ↔ ∃ (C : Finset (ℤ × B)) (g : W),
    (∀ x ∈ C, P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → bf M (dd x) (ll y) = 0) ∧
      f = C.image fun x => V x (σr cs g (ll x))

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (p : PM cs χ m)

namespace PM

/-- the reflection of a place -/
noncomputable def s (x : ℤ × B) : W := rootRefl cs (p.dd x)

/-- a set of places in the window -/
def Win (C : Finset (ℤ × B)) : Prop := ∀ x ∈ C, p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2

/-- compatible places -/
def Cm (C : Finset (ℤ × B)) : Prop := ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → bf M (p.dd x) (p.ll y) = 0

/-- the reflections in one slot -/
noncomputable def FP (C : Finset (ℤ × B)) (i : ℕ) : Finset W := (C.filter fun x => x.1 = (i : ℤ)).image p.s

/-- the roots of the slots below `n`, latest slot first -/
noncomputable def LP (C : Finset (ℤ × B)) : ℕ → List (B →₀ ℝ)
  | 0 => []
  | n + 1 => ((C.filter fun x => x.1 = (n : ℤ)).toList.map p.dd) ++ LP C n

theorem mem_FP {C : Finset (ℤ × B)} {i : ℕ} {t : W} : t ∈ p.FP C i ↔ ∃ x ∈ C, x.1 = (i : ℤ) ∧ p.s x = t := by
  simp [FP, and_assoc]

variable {p} {C : Finset (ℤ × B)}

theorem mem_LP (hC : p.Win C) {n : ℕ} {a : B →₀ ℝ} : a ∈ p.LP C n ↔ ∃ x ∈ C, x.1 < (n : ℤ) ∧ p.dd x = a := by
  induction n with
  | zero =>
    simp only [LP, List.not_mem_nil, false_iff]
    rintro ⟨x, hx, h, _⟩; have := (hC x hx).2.1; push_cast at h; omega
  | succ n ih =>
    rw [LP, List.mem_append, ih, List.mem_map]
    simp only [mem_toList, mem_filter]
    constructor
    · rintro (⟨x, ⟨h1, h2⟩, h3⟩ | ⟨x, h1, h2, h3⟩)
      · exact ⟨x, h1, by push_cast; omega, h3⟩
      · exact ⟨x, h1, by push_cast; omega, h3⟩
    · rintro ⟨x, h1, h2, h3⟩
      push_cast at h2
      rcases (show x.1 = n ∨ x.1 < n by omega) with h | h
      · exact Or.inl ⟨x, ⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨x, h1, h, h3⟩

theorem LP_root (hC : p.Win C) (n : ℕ) : ∀ a ∈ p.LP C n, a ∈ roots cs := by
  intro a ha; obtain ⟨x, hx, _, rfl⟩ := (mem_LP hC).1 ha; exact p.root x (hC x hx).1

theorem LP_split (a b : ℕ) : ∃ H, p.LP C (a + b) = H ++ p.LP C a := by
  induction b with
  | zero => exact ⟨[], by simp⟩
  | succ b ih => obtain ⟨H, hH⟩ := ih; exact ⟨_ ++ H, by rw [← add_assoc, LP, hH, List.append_assoc]⟩

theorem LP_len (hC : p.Win C) (n : ℕ) : (p.LP C n).length = (C.filter fun x => x.1 < (n : ℤ)).card := by
  induction n with
  | zero =>
    rw [LP, List.length_nil, eq_comm, card_eq_zero, filter_eq_empty_iff]
    intro x hx; have := (hC x hx).2.1; push_cast; omega
  | succ n ih =>
    rw [LP, List.length_append, List.length_map, length_toList, ih, ← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_union, mem_filter]; push_cast
      constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨h, by omega⟩
      · rintro ⟨h, h'⟩
        rcases (show x.1 = n ∨ x.1 < n by omega) with h2 | h2
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr ⟨h, h2⟩
    · rw [disjoint_filter]; intro x _ h1 h2; omega

theorem LP_len_all (hC : p.Win C) : (p.LP C (m * χ.order + 2)).length = C.card := by
  rw [LP_len hC]; congr 1; rw [filter_eq_self]; intro x hx; have := (hC x hx).2.2; push_cast; exact this

theorem FP_sub (hC : p.Win C) (i : ℕ) : p.FP C i ⊆ Ts χ i := by
  intro t ht; obtain ⟨x, hx, h, rfl⟩ := (mem_FP p).1 ht; exact p.s_mem x (hC x hx).1 i h

theorem FP_card (hC : p.Win C) (i : ℕ) : (p.FP C i).card = (C.filter fun x => x.1 = (i : ℤ)).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  have hx := mem_filter.1 (mem_coe.1 hx); have hy := mem_filter.1 (mem_coe.1 hy)
  exact p.s_inj x y (hC x hx.1).1 (hC y hy.1).1 (hx.2.trans hy.2.symm) h

theorem LP_prod (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hC : p.Win C) (n : ℕ) :
    ((p.LP C n).map (rootRefl cs)).prod = PP (fun i => pi (p.FP C i)) n := by
  induction n with
  | zero => simp [LP, PP]
  | succ n ih =>
    rw [LP, List.map_append, List.prod_append, ih, PP]
    congr 1
    rw [List.map_map]
    apply pi_of_list
    · intro s hs t ht; exact slice_comm hL h2 n s (FP_sub hC n hs) t (FP_sub hC n ht)
    · refine List.Nodup.map_on ?_ (nodup_toList _)
      intro x hx y hy h
      have hx := mem_filter.1 (mem_toList.1 hx); have hy := mem_filter.1 (mem_toList.1 hy)
      exact p.s_inj x y (hC x hx.1).1 (hC y hy.1).1 (hx.2.trans hy.2.symm) h
    · intro t; simp [FP, s]

theorem pair_of (hC : p.Win C) (hc : p.Cm C) (n : ℕ) : (p.LP C n).Pairwise fun a b => bf M (xv χ a) b = 0 := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [LP, List.pairwise_append]
    refine ⟨?_, ih, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (nodup_toList _)
      intro x y hx hy hne
      have hx := mem_filter.1 (mem_toList.1 hx); have hy := mem_filter.1 (mem_toList.1 hy)
      rw [p.xv_d x (hC x hx.1).1, F16.Glue.geometricForm_comm]
      exact hc y hy.1 x hx.1 (Ne.symm hne) (hy.2.trans hx.2.symm).le
    · intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      have hx := mem_filter.1 (mem_toList.1 hx)
      obtain ⟨y, hy, h1, rfl⟩ := (mem_LP hC).1 hb
      rw [p.xv_d x (hC x hx.1).1, F16.Glue.geometricForm_comm]
      exact hc y hy x hx.1 (fun h => by rw [h] at h1; omega) (by omega)

theorem cm_of (hC : p.Win C) (h : (p.LP C (m * χ.order + 2)).Pairwise fun a b => bf M (xv χ a) b = 0) : p.Cm C := by
  intro x hx y hy hne hle
  rcases hle.eq_or_lt with h1 | h1
  · exact p.orth x y (hC x hx).1 (hC y hy).1 h1 hne
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, y.1 = n := ⟨y.1.toNat, (Int.toNat_of_nonneg (hC y hy).2.1).symm⟩
    have h3 := (hC y hy).2.2
    have h4 : n + 1 ≤ m * χ.order + 2 := by zify; omega
    obtain ⟨H, hH⟩ := LP_split (p := p) (C := C) (n + 1) (m * χ.order + 2 - (n + 1))
    rw [show n + 1 + (m * χ.order + 2 - (n + 1)) = m * χ.order + 2 by omega] at hH
    rw [hH, List.pairwise_append, LP, List.pairwise_append] at h
    have := h.2.1.2.2 (p.dd y) (List.mem_map.2 ⟨y, mem_toList.2 (mem_filter.2 ⟨hy, hn⟩), rfl⟩) (p.dd x) ((mem_LP hC).2 ⟨x, hx, by omega, rfl⟩)
    rwa [p.xv_d y (hC y hy).1, F16.Glue.geometricForm_comm] at this

/-- the product of all slots -/
noncomputable def q (p : PM cs χ m) (C : Finset (ℤ × B)) : W := PP (fun i => pi (p.FP C i)) (m * χ.order + 2)

theorem cm_iff (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hC : p.Win C) : p.Cm C ↔ absLe cs (p.q C) (cox χ) ∧ reflLength cs (p.q C) = C.card := by
  constructor
  · intro hc
    have := Bw39.bw39 cs χ _ (LP_root hC _) (pair_of hC hc (m * χ.order + 2))
    rwa [LP_prod hL h2 hC, LP_len_all hC] at this
  · rintro ⟨h3, h4⟩
    refine cm_of hC (list_pair (LP_root hC _) ?_ ?_)
    · rw [LP_prod hL h2 hC]; exact h3
    · rw [LP_prod hL h2 hC, LP_len_all hC]; exact h4

theorem p_act (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hC : p.Win C) (hc : p.Cm C) {A : ℕ} (hA : A ≤ m * χ.order + 2) {x : ℤ × B} (hx : x ∈ C) :
    σr cs (PP (fun i => pi (p.FP C i)) A) (p.ll x) = if (A : ℤ) ≤ x.1 then p.ll x else σr cs (cox χ) (p.ll x) := by
  have hp := pair_of hC hc (m * χ.order + 2)
  obtain ⟨H, hH⟩ := LP_split (p := p) (C := C) A (m * χ.order + 2 - A)
  rw [show A + (m * χ.order + 2 - A) = m * χ.order + 2 by omega] at hH
  have hr := LP_root hC (m * χ.order + 2)
  have hrA := LP_root hC A
  rw [← LP_prod hL h2 hC, ← p.xv_d x (hC x hx).1]
  split_ifs with h1
  · apply Bw39.prod_fix_of_perp cs _ hrA
    intro b hb
    obtain ⟨y, hy, h3, rfl⟩ := (mem_LP hC).1 hb
    rw [p.xv_d x (hC x hx).1]
    exact hc y hy x hx (fun h => by rw [h] at h3; omega) (by omega)
  · exact Bw39.fix_xv cs χ _ hrA (pair_of hC hc A) _ ((mem_LP hC).2 ⟨x, hx, by omega, rfl⟩)

theorem stab (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hC : p.Win C) (hc : p.Cm C) (u : W) :
    u ∈ Par cs ((p.q C)⁻¹ * cox χ) ↔ ∀ x ∈ C, σr cs u (p.ll x) = p.ll x := by
  set LL := p.LP C (m * χ.order + 2) with hLL
  set x0 := (p.q C)⁻¹ * cox χ with hx0
  have hr := LP_root hC (m * χ.order + 2)
  have hP : (LL.map (rootRefl cs)).prod = p.q C := LP_prod hL h2 hC _
  have hp := pair_of hC hc (m * χ.order + 2)
  have hlen : LL.length = C.card := LP_len_all hC
  have hmem : ∀ x ∈ C, p.dd x ∈ LL := fun x hx => (mem_LP hC).2 ⟨x, hx, by have := (hC x hx).2.2; push_cast; exact this, rfl⟩
  have hfix : ∀ a ∈ LL, σr cs x0 (xv χ a) = xv χ a := by
    intro a ha
    have h1 := Bw39.fix_xv cs χ _ hr hp a ha
    rw [← hLL, hP] at h1
    rw [hx0, F16.Glue.geometricRepresentation_mul_apply]
    change σr cs (p.q C)⁻¹ (σr cs (χ.prod true * χ.prod false) (xv χ a)) = _
    rw [← h1, F16.Glue.geometricRepresentation_inv_apply_apply]
  constructor
  · intro h x hx
    have := hfix _ (hmem x hx)
    rw [p.xv_d x (hC x hx).1] at this
    exact h _ this
  · intro h
    have h' : ∀ a ∈ LL, σr cs u (xv χ a) = xv χ a := by
      intro a ha; obtain ⟨x, hx, _, rfl⟩ := (mem_LP hC).1 ha; rw [p.xv_d x (hC x hx).1]; exact h x hx
    have h1 := finrank_span_eq_card (Bw39.linearIndependent_xv cs χ _ hr hp)
    rw [Fintype.card_fin] at h1
    set V := Submodule.span ℝ (Set.range fun i : Fin (p.LP C (m * χ.order + 2)).length => xv χ (p.LP C (m * χ.order + 2))[i]) with hV
    have hle : ∀ v : W, (∀ a ∈ LL, σr cs v (xv χ a) = xv χ a) → V ≤ LinearMap.ker (σr cs v - LinearMap.id) := by
      intro v hv
      rw [hV, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have h3 := hv _ (List.getElem_mem (l := p.LP C (m * χ.order + 2)) i.2)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
      exact sub_eq_zero.mpr h3
    have h4 := RlApi.reflLength_add_finrank_ker cs x0
    have h5 : reflLength cs (p.q C) + reflLength cs x0 = Fintype.card B := by
      rw [← Ncc.reflLength_cox cs χ]; exact (RlApi.absLe_iff cs _ _).mp ((cm_iff hL h2 hC).1 hc).1
    have h6 := ((cm_iff hL h2 hC).1 hc).2
    have heq : V = LinearMap.ker (σr cs x0 - LinearMap.id) := by
      apply Submodule.eq_of_le_of_finrank_eq (hle x0 hfix)
      rw [h1, ← hLL, hlen]; omega
    intro v hv'
    have h7 : v ∈ V := by
      rw [heq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]; exact hv'
    have h8 := hle u h' h7
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h8

end PM

end N3Mixed

namespace N3Mixed

open Finset F1 F16 F48 RT Conj86

open scoped Classical

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

local notation "bf" => F16.CoxeterMatrix.geometricForm

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (p : PM cs χ m)

namespace PM

theorem refl_sgv (n : ℤ) {a : B →₀ ℝ} (ha : a ∈ roots cs) : rootRefl cs (FUSSPL.sgv n a) = rootRefl cs a := by
  unfold FUSSPL.sgv; split_ifs
  · rfl
  · exact RootApi.rootRefl_neg cs ha

theorem s_sh (k : ℤ) {x : ℤ × B} (hx : p.P x) : p.s (p.sh k x) = cox χ ^ k * p.s x * (cox χ ^ k)⁻¹ := by
  unfold s
  rw [p.sh_d, refl_sgv, RootApi.rootRefl_conj cs (p.root x hx)]
  exact F16.Glue.geometricRepresentation_mem_roots cs _ (p.root x hx)

theorem upk (k : ℕ) {x : ℤ × B} (hx : p.P x) : p.P (p.up^[k] x) ∧ (p.up^[k] x).1 = x.1 + k * χ.order ∧ p.s (p.up^[k] x) = p.s x := by
  induction k with
  | zero => exact ⟨hx, by simp, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨p.up_P _ h1, by rw [p.up_t, h2]; push_cast; ring, ?_⟩
    rw [← h3]; unfold s; rw [p.up_d, RootApi.rootRefl_neg cs (p.root _ h1)]

theorem V_upk (k : ℕ) {x : ℤ × B} (hx : p.P x) (g : W) :
    (R3EVEN.fuR χ m)^[k] (p.V x (σr cs g (p.ll x))) = p.V (p.up^[k] x) (σr cs g (p.ll (p.up^[k] x))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, p.V_R _ (upk p k hx).1, Function.iterate_succ_apply', p.up_l, map_neg]

/-- a shift does not change the vertex -/
theorem V_sh (j : ℤ) {x : ℤ × B} (hx : p.P x) (g : W) :
    p.V x (σr cs g (p.ll x)) = p.V (p.sh j x) (σr cs (g * (cox χ ^ j)⁻¹) (p.ll (p.sh j x))) := by
  rw [p.V_eq _ _ hx (p.sh_P j x hx)]
  refine ⟨j, rfl, ?_⟩
  rw [p.sh_l, FUSSPL.sgv_map, F16.Glue.geometricRepresentation_mul_apply, F16.Glue.geometricRepresentation_inv_apply_apply]

theorem V_win {x y : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) (hy : p.P y ∧ 0 ≤ y.1 ∧ y.1 < (m : ℤ) * χ.order + 2) (g g' : W) :
    p.V x (σr cs g (p.ll x)) = p.V y (σr cs g' (p.ll y)) ↔ x = y ∧ σr cs g' (p.ll y) = σr cs g (p.ll x) := by
  rw [p.V_eq _ _ hx.1 hy.1]
  constructor
  · rintro ⟨k, h1, h2⟩
    have h3 := p.sh_t k x
    rw [← h1] at h3
    have hk : k = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h <;> nlinarith [hx.2.1, hx.2.2, hy.2.1, hy.2.2]
    subst hk
    rw [p.sh_zero] at h1
    rw [mul_zero, FUSSPL.sgv_even (by simp)] at h2
    exact ⟨h1.symm, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨0, by rw [p.sh_zero, h1], by rw [mul_zero, FUSSPL.sgv_even (by simp)]; exact h2⟩

/-- the number of laps of a place -/
def lap (m h l A : ℕ) (t : ℤ) : ℕ := if t + A < (m : ℤ) * h + 2 then l else l + 1

/-- the rotation `R^k` on the places of the window -/
noncomputable def th (k l A : ℕ) (x : ℤ × B) : ℤ × B := p.sh (-(lap m χ.order l A x.1 : ℤ)) (p.up^[k] x)

variable {k l r A : ℕ}

theorem th_t (S : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x) :
    (p.th k l A x).1 = if x.1 + A < (m : ℤ) * χ.order + 2 then x.1 + A else x.1 + A - ((m : ℤ) * χ.order + 2) := by
  have h1 : (χ.order : ℤ) * k = l * ((m : ℤ) * χ.order + 2) + A := by exact_mod_cast S.hk
  unfold th lap
  rw [p.sh_t, (upk p k hx).2.1]
  split_ifs <;> push_cast <;> linear_combination h1

theorem th_P (S : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x) : p.P (p.th k l A x) := p.sh_P _ _ (upk p k hx).1

theorem th_win (S : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) :
    p.P (p.th k l A x) ∧ 0 ≤ (p.th k l A x).1 ∧ (p.th k l A x).1 < (m : ℤ) * χ.order + 2 := by
  refine ⟨th_P p S hx.1, ?_⟩
  have h2 : (A : ℤ) ≤ (m : ℤ) * χ.order + 2 := by exact_mod_cast S.leL
  rw [th_t p S hx.1]
  split_ifs <;> constructor <;> omega

theorem th_s {x : ℤ × B} (hx : p.P x) :
    p.s (p.th k l A x) = (cox χ ^ lap m χ.order l A x.1)⁻¹ * p.s x * cox χ ^ lap m χ.order l A x.1 := by
  unfold th
  rw [s_sh p _ (upk p k hx).1, (upk p k hx).2.2, zpow_neg, zpow_natCast, inv_inv]

theorem th_inj (S : SecM χ.order m k l r A) {x y : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2)
    (hy : p.P y ∧ 0 ≤ y.1 ∧ y.1 < (m : ℤ) * χ.order + 2) (h : p.th k l A x = p.th k l A y) : x = y := by
  have h2 : (A : ℤ) ≤ (m : ℤ) * χ.order + 2 := by exact_mod_cast S.leL
  have h1 : (p.th k l A x).1 = (p.th k l A y).1 := by rw [h]
  rw [th_t p S hx.1, th_t p S hy.1] at h1
  have ht : x.1 = y.1 := by split_ifs at h1 <;> omega
  have h3 : p.s (p.th k l A x) = p.s (p.th k l A y) := by rw [h]
  rw [th_s p hx.1, th_s p hy.1, ht] at h3
  exact p.s_inj x y hx.1 hy.1 ht (mul_left_cancel (mul_right_cancel h3))

/-- the vertex map `R^k w` on a vertex of a place of the window -/
theorem T_V {x : ℤ × B} (hx : p.P x) (g w : W) :
    FUSSRAY.rotT χ m (k, w) (p.V x (σr cs g (p.ll x))) =
      p.V (p.th k l A x) (σr cs (w * g * cox χ ^ lap m χ.order l A x.1) (p.ll (p.th k l A x))) := by
  unfold FUSSRAY.rotT
  dsimp only
  rw [p.V_act x hx, V_upk p k hx, V_sh p (-(lap m χ.order l A x.1 : ℤ)) (upk p k hx).1]
  unfold th
  rw [zpow_neg, zpow_natCast, inv_inv]

/-- the face of a set of places and a group element -/
noncomputable def Fc (C : Finset (ℤ × B)) (g : W) : Finset (FUSS.FussVtx B) := C.image fun x => p.V x (σr cs g (p.ll x))

variable {p} {C : Finset (ℤ × B)}

theorem Fc_inj (hC : p.Win C) (g : W) : Set.InjOn (fun x => p.V x (σr cs g (p.ll x))) (C : Set (ℤ × B)) :=
  fun x hx y hy h => ((V_win p (hC x hx) (hC y hy) g g).1 h).1

theorem lap_act (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) (hC : p.Win C) (hc : p.Cm C) {x : ℤ × B}
    (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) (hy : p.th k l A x ∈ C) :
    σr cs (cox χ ^ l * PP (fun i => pi (p.FP C i)) A) (p.ll (p.th k l A x)) = σr cs (cox χ ^ lap m χ.order l A x.1) (p.ll (p.th k l A x)) := by
  rw [F16.Glue.geometricRepresentation_mul_apply, p_act hL h2 hC hc S.leL hy, th_t p S hx.1]
  unfold lap
  split_ifs with h1 h3 h3
  · rfl
  · omega
  · omega
  · rw [pow_succ, F16.Glue.geometricRepresentation_mul_apply cs (cox χ ^ l) (cox χ)]

/-- a finite set of places that the rotation keeps -/
def Stb (p : PM cs χ m) (k l A : ℕ) (C : Finset (ℤ × B)) : Prop := ∀ x ∈ C, p.th k l A x ∈ C

theorem stb_img (S : SecM χ.order m k l r A) (hC : p.Win C) (h : p.Stb k l A C) : C.image (p.th k l A) = C := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact h x hx
  · rw [card_image_of_injOn fun x hx y hy hxy => th_inj p S (hC x hx) (hC y hy) hxy]

/-- **the fixed faces** -/
theorem fixed_iff (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) (hC : p.Win C) (hc : p.Cm C) (g w : W) :
    (p.Fc C g).image (FUSSRAY.rotT χ m (k, w)) = p.Fc C g ↔
      p.Stb k l A C ∧ g⁻¹ * w * g * (cox χ ^ l * PP (fun i => pi (p.FP C i)) A) ∈ Par cs ((p.q C)⁻¹ * cox χ) := by
  set Bi := cox χ ^ l * PP (fun i => pi (p.FP C i)) A with hBi
  have hpt : ∀ y : B →₀ ℝ, σr cs (g⁻¹ * w * g * Bi) y = y ↔ σr cs (w * g * Bi) y = σr cs g y := by
    intro y
    rw [show g⁻¹ * w * g * Bi = g⁻¹ * (w * g * Bi) by group, F16.Glue.geometricRepresentation_mul_apply cs g⁻¹]
    constructor
    · intro h; conv_rhs => rw [← h]
      rw [F16.Glue.geometricRepresentation_apply_inv_apply]
    · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
  have hB : ∀ x ∈ C, p.th k l A x ∈ C → σr cs (w * g * Bi) (p.ll (p.th k l A x)) =
      σr cs (w * g * cox χ ^ lap m χ.order l A x.1) (p.ll (p.th k l A x)) := by
    intro x hx hy
    rw [F16.Glue.geometricRepresentation_mul_apply, lap_act hL h2 S hC hc (hC x hx) hy, ← F16.Glue.geometricRepresentation_mul_apply]
  rw [stab hL h2 hC hc]
  constructor
  · intro h
    have key : ∀ x ∈ C, p.th k l A x ∈ C ∧ σr cs (w * g * cox χ ^ lap m χ.order l A x.1) (p.ll (p.th k l A x)) = σr cs g (p.ll (p.th k l A x)) := by
      intro x hx
      have h1 : FUSSRAY.rotT χ m (k, w) (p.V x (σr cs g (p.ll x))) ∈ p.Fc C g := by
        rw [← h]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
      rw [T_V p (l := l) (A := A) (hC x hx).1] at h1
      obtain ⟨y, hy, h3⟩ := mem_image.1 h1
      obtain ⟨h4, h5⟩ := (V_win p (hC y hy) (th_win p S (hC x hx)) _ _).1 h3
      rw [← h4]; rw [← h4] at h5; exact ⟨hy, h5⟩
    refine ⟨fun x hx => (key x hx).1, fun y hy => ?_⟩
    rw [← stb_img S hC (fun x hx => (key x hx).1), mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hpt, hB x hx (key x hx).1, (key x hx).2]
  · rintro ⟨h1, h3⟩
    have hT : ∀ x ∈ C, FUSSRAY.rotT χ m (k, w) (p.V x (σr cs g (p.ll x))) = p.V (p.th k l A x) (σr cs g (p.ll (p.th k l A x))) := by
      intro x hx
      rw [T_V p (l := l) (A := A) (hC x hx).1, ← hB x hx (h1 x hx), (hpt _).1 (h3 _ (h1 x hx))]
    unfold Fc
    rw [image_image]
    conv_rhs => rw [← stb_img S hC h1, image_image]
    exact image_congr fun x hx => hT x hx

theorem T_fix (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) (hC : p.Win C) (hc : p.Cm C) {g w : W}
    (h : (p.Fc C g).image (FUSSRAY.rotT χ m (k, w)) = p.Fc C g) {x : ℤ × B} (hx : x ∈ C) :
    FUSSRAY.rotT χ m (k, w) (p.V x (σr cs g (p.ll x))) = p.V (p.th k l A x) (σr cs g (p.ll (p.th k l A x))) := by
  have h1 : FUSSRAY.rotT χ m (k, w) (p.V x (σr cs g (p.ll x))) ∈ p.Fc C g := by
    rw [← h]; exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  rw [T_V p (l := l) (A := A) (hC x hx).1] at h1 ⊢
  obtain ⟨y, hy, h3⟩ := mem_image.1 h1
  obtain ⟨h4, h5⟩ := (V_win p (hC y hy) (th_win p S (hC x hx)) _ _).1 h3
  rw [← h3, h4]

/-- the invariant of an orbit -/
noncomputable def Iv (p : PM cs χ m) (l r A : ℕ) (x : ℤ × B) : ℕ × Finset W :=
  (x.1.toNat % A, orb (cox χ ^ (l * r + 1)) (cox χ ^ (l * (x.1.toNat / A)) * p.s x * (cox χ ^ (l * (x.1.toNat / A)))⁻¹))

theorem orb_conj1 (τ t : W) : orb τ (τ * t * τ⁻¹) = orb τ t := orb_eq (mem_orb.2 ⟨1, by rw [pow_one]⟩)

theorem Iv_th (S : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) :
    p.Iv l r A (p.th k l A x) = p.Iv l r A x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x.1 = n := ⟨x.1.toNat, (Int.toNat_of_nonneg hx.2.1).symm⟩
  have hA := S.hA
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast S.hrA
  have hnL : n < r * A := by rw [S.hrA]; have := hx.2.2; rw [hn] at this; exact_mod_cast this
  unfold Iv
  rw [th_s p hx.1, th_t p S hx.1, hn]
  unfold lap
  by_cases h : (n : ℤ) + A < (m : ℤ) * χ.order + 2
  · rw [if_pos h, if_pos h, show ((n : ℤ) + A) = ((n + A : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast, Int.toNat_natCast,
      Nat.add_mod_right, Nat.add_div_right _ hA]
    congr 2
    rw [Nat.mul_succ, pow_add]; group
  · rw [if_neg h, if_neg h]
    have h3 : r * A ≤ n + A := by zify; rw [hrA]; omega
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := S.hr; omega⟩
    have h4 : r' * A ≤ n := by rw [hr', Nat.succ_mul] at h3; omega
    have h5 : n - r' * A < A := by rw [hr', Nat.succ_mul] at hnL; omega
    have e1 : ((n : ℤ) + A - ((m : ℤ) * χ.order + 2)) = ((n - r' * A : ℕ) : ℤ) := by
      rw [← hrA, hr', Nat.cast_sub h4]; push_cast; ring
    obtain ⟨j, hj⟩ : ∃ j, n = j + r' * A := ⟨n - r' * A, by omega⟩
    have hj' : j < A := by omega
    rw [e1, Int.toNat_natCast, Int.toNat_natCast, hj, Nat.add_sub_cancel, Nat.mod_eq_of_lt hj', Nat.div_eq_of_lt hj',
      Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hj', Nat.mod_eq_of_lt hj', zero_add]
    congr 1
    rw [← orb_conj1 (cox χ ^ (l * r + 1)) (cox χ ^ (l * 0) * _ * _)]
    congr 1
    rw [hr', show l * (r' + 1) + 1 = l * r' + (l + 1) by ring, pow_add (cox χ) (l * r')]
    simp only [mul_zero, pow_zero]; group

/-- each place reaches the first sector -/
theorem to_first (S : SecM χ.order m k l r A) (hC : p.Win C) (h : p.Stb k l A C) (N : ℕ) : ∀ x ∈ C, (m : ℤ) * χ.order + 2 - x.1 ≤ N →
    ∃ n, (p.th k l A)^[n] x ∈ C ∧ ((p.th k l A)^[n] x).1 < A := by
  have hA := S.hA
  induction N with
  | zero => intro x hx hN; have := (hC x hx).2.2; push_cast at hN; omega
  | succ N ih =>
    intro x hx hN
    have h1 := th_t p S (hC x hx).1
    split_ifs at h1 with h2
    · obtain ⟨n, h3, h4⟩ := ih _ (h x hx) (by rw [h1]; push_cast at hN; omega)
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩
    · exact ⟨1, h x hx, by rw [Function.iterate_one, h1]; have := (hC x hx).2.2; omega⟩

theorem th_steps (S : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) (hA' : x.1 < A) (n : ℕ) (hn : n < r) :
    (p.P ((p.th k l A)^[n] x) ∧ ((p.th k l A)^[n] x).1 = x.1 + n * A) ∧
      p.s ((p.th k l A)^[n] x) = (cox χ ^ (l * n))⁻¹ * p.s x * cox χ ^ (l * n) := by
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast S.hrA
  induction n with
  | zero => exact ⟨⟨hx.1, by simp⟩, by simp⟩
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', th_s p h1, th_t p S h1, h2, h3]
    have h4 : x.1 + n * A + A < (m : ℤ) * χ.order + 2 := by
      rw [← hrA]
      have : ((n : ℤ) + 1 + 1) * A ≤ r * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      nlinarith
    unfold lap
    rw [if_pos h4, if_pos h4]
    refine ⟨⟨th_P p S h1, by push_cast; ring⟩, ?_⟩
    rw [Nat.mul_succ, pow_add]; group

theorem th_lap (S : SecM χ.order m k l r A) {x : ℤ × B} (hx : p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) (hA' : x.1 < A) (n : ℕ) :
    (p.P ((p.th k l A)^[r * n] x) ∧ ((p.th k l A)^[r * n] x).1 = x.1) ∧
      p.s ((p.th k l A)^[r * n] x) = ((cox χ ^ (l * r + 1)) ^ n)⁻¹ * p.s x * (cox χ ^ (l * r + 1)) ^ n := by
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast S.hrA
  induction n with
  | zero => exact ⟨⟨hx.1, rfl⟩, by simp⟩
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := S.hr; omega⟩
    set y := (p.th k l A)^[r * n] x with hy
    have hy' : p.P y ∧ 0 ≤ y.1 ∧ y.1 < (m : ℤ) * χ.order + 2 := ⟨h1, by rw [h2]; exact hx.2.1, by rw [h2]; exact hx.2.2⟩
    obtain ⟨⟨h4, h5⟩, h6⟩ := th_steps S hy' (by rw [h2]; exact hA') r' (by omega)
    have e : (p.th k l A)^[r * (n + 1)] x = p.th k l A ((p.th k l A)^[r'] y) := by
      rw [hy, ← Function.iterate_add_apply, ← Function.iterate_succ_apply' (p.th k l A)]; congr 2; rw [hr', Nat.succ_eq_add_one]; ring
    have h7 : ¬ (y.1 + r' * A + A < (m : ℤ) * χ.order + 2) := by
      rw [← hrA, hr', h2]; push_cast; have := hx.2.1; nlinarith
    rw [e, th_s p h4, th_t p S h4, h5, h6]
    unfold lap
    rw [if_neg h7, if_neg h7]
    refine ⟨⟨th_P p S h4, by rw [← hrA, hr', h2]; push_cast; ring⟩, ?_⟩
    rw [h3, pow_succ' (cox χ ^ (l * r + 1)) n]
    have e2 : cox χ ^ (l * r + 1) = cox χ ^ (l * r') * cox χ ^ (l + 1) := by rw [← pow_add]; congr 1; rw [hr']; ring
    have e3 : (cox χ ^ (l * r + 1)) ^ n * cox χ ^ (l * r + 1) = cox χ ^ (l * r + 1) * (cox χ ^ (l * r + 1)) ^ n := by rw [← pow_succ, pow_succ']
    rw [← e3, e2]
    group

/-- **the number of the orbits on a fixed face** -/
theorem orbit_count (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) (hC : p.Win C) (hc : p.Cm C) {g w : W}
    (h : (p.Fc C g).image (FUSSRAY.rotT χ m (k, w)) = p.Fc C g) :
    orbN (FUSSRAY.rotT χ m (k, w)) (p.Fc C g) = ∑ j : Fin A, ((p.FP C j).image (orb (cox χ ^ (l * r + 1)))).card := by
  have hst := ((fixed_iff hL h2 S hC hc g w).1 h).1
  have him : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (p.th k l A) C = C := by
    convert stb_img S hC hst
  have hA := S.hA
  have hAL : (A : ℤ) ≤ (m : ℤ) * χ.order + 2 := by exact_mod_cast S.leL
  unfold Fc
  rw [orbN_img him (Fc_inj hC g) (fun x hx => T_fix hL h2 S hC hc h hx)]
  have hIn : ∀ n, ∀ x ∈ C, p.Iv l r A ((p.th k l A)^[n] x) = p.Iv l r A x := by
    intro n x hx
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Iv_th S (hC _ (it_mem him n hx)), ih]
  have hI0 : ∀ x ∈ C, x.1 < A → p.Iv l r A x = (x.1.toNat, orb (cox χ ^ (l * r + 1)) (p.s x)) := by
    intro x hx h3
    have h4 := (hC x hx).2.1
    have h5 : x.1.toNat < A := by omega
    unfold Iv; rw [Nat.mod_eq_of_lt h5, Nat.div_eq_of_lt h5]; simp
  rw [orbN_inv him (p.Iv l r A) (fun x hx => Iv_th S (hC x hx))]
  · have e : C.image (p.Iv l r A) = (univ : Finset (Fin A)).biUnion fun j => ((p.FP C j).image (orb (cox χ ^ (l * r + 1)))).image fun O => ((j : ℕ), O) := by
      ext ⟨i, O⟩
      simp only [mem_image, mem_biUnion, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨x, hx, h3⟩
        obtain ⟨n, h4, h5⟩ := to_first S hC hst _ x hx (Int.self_le_toNat _)
        rw [← hIn n x hx, hI0 _ h4 h5, Prod.mk.injEq] at h3
        have h6 := (hC _ h4).2.1
        have h7 : ((p.th k l A)^[n] x).1.toNat < A := by omega
        exact ⟨⟨_, h7⟩, _, ⟨_, (mem_FP p).2 ⟨_, h4, (Int.toNat_of_nonneg h6).symm, rfl⟩, h3.2⟩, h3.1, rfl⟩
      · rintro ⟨j, O', ⟨t, ht, rfl⟩, rfl, rfl⟩
        obtain ⟨x, hx, h3, rfl⟩ := (mem_FP p).1 ht
        have h4 := j.2
        exact ⟨x, hx, by rw [hI0 x hx (by rw [h3]; exact_mod_cast h4), h3, Int.toNat_natCast]⟩
    refine Eq.trans ?_ ((congrArg Finset.card e).trans ?_)
    · congr!
    rw [card_biUnion]
    · refine Finset.sum_congr rfl fun j _ => card_image_of_injective _ fun O O' h => (Prod.mk.inj h).2
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx hy
      obtain ⟨O, _, rfl⟩ := mem_image.mp hx
      obtain ⟨O', _, h⟩ := mem_image.mp hy
      exact hij (Fin.ext (Prod.mk.inj h).1.symm)
  · intro x hx y hy hxy
    obtain ⟨n, h3, h4⟩ := to_first S hC hst _ x hx (Int.self_le_toNat _)
    obtain ⟨n', h3', h4'⟩ := to_first S hC hst _ y hy (Int.self_le_toNat _)
    rw [← hIn n x hx, ← hIn n' y hy, hI0 _ h3 h4, hI0 _ h3' h4', Prod.mk.injEq] at hxy
    set x1 := (p.th k l A)^[n] x with hx1
    set y1 := (p.th k l A)^[n'] y with hy1
    have ht : x1.1 = y1.1 := by have := (hC _ h3).2.1; have := (hC _ h3').2.1; omega
    have hs : p.s x1 ∈ orb (cox χ ^ (l * r + 1)) (p.s y1) := by rw [← hxy.2]; exact self_mem_orb _
    obtain ⟨a, ha⟩ := mem_orb.1 hs
    obtain ⟨⟨h5, h6⟩, h7⟩ := th_lap S (hC _ h3) h4 a
    have h8 : (p.th k l A)^[r * a] x1 = y1 := by
      refine p.s_inj _ _ h5 (hC _ h3').1 (h6.trans ht) (h7.trans ?_)
      rw [ha]; change _ = p.s y1; group
    refine reach_trans ⟨n, hx1.symm⟩ (reach_trans ⟨r * a, h8⟩ (reach_symm him hy ⟨n', hy1.symm⟩))

theorem FP_step (S : SecM χ.order m k l r A) (hC : p.Win C) (h : p.Stb k l A C) {i : ℕ} (hi : i + A < m * χ.order + 2) :
    p.FP C (i + A) = (p.FP C i).image fun t => (cox χ ^ l)⁻¹ * t * (cox χ ^ l)⁻¹⁻¹ := by
  have hi' : (i : ℤ) + A < (m : ℤ) * χ.order + 2 := by exact_mod_cast hi
  have hA := S.hA
  ext t
  rw [mem_FP, mem_image]
  constructor
  · rintro ⟨y, hy, h1, rfl⟩
    rw [← stb_img S hC h, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h3 := th_t p S (hC x hx).1
    have h4 : x.1 = i := by
      rw [h3] at h1; push_cast at h1
      have := (hC x hx).2.2
      split_ifs at h1 <;> omega
    refine ⟨p.s x, (mem_FP p).2 ⟨x, hx, h4, rfl⟩, ?_⟩
    rw [th_s p (hC x hx).1, h4]; unfold lap; rw [if_pos hi', inv_inv]
  · rintro ⟨_, ht, rfl⟩
    obtain ⟨x, hx, h1, rfl⟩ := (mem_FP p).1 ht
    refine ⟨_, h x hx, ?_, ?_⟩
    · rw [th_t p S (hC x hx).1, h1, if_pos hi']; push_cast; rfl
    · rw [th_s p (hC x hx).1, h1]; unfold lap; rw [if_pos hi', inv_inv]

theorem FP_Ex (S : SecM χ.order m k l r A) (hC : p.Win C) (h : p.Stb k l A C) {i : ℕ} (hi : i < m * χ.order + 2) :
    p.FP C i = Ex χ l A (p.FP C) i := by
  have key : ∀ n, ∀ j < A, j + n * A < m * χ.order + 2 → p.FP C (j + n * A) = Ex χ l A (p.FP C) (j + n * A) := by
    intro n j hj
    induction n with
    | zero => intro _; rw [zero_mul, add_zero, Ex_lt hj]
    | succ n ih =>
      intro h1
      rw [Nat.succ_mul, ← add_assoc] at h1 ⊢
      rw [FP_step S hC h h1, ih (by omega), Ex_add S.hA]
  have := key (i / A) (i % A) (Nat.mod_lt _ S.hA) (by rwa [mul_comm (i / A), Nat.mod_add_div])
  rwa [mul_comm (i / A), Nat.mod_add_div] at this

theorem FP_stab (S : SecM χ.order m k l r A) (hC : p.Win C) (h : p.Stb k l A C) {i : ℕ} (hi : i < A) :
    Stab (cox χ ^ (l * r + 1)) (p.FP C i) := by
  set τ := cox χ ^ (l * r + 1)
  have h1 : (p.FP C i).image (fun t => τ⁻¹ * t * τ⁻¹⁻¹) = p.FP C i := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ (conj_inj τ⁻¹)])
    intro t ht
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    obtain ⟨x, hx, h3, rfl⟩ := (mem_FP p).1 ht'
    have him : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (p.th k l A) C = C := by
      convert stb_img S hC h
    obtain ⟨⟨h4, h5⟩, h6⟩ := th_lap S (hC x hx) (by rw [h3]; exact_mod_cast hi) 1
    refine (mem_FP p).2 ⟨_, it_mem him (r * 1) hx, h5.trans h3, ?_⟩
    rw [h6, pow_one, inv_inv]
  intro t ht
  rw [← h1, mem_image] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  rwa [show τ * (τ⁻¹ * u * τ⁻¹⁻¹) * τ⁻¹ = u by group]

/-- the places of the window whose reflections are in the extended family -/
noncomputable def CX (p : PM cs χ m) (l A : ℕ) (X : ℕ → Finset W) : Finset (ℤ × B) :=
  ((Icc (0 : ℤ) ((m : ℤ) * χ.order + 1)) ×ˢ univ).filter fun x => p.P x ∧ p.s x ∈ Ex χ l A X x.1.toNat

theorem mem_CX {X : ℕ → Finset W} {x : ℤ × B} : x ∈ p.CX l A X ↔ (p.P x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) ∧ p.s x ∈ Ex χ l A X x.1.toNat := by
  unfold CX
  rw [mem_filter, mem_product, mem_Icc, and_iff_left (mem_univ _)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h3, h1, by omega⟩, h4⟩
  · rintro ⟨⟨h3, h1, h2⟩, h4⟩; exact ⟨⟨h1, by omega⟩, h3, h4⟩

theorem CX_win (X : ℕ → Finset W) : p.Win (p.CX l A X) := fun _ hx => (mem_CX.1 hx).1

theorem CX_FP (S : SecM χ.order m k l r A) (hC : p.Win C) (h : p.Stb k l A C) {X : ℕ → Finset W} (hX : ∀ i < A, X i = p.FP C i) : p.CX l A X = C := by
  have hE : ∀ i, Ex χ l A X i = Ex χ l A (p.FP C) i := fun i => by unfold Ex; rw [hX _ (Nat.mod_lt _ S.hA)]
  ext x
  rw [mem_CX]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x.1.toNat < m * χ.order + 2 := by zify; rw [Int.toNat_of_nonneg h1.2.1]; exact h1.2.2
    rw [hE, ← FP_Ex S hC h h3] at h2
    obtain ⟨y, hy, h4, h5⟩ := (mem_FP p).1 h2
    rw [Int.toNat_of_nonneg h1.2.1] at h4
    rw [← p.s_inj y x (hC y hy).1 h1.1 h4 h5]; exact hy
  · intro hx
    have h1 := hC x hx
    have h3 : x.1.toNat < m * χ.order + 2 := by zify; rw [Int.toNat_of_nonneg h1.2.1]; exact h1.2.2
    refine ⟨h1, ?_⟩
    rw [hE, ← FP_Ex S hC h h3]
    exact (mem_FP p).2 ⟨x, hx, (Int.toNat_of_nonneg h1.2.1).symm, rfl⟩

theorem conj_a_Ts' (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hmA : 2 * l + A ≡ 0 [MOD χ.order]) (i : ℕ) :
    (Ts χ i).image (fun t => (cox χ ^ l)⁻¹ * t * (cox χ ^ l)⁻¹⁻¹) = Ts χ (i + A) := by
  have h3 : (Ts χ (i + A)).image (fun t => cox χ ^ l * t * (cox χ ^ l)⁻¹) = Ts χ i := by
    rw [Ts_conj_pow hL h2]; apply Ts_mod
    have := hmA.add_left i; rw [add_zero] at this
    rwa [show i + A + 2 * l = i + (2 * l + A) by ring]
  rw [← h3, image_image]
  have : ((fun t => (cox χ ^ l)⁻¹ * t * (cox χ ^ l)⁻¹⁻¹) ∘ fun t => cox χ ^ l * t * (cox χ ^ l)⁻¹) = id := by
    funext t; simp only [Function.comp, id]; group
  rw [this, image_id]

theorem Ex_sub' (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, X i ⊆ Ts χ i) (i : ℕ) :
    Ex χ l A X i ⊆ Ts χ i := by
  have key : ∀ n, ∀ i < A, Ex χ l A X (i + n * A) ⊆ Ts χ (i + n * A) := by
    intro n i hi
    induction n with
    | zero => rw [zero_mul, add_zero, Ex_lt hi]; exact hX i hi
    | succ n ih =>
      rw [Nat.succ_mul, ← add_assoc, Ex_add S.hA, ← conj_a_Ts' hL h2 S.modA]; exact image_subset_image ih
  have := key (i / A) (i % A) (Nat.mod_lt _ S.hA)
  rwa [mul_comm (i / A), Nat.mod_add_div] at this

theorem FP_CX (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, X i ⊆ Ts χ i) {i : ℕ}
    (hi : i < m * χ.order + 2) : p.FP (p.CX l A X) i = Ex χ l A X i := by
  ext t
  rw [mem_FP]
  constructor
  · rintro ⟨x, hx, h1, rfl⟩
    have := (mem_CX.1 hx).2; rwa [h1, Int.toNat_natCast] at this
  · intro ht
    obtain ⟨x, h1, h3, h4⟩ := p.s_sur i t (Ex_sub' hL h2 S hX i ht)
    exact ⟨x, mem_CX.2 ⟨⟨h1, by rw [h3]; positivity, by rw [h3]; exact_mod_cast hi⟩, by rw [h3, Int.toNat_natCast]; exact (congrArg (· ∈ Ex χ l A X i) h4).mpr ht⟩, h3, h4⟩

theorem CX_stb (S : SecM χ.order m k l r A) {X : ℕ → Finset W} (hX : ∀ i < A, Stab (cox χ ^ (l * r + 1)) (X i)) : p.Stb k l A (p.CX l A X) := by
  intro x hx
  obtain ⟨h1, h2⟩ := mem_CX.1 hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, x.1 = n := ⟨x.1.toNat, (Int.toNat_of_nonneg h1.2.1).symm⟩
  have hA := S.hA
  have hrA : (r : ℤ) * A = (m : ℤ) * χ.order + 2 := by exact_mod_cast S.hrA
  have hnL : n < r * A := by rw [S.hrA]; have := h1.2.2; rw [hn] at this; exact_mod_cast this
  refine mem_CX.2 ⟨th_win p S h1, ?_⟩
  rw [hn, Int.toNat_natCast] at h2
  rw [th_s p h1.1, th_t p S h1.1, hn]
  unfold lap
  by_cases h : (n : ℤ) + A < (m : ℤ) * χ.order + 2
  · rw [if_pos h, if_pos h, show ((n : ℤ) + A) = ((n + A : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast, Ex_add hA]
    exact mem_image.2 ⟨_, h2, by rw [inv_inv]⟩
  · rw [if_neg h, if_neg h]
    have h3 : r * A ≤ n + A := by zify; rw [hrA]; omega
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := S.hr; omega⟩
    have h4 : r' * A ≤ n := by rw [hr', Nat.succ_mul] at h3; omega
    obtain ⟨j, hj⟩ : ∃ j, n = j + r' * A := ⟨n - r' * A, by omega⟩
    have hj' : j < A := by rw [hr', Nat.succ_mul] at hnL; omega
    have e1 : ((n : ℤ) + A - ((m : ℤ) * χ.order + 2)) = (j : ℤ) := by rw [← hrA, hr', hj]; push_cast; ring
    rw [e1, Int.toNat_natCast, Ex_lt hj']
    rw [hj, Ex_mul hA X hj'] at h2
    obtain ⟨t, ht, h5⟩ := mem_image.1 h2
    rw [← h5]
    have hst := (stab_iff _ _).1 (hX j hj')
    rw [← hst] at ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
    convert hu using 1
    rw [hr', show l * (r' + 1) + 1 = l * r' + (l + 1) by ring, pow_add (cox χ) (l * r'), inv_pow, ← pow_mul]
    group

/-- the products of the set of places of a first sector -/
theorem CX_prod (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) {X : Fin A → Finset W} (hX : ∀ j : Fin A, X j ⊆ Ts χ j) :
    PP (fun i => pi (p.FP (p.CX l A (XN X)) i)) A = rpr (fun j => pi (X j)) ∧
      p.q (p.CX l A (XN X)) = qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j)) ∧
        (p.CX l A (XN X)).card = r * ∑ j, (X j).card := by
  have hAL := S.leL
  have hXN : ∀ i < A, XN X i ⊆ Ts χ i := fun i hi => by rw [XN_lt hi]; exact hX ⟨i, hi⟩
  have hF : ∀ i < m * χ.order + 2, p.FP (p.CX l A (XN X)) i = Ex χ l A (XN X) i := fun i hi => FP_CX hL h2 S hXN hi
  have hper : ∀ i, RT.pi (Ex χ l A (XN X) (i + A)) = (cox χ ^ l)⁻¹ * RT.pi (Ex χ l A (XN X) i) * (cox χ ^ l)⁻¹⁻¹ := by
    intro i
    rw [Ex_add S.hA]
    exact pi_conj _ (fun s hs t ht => slice_comm hL h2 i s (Ex_sub' hL h2 S hXN i hs) t (Ex_sub' hL h2 S hXN i ht)) _
  have e1 : PP (fun i => pi (Ex χ l A (XN X) i)) A = rpr (fun j => pi (X j)) :=
    (rpr_eq_PP _ _ fun i => by rw [Ex_lt i.2, XN_lt i.2]).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← e1]; exact PP_congr fun i hi => by rw [hF i (by omega)]
  · unfold q; rw [← e1, ← PP_per hper, S.hrA]; exact PP_congr fun i hi => by rw [hF i hi]
  · have hW := CX_win (p := p) (l := l) (A := A) (XN X)
    have h3 : ∀ n : ℕ, n ≤ m * χ.order + 2 → ((p.CX l A (XN X)).filter fun x => x.1 < (n : ℤ)).card = ∑ i ∈ range n, (Ex χ l A (XN X) i).card := by
      intro n hn
      induction n with
      | zero =>
        rw [range_zero, sum_empty, card_eq_zero, filter_eq_empty_iff]
        intro x hx; have := (hW x hx).2.1; push_cast; omega
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih (by omega), ← hF n (by omega), FP_card hW, ← card_union_of_disjoint]
        · congr 1; ext x; simp only [mem_union, mem_filter]; push_cast
          constructor
          · rintro ⟨h, h'⟩
            rcases (show x.1 = n ∨ x.1 < n by omega) with h2 | h2
            · exact Or.inr ⟨h, h2⟩
            · exact Or.inl ⟨h, h2⟩
          · rintro (⟨h, h'⟩ | ⟨h, h'⟩) <;> exact ⟨h, by omega⟩
        · rw [disjoint_filter]; intro x _ h1 h2; omega
    have h4 := h3 _ le_rfl
    rw [filter_eq_self.2 (fun x hx => by have := (hW x hx).2.2; push_cast; exact this)] at h4
    rw [h4, ← S.hrA]
    have h1 : ∀ n : ℕ, ∑ i ∈ range (n * A), (Ex χ l A (XN X) i).card = n * ∑ j, (X j).card := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range (fun i => (Ex χ l A (XN X) (n * A + i)).card)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm (n * A), Ex_mul S.hA _ j.2, card_image_of_injective _ (conj_inj _), XN_lt j.2]
    exact h1 r

theorem CX_cm (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) {X : Fin A → Finset W} (hX : ∀ j : Fin A, X j ⊆ Ts χ j) :
    p.Cm (p.CX l A (XN X)) ↔
      ∑ j, (X j).card = reflLength cs (rpr fun j => pi (X j)) ∧
        reflLength cs (qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j))) = r * reflLength cs (rpr fun j => pi (X j)) ∧
        reflLength cs (qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j))) +
          reflLength cs ((qprod ((cox χ ^ l)⁻¹) r (rpr fun j => pi (X j)))⁻¹ * cox χ) = reflLength cs (cox χ) := by
  obtain ⟨_, e2, e3⟩ := CX_prod (p := p) hL h2 S hX
  have hlen : ∑ j, reflLength cs (pi (X j)) = ∑ j, (X j).card := Finset.sum_congr rfl fun j _ => (slice_basic hL h2 j (hX j)).2
  have hiff := len_iff (cs := cs) (χ := χ) (a := (cox χ ^ l)⁻¹) S.hr (fun j => pi (X j))
  rw [hlen] at hiff
  rw [cm_iff hL h2 (CX_win _), e2, e3, ← hiff, RlApi.absLe_iff]
  constructor
  · rintro ⟨h3, h4⟩; rw [← h4]; exact h3
  · intro h
    obtain ⟨h3, h4, h5⟩ := hiff.mp h
    exact ⟨h5, by rw [h3, h4]⟩

/-- **the signed count of the fixed faces is the sum over the first sectors** -/
theorem sum_sectors (p : PM cs χ m) (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (S : SecM χ.order m k l r A) (w : W) :
    ∑ f ∈ (P1OF.cpfL cs χ m).filter (fun f => f.image (FUSSRAY.rotT χ m (k, w)) = f), (-1 : ℚ) ^ orbN (FUSSRAY.rotT χ m (k, w)) f =
      ∑ X ∈ Fintype.piFinset (fun j : Fin A => Ss (cox χ ^ (l * r + 1)) (Ts χ j)),
        (∏ j, sg (cox χ ^ (l * r + 1)) (X j)) * (if ∑ j, (X j).card = reflLength cs (rpr fun j => pi (X j)) then
          Nw cs χ (cox χ ^ l)⁻¹ r w⁻¹ (rpr fun j => pi (X j)) else 0) := by
  set τ := cox χ ^ (l * r + 1) with hτ
  set T := FUSSRAY.rotT χ m (k, w) with hT
  set FF := (P1OF.cpfL cs χ m).filter (fun f => f.image T = f) with hFF
  have hac : Commute ((cox χ ^ l)⁻¹) (cox χ) := ((Commute.refl (cox χ)).pow_left l).inv_left
  have har : ((cox χ ^ l)⁻¹) ^ r = cox χ * τ⁻¹ := by rw [hτ, inv_pow, ← pow_mul, pow_succ']; group
  have hdata : ∀ f ∈ FF, ∃ (C : Finset (ℤ × B)) (g : W), p.Win C ∧ p.Cm C ∧ f = p.Fc C g ∧ p.Stb k l A C := by
    intro f hf
    obtain ⟨h1, h3⟩ := mem_filter.1 hf
    obtain ⟨C, g, hC, hc, rfl⟩ := (p.faces f).1 h1
    exact ⟨C, g, hC, hc, rfl, ((fixed_iff hL h2 S hC hc g w).1 h3).1⟩
  have huniq : ∀ (C C' : Finset (ℤ × B)) (g g' : W), p.Win C → p.Win C' → p.Fc C g = p.Fc C' g' → C ⊆ C' := by
    intro C C' g g' hC hC' h x hx
    have : p.V x (σr cs g (p.ll x)) ∈ p.Fc C' g' := by rw [← h]; exact mem_image_of_mem _ hx
    obtain ⟨y, hy, h3⟩ := mem_image.1 this
    rw [← ((V_win p (hC' y hy) (hC x hx) _ _).1 h3).1]; exact hy
  have hCf : ∀ f, ∃ C : Finset (ℤ × B), f ∈ FF → p.Win C ∧ p.Cm C ∧ p.Stb k l A C ∧ ∃ g, f = p.Fc C g := by
    intro f
    by_cases hf : f ∈ FF
    · obtain ⟨C, g, h1, h3, h4, h5⟩ := hdata f hf; exact ⟨C, fun _ => ⟨h1, h3, h5, g, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hf⟩
  choose cC hcC using hCf
  let ph : Finset (FUSS.FussVtx B) → Fin A → Finset W := fun f j => p.FP (cC f) j
  have hmaps : ∀ f ∈ FF, ph f ∈ Fintype.piFinset (fun j : Fin A => Ss τ (Ts χ j)) := by
    intro f hf
    obtain ⟨h1, _, h4, _⟩ := hcC f hf
    rw [Fintype.mem_piFinset]
    intro j
    rw [Ss, mem_filter, mem_powerset]
    exact ⟨FP_sub h1 j, FP_stab S h1 h4 j.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Fintype.mem_piFinset] at hX
  have hX' : ∀ j, X j ⊆ Ts χ j ∧ Stab τ (X j) := fun j => by have := hX j; rwa [Ss, mem_filter, mem_powerset] at this
  obtain ⟨e1, e2, _⟩ := CX_prod (p := p) hL h2 S fun j => (hX' j).1
  have hΓ := CX_cm (p := p) hL h2 S fun j => (hX' j).1
  set C := p.CX l A (XN X) with hC
  set P := rpr (fun j => pi (X j)) with hP
  have hW : p.Win C := CX_win _
  have hst : p.Stb k l A C := CX_stb S fun i hi => by rw [XN_lt hi]; exact (hX' _).2
  have hAL := S.leL
  have hFL : ∀ j : Fin A, p.FP C j = X j := fun j => by
    rw [hC, FP_CX hL h2 S (fun i hi => by rw [XN_lt hi]; exact (hX' _).1) (by have := j.2; omega), Ex_lt j.2, XN_lt j.2]
  have hback : ∀ f ∈ FF, ph f = X → p.Cm C ∧ ∃ u, f = p.Fc C u := by
    intro f hf hfX
    obtain ⟨h1, h3, h4, u, h5⟩ := hcC f hf
    have : C = cC f := CX_FP S h1 h4 fun i hi => by rw [XN_lt hi, ← hfX]
    rw [this]; exact ⟨h3, u, h5⟩
  by_cases hG : p.Cm C
  · have hG' := hΓ.mp hG
    rw [if_pos hG'.1]
    unfold Nw
    rw [if_pos hG'.2]
    set x := (qprod (cox χ ^ l)⁻¹ r P)⁻¹ * cox χ with hx
    set U : Finset W := univ.filter fun u => u⁻¹ * w⁻¹ * u * ((cox χ ^ l)⁻¹⁻¹ * P)⁻¹ ∈ Par cs x with hU
    have hPτ : τ * P * τ⁻¹ = P := by
      rw [hP, ← rpr_conj]; congr 1; funext j
      rw [← pi_conj (X j) (fun s hs t ht => slice_comm hL h2 j s ((hX' j).1 hs) t ((hX' j).1 ht)) τ, (stab_iff τ _).1 (hX' j).2]
    have hcomm : Commute ((cox χ ^ l)⁻¹⁻¹ * P) x := mult_comm (l := l) hac har hPτ
    have hfixu : ∀ u, (p.Fc C u).image T = p.Fc C u ↔ u ∈ U := by
      intro u
      rw [fixed_iff hL h2 S hW hG u w, e1, e2, hU, mem_filter, and_iff_right hst, and_iff_right (mem_univ _), inv_inv, ← hx]
      rw [inv_inv] at hcomm
      set Bi := cox χ ^ l * P
      rw [← Subgroup.inv_mem_iff, Par_conj cs Bi x, hcomm.eq, mul_inv_cancel_right]
      rw [show Bi * (u⁻¹ * w * u * Bi)⁻¹ * Bi⁻¹ = u⁻¹ * w⁻¹ * u * Bi⁻¹ by group]
    have hPh : ∀ u v, p.Fc C v = p.Fc C u ↔ u⁻¹ * v ∈ Par cs x := by
      intro u v
      have h5 := stab hL h2 hW hG (u⁻¹ * v)
      rw [e2] at h5
      rw [h5]
      have hpt : ∀ y : B →₀ ℝ, σr cs (u⁻¹ * v) y = y ↔ σr cs v y = σr cs u y := by
        intro y
        rw [F16.Glue.geometricRepresentation_mul_apply]
        constructor
        · intro h; conv_rhs => rw [← h]
          rw [F16.Glue.geometricRepresentation_apply_inv_apply]
        · intro h; rw [h, F16.Glue.geometricRepresentation_inv_apply_apply]
      constructor
      · intro h y hy
        rw [hpt]
        have h6 : p.V y (σr cs v (p.ll y)) ∈ p.Fc C u := by rw [← h]; exact mem_image_of_mem _ hy
        obtain ⟨z, hz, h7⟩ := mem_image.1 h6
        obtain ⟨h8, h9⟩ := (V_win p (hW z hz) (hW y hy) _ _).1 h7
        rw [h9, h8]
      · intro h
        exact image_congr fun y hy => congrArg (p.V y) ((hpt _).1 (h y hy))
    have hset : FF.filter (fun f => ph f = X) = U.image (p.Fc C) := by
      ext f
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨h3, h4⟩
        obtain ⟨_, u, rfl⟩ := hback f h3 h4
        exact ⟨u, (hfixu u).mp (mem_filter.mp h3).2, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        have h3 : p.Fc C u ∈ FF := mem_filter.2 ⟨(p.faces _).2 ⟨C, u, hW, hG, rfl⟩, (hfixu u).2 hu⟩
        refine ⟨h3, ?_⟩
        obtain ⟨h4, _, _, u', h5⟩ := hcC _ h3
        have h6 : cC (p.Fc C u) = C := subset_antisymm (huniq _ _ _ _ h4 hW h5.symm) (huniq _ _ _ _ hW h4 h5)
        funext j
        change p.FP (cC (p.Fc C u)) j = X j
        rw [h6, hFL]
    have hval : ∀ f ∈ U.image (p.Fc C), (-1 : ℚ) ^ orbN T f = ∏ j, sg τ (X j) := by
      intro f hf
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hf
      rw [orbit_count hL h2 S hW hG ((hfixu u).mpr hu), ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [hFL]; rfl
    have hcount := card_coset (Par cs x) U (p.Fc C) (fun u _ v => hPh u v) (by
      intro u hu v hv
      rw [← hfixu] at hu ⊢
      rw [(hPh u v).mpr hv]; exact hu)
    have hne : (Nat.card (Par cs x) : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have hfc : fixCount (Par cs) w⁻¹ x ((cox χ ^ l)⁻¹⁻¹ * P) = U.card := by unfold fixCount; rw [hU]
    rw [hset, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm, hfc, hcount]
    congr 1
    push_cast
    rw [mul_div_assoc, div_self hne, mul_one]
    congr!
  · have hset : FF.filter (fun f => ph f = X) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro s hs h; exact hG (hback s hs h).1
    rw [hset, sum_empty]
    symm
    apply mul_eq_zero_of_right
    split_ifs with h
    · unfold Nw; rw [if_neg fun h' => hG (hΓ.mpr ⟨h, h'⟩)]
    · rfl

end PM

end N3Mixed

namespace N3Mixed

open Finset F1 F16 F48 RT Conj86

open scoped Classical

section Pow

variable {X : Type} {T T' : X → X} {f : Finset X}

theorem it_img (h : f.image T = f) (n : ℕ) : f.image T^[n] = f := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ', ← image_image, ih, h]

theorem pow_it {n : ℕ} (h : f.image T = f) (hn : ∀ v ∈ f, T v = T'^[n] v) (a : ℕ) : ∀ v ∈ f, T^[a] v = T'^[n * a] v := by
  intro v hv
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', hn _ (it_mem h a hv), ih, ← Function.iterate_add_apply, Nat.mul_succ, add_comm]

theorem fix_congr {u n : ℕ} (hu : ∀ v ∈ f, T' v = T^[u] v) (hn : ∀ v ∈ f, T v = T'^[n] v) : f.image T = f ↔ f.image T' = f := by
  constructor
  · intro h; rw [image_congr (fun v hv => hu v hv)]; exact it_img h u
  · intro h; rw [image_congr (fun v hv => hn v hv)]; exact it_img h n

theorem orb_pow {u n : ℕ} (hu : ∀ v ∈ f, T' v = T^[u] v) (hn : ∀ v ∈ f, T v = T'^[n] v) (h : f.image T = f) : orbN T f = orbN T' f := by
  have h' := (fix_congr hu hn).1 h
  refine orbN_congr h h' fun v hv y => ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩; exact ⟨n * a, (pow_it h hn a v hv).symm⟩
  · rintro ⟨a, rfl⟩; exact ⟨u * a, (pow_it h' hu a v hv).symm⟩

end Pow

variable {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Fintype W]

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

variable {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ} (p : PM cs χ m)

namespace PM

theorem Tv (k : ℕ) {x : ℤ × B} (hx : p.P x) (g w : W) :
    FUSSRAY.rotT χ m (k, w) (p.V x (σr cs g (p.ll x))) = p.V (p.up^[k] x) (σr cs (w * g) (p.ll (p.up^[k] x))) := by
  unfold FUSSRAY.rotT; dsimp only; rw [p.V_act x hx, V_upk p k hx]

/-- the vertices of the place model -/
def VS (v : FUSS.FussVtx B) : Prop := ∃ x g, p.P x ∧ v = p.V x (σr cs g (p.ll x))

theorem T_it (k : ℕ) (w : W) (n : ℕ) {v : FUSS.FussVtx B} (hv : p.VS v) : (FUSSRAY.rotT χ m (k, w))^[n] v = FUSSRAY.rotT χ m (k * n, w ^ n) v := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  induction n with
  | zero => rw [Tv p _ hx]; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Tv p _ hx, Tv p _ (upk p _ hx).1, Tv p _ hx, ← Function.iterate_add_apply, pow_succ', mul_assoc]
    congr 2 <;> ring_nf

theorem up_period {x : ℤ × B} (hx : p.P x) (g : W) :
    p.V (p.up^[m * χ.order + 2] x) (σr cs g (p.ll (p.up^[m * χ.order + 2] x))) = p.V x (σr cs g (p.ll x)) := by
  obtain ⟨h1, h2, h3⟩ := upk p (m * χ.order + 2) hx
  have hc : cox χ ^ (-(χ.order : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast, inv_eq_one]; exact pow_orderOf_eq_one _
  have e : p.sh (-(χ.order : ℤ)) (p.up^[m * χ.order + 2] x) = x := by
    refine p.s_inj _ _ (p.sh_P _ _ h1) hx ?_ ?_
    · rw [p.sh_t, h2]; push_cast; ring
    · have := s_sh p (-(χ.order : ℤ)) h1
      rw [hc, h3] at this
      unfold s at this
      rw [this]; group
  rw [V_sh p (-(χ.order : ℤ)) h1, e, hc, inv_one, mul_one]

theorem T_period (k n : ℕ) (w : W) {v : FUSS.FussVtx B} (hv : p.VS v) : FUSSRAY.rotT χ m (k + n * (m * χ.order + 2), w) v = FUSSRAY.rotT χ m (k, w) v := by
  obtain ⟨x, g, hx, rfl⟩ := hv
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, Tv p _ hx, Tv p _ hx, Nat.succ_mul, show k + (n * (m * χ.order + 2) + (m * χ.order + 2)) = (m * χ.order + 2) + (k + n * (m * χ.order + 2)) by ring,
      Function.iterate_add_apply, up_period p (upk p _ hx).1]

theorem face_VS {f : Finset (FUSS.FussVtx B)} (hf : f ∈ P1OF.cpfL cs χ m) : ∀ v ∈ f, p.VS v := by
  obtain ⟨C, g, hC, _, rfl⟩ := (p.faces f).1 hf
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
  exact ⟨x, g, (hC x hx).1, rfl⟩

include p in
/-- **the signed count of the fixed faces, every exponent** -/
theorem count_all (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order) (hNC : NC cs χ (eigD cs)) (k : ℕ) (w : W) :
    ∑ f ∈ (P1OF.cpfL cs χ m).filter (fun f => f.image (FUSSRAY.rotT χ m (k, w)) = f), (-1 : ℚ) ^ orbN (FUSSRAY.rotT χ m (k, w)) f =
      (1 - ((m : ℚ) * χ.order + 2)) ^ eigD cs w⁻¹ (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) := by
  set L := m * χ.order + 2 with hL'
  have hL0 : 0 < L := by omega
  have how : 0 < orderOf w := orderOf_pos w
  obtain ⟨u, l, r, A, hu, S⟩ := exists_multM χ.order m k (L * orderOf w) (by omega) (Nat.mul_pos hL0 how) (Dvd.intro _ rfl)
  have hN1 : 1 < L * orderOf w := by have := Nat.le_mul_of_pos_right L how; omega
  obtain ⟨n, -, hn⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hN1
  set k' := u * k + (m * χ.order + 2) with hk'
  set T := FUSSRAY.rotT χ m (k, w) with hT
  set T' := FUSSRAY.rotT χ m (k', w ^ u) with hT'
  have h1 : ∀ v, p.VS v → T' v = T^[u] v := by
    intro v hv
    rw [hT', hk', T_it p k w u hv, mul_comm u k]
    have := T_period p (k * u) 1 (w ^ u) hv; rwa [one_mul] at this
  have h3 : ∀ v, p.VS v → T v = T'^[n] v := by
    intro v hv
    have h4 : u * n = L * orderOf w * (u * n / (L * orderOf w)) + 1 := by rw [← hn]; exact (Nat.div_add_mod _ _).symm
    set q := u * n / (L * orderOf w)
    have e1 : w ^ (u * n) = w := by rw [h4, pow_succ, mul_assoc, mul_comm L, mul_assoc, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    have e2 : k' * n = k + (k * (orderOf w * q) + n) * L := by
      rw [hk', ← hL', add_mul, mul_right_comm, h4]; ring
    rw [hT', T_it p k' (w ^ u) n hv, ← pow_mul, e1, e2, T_period p _ _ _ hv]
  have e : ∑ f ∈ (P1OF.cpfL cs χ m).filter (fun f => f.image T = f), (-1 : ℚ) ^ orbN T f =
      ∑ f ∈ (P1OF.cpfL cs χ m).filter (fun f => f.image T' = f), (-1 : ℚ) ^ orbN T' f := by
    refine Finset.sum_congr ?_ ?_
    · refine filter_congr fun f hf => fix_congr (fun v hv => h1 v (face_VS p hf v hv)) fun v hv => h3 v (face_VS p hf v hv)
    · intro f hf
      obtain ⟨hf, hf'⟩ := mem_filter.1 hf
      have hf2 := (fix_congr (fun v hv => h1 v (face_VS p hf v hv)) fun v hv => h3 v (face_VS p hf v hv)).2 hf'
      rw [orb_pow (fun v hv => h1 v (face_VS p hf v hv)) (fun v hv => h3 v (face_VS p hf v hv)) hf2]
  rw [e, hT', sum_sectors p hL h2 S (w ^ u), sector_sum hL h2 hNC _ S.hr S.modA S.modl]
  set μ := Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)) with hμ
  have hLc : ((m : ℂ) * χ.order + 2) ≠ 0 := by exact_mod_cast hL0.ne'
  have hμL : μ ^ L = 1 := by
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by rw [hL']; push_cast; field_simp⟩
  have he : Complex.exp (2 * Real.pi * Complex.I * (l * r + 1 : ℕ) / (r * χ.order)) = μ ^ u := by
    have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast S.hr.ne'
    have h6 : (χ.order : ℂ) ≠ 0 := by exact_mod_cast (show χ.order ≠ 0 by omega)
    have h7 : ((m : ℂ) * χ.order + 2) * (l * r + 1) = r * χ.order * (u * k + (m * χ.order + 2)) := by
      have h8 : (m * χ.order + 2) * (l * r + 1) = r * χ.order * (u * k + (m * χ.order + 2)) := by
        have h9 := S.hk
        calc (m * χ.order + 2) * (l * r + 1) = r * (l * (m * χ.order + 2)) + (m * χ.order + 2) := by ring
          _ = r * (l * (m * χ.order + 2) + A) := by rw [← S.hrA]; ring
          _ = _ := by rw [← h9]; ring
      exact_mod_cast h8
    rw [hμ, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    have h10 : ((l * r + 1 : ℕ) : ℂ) / (r * χ.order) = (u * k) / (m * χ.order + 2) + 1 := by
      rw [div_add_one hLc, div_eq_div_iff (mul_ne_zero h5 h6) hLc]; push_cast; linear_combination h7
    calc _ = 2 * Real.pi * Complex.I * (((l * r + 1 : ℕ) : ℂ) / (r * χ.order)) := by ring
      _ = _ := by rw [h10]; push_cast; ring
  rw [he, ← inv_pow, eigD_gal cs w⁻¹ μ u (L * orderOf w) (by rw [pow_mul, hμL, one_pow])
    (by rw [inv_pow, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, inv_one]) hu]
  congr 1
  have : (r : ℚ) * A = m * χ.order + 2 := by exact_mod_cast S.hrA
  rw [this]

end PM

section Dim

variable {cs' : CoxeterSystem M W}

open scoped TensorProduct

noncomputable def thE (B : Type) : (ℂ ⊗[ℝ] (B →₀ ℝ)) ≃ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) :=
  (TensorProduct.congr Complex.equivRealProdLm (LinearEquiv.refl ℝ (B →₀ ℝ))) ≪≫ₗ
    ((TensorProduct.prodLeft ℝ ℝ ℝ ℝ (B →₀ ℝ)) ≪≫ₗ
      (LinearEquiv.prodCongr (TensorProduct.lid ℝ (B →₀ ℝ)) (TensorProduct.lid ℝ (B →₀ ℝ))))

theorem thE_tmul (c : ℂ) (v : B →₀ ℝ) : thE B (c ⊗ₜ[ℝ] v) = (c.re • v, c.im • v) := by
  unfold thE
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  rfl

theorem thE_w (w : W) (x : ℂ ⊗[ℝ] (B →₀ ℝ)) : thE B (LinearMap.baseChange ℂ (σr cs w) x) = FUSSRAY.wL cs w (thE B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c v =>
    rw [LinearMap.baseChange_tmul, thE_tmul, thE_tmul]
    unfold FUSSRAY.wL
    rw [LinearMap.prodMap_apply, map_smul, map_smul]

theorem thE_mul (θ : ℝ) (x : ℂ ⊗[ℝ] (B →₀ ℝ)) : thE B (Complex.exp (θ * Complex.I) • x) = ROTCM.rotL B θ (thE B x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, map_add, hx, hy]
  | tmul c v =>
    rw [TensorProduct.smul_tmul', thE_tmul, thE_tmul, ROTCM.rotL_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    simp only [smul_smul, sub_smul, add_smul]
    rw [Prod.mk.injEq]
    exact ⟨rfl, add_comm _ _⟩

theorem mem_eigT (k : ℕ) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)) :
    z ∈ FUSSRAY.eigS χ m ⊤ {(k, w)} ↔ FUSSRAY.wL cs w z = ROTCM.rotL B (2 * Real.pi * (k : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)) z := by
  unfold FUSSRAY.eigS
  rw [Submodule.mem_inf, Submodule.mem_prod]
  simp [Submodule.mem_iInf, sub_eq_zero]

theorem finrank_eigS (k : ℕ) (w : W) : Module.finrank ℝ (FUSSRAY.eigS χ m ⊤ {(k, w)}) =
    2 * eigD cs w (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) := by
  have hμ : Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2)) =
      Complex.exp (((2 * Real.pi * (k : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [hμ]
  unfold eigD
  set E := Module.End.eigenspace (LinearMap.baseChange ℂ (σr cs w)) (Complex.exp (((2 * Real.pi * (k : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) : ℝ) : ℂ) * Complex.I)) with hE
  have e : (FUSSRAY.eigS χ m ⊤ {(k, w)}).comap (thE B : _ →ₗ[ℝ] _) = E.restrictScalars ℝ := by
    ext x
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, hE, Module.End.mem_eigenspace_iff, mem_eigT, LinearEquiv.coe_coe, ← thE_w, ← thE_mul,
      (thE B).injective.eq_iff]
  have h1 := (LinearEquiv.ofSubmodule' (thE B) (FUSSRAY.eigS χ m ⊤ {(k, w)})).finrank_eq
  rw [e] at h1
  rw [← h1, ← Complex.finrank_real_complex]
  exact (Module.finrank_mul_finrank ℝ ℂ E).symm

/-- complex conjugation -/
noncomputable def cjE (B : Type) : ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] ((B →₀ ℝ) × (B →₀ ℝ)) := LinearEquiv.prodCongr (LinearEquiv.refl ℝ _) (LinearEquiv.neg ℝ)

theorem cjE_apply (z : (B →₀ ℝ) × (B →₀ ℝ)) : cjE B z = (z.1, -z.2) := rfl

theorem eig_inv (k : ℕ) (w : W) : Module.finrank ℝ (FUSSRAY.eigS χ m ⊤ {(k, w⁻¹)}) = Module.finrank ℝ (FUSSRAY.eigS χ m ⊤ {(k, w)}) := by
  have e : (FUSSRAY.eigS χ m ⊤ {(k, w)}).comap (cjE B : _ →ₗ[ℝ] _) = FUSSRAY.eigS χ m ⊤ {(k, w⁻¹)} := by
    ext z
    rw [Submodule.mem_comap, mem_eigT, mem_eigT, LinearEquiv.coe_coe]
    set θ := 2 * Real.pi * (k : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2)
    have h1 : ∀ y : (B →₀ ℝ) × (B →₀ ℝ), FUSSRAY.wL cs w (cjE B y) = cjE B (FUSSRAY.wL cs w y) := fun y => by
      unfold FUSSRAY.wL; simp only [cjE_apply, LinearMap.prodMap_apply, map_neg]
    have h2 : ∀ y : (B →₀ ℝ) × (B →₀ ℝ), ROTCM.rotL B θ (cjE B y) = cjE B (ROTCM.rotL B (-θ) y) := fun y => by
      simp only [cjE_apply, ROTCM.rotL_apply, Real.cos_neg, Real.sin_neg, Prod.mk.injEq]
      constructor <;> module
    have h3 : ∀ y, FUSSRAY.wL cs w⁻¹ (FUSSRAY.wL cs w y) = y := fun y => by
      unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply, F16.Glue.geometricRepresentation_inv_apply_apply]
    have h3' : ∀ y, FUSSRAY.wL cs w (FUSSRAY.wL cs w⁻¹ y) = y := fun y => by
      unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply, F16.Glue.geometricRepresentation_apply_inv_apply]
    have h4 : ∀ (v : W) (φ : ℝ) y, FUSSRAY.wL cs v (ROTCM.rotL B φ y) = ROTCM.rotL B φ (FUSSRAY.wL cs v y) := fun v φ y => by
      unfold FUSSRAY.wL; simp only [LinearMap.prodMap_apply, ROTCM.rotL_apply, map_sub, map_add, map_smul]
    have h5 : ∀ y, ROTCM.rotL B θ (ROTCM.rotL B (-θ) y) = y := fun y => by
      rw [← ROTCM.rotL_add, add_neg_cancel]; simp [ROTCM.rotL_apply]
    have h5' : ∀ y, ROTCM.rotL B (-θ) (ROTCM.rotL B θ y) = y := fun y => by
      rw [← ROTCM.rotL_add, neg_add_cancel]; simp [ROTCM.rotL_apply]
    rw [h1, h2, (cjE B).injective.eq_iff]
    constructor
    · intro h; have := congrArg (fun y => ROTCM.rotL B θ (FUSSRAY.wL cs w⁻¹ y)) h
      rw [h3, h4, h5] at this; exact this.symm
    · intro h; have := congrArg (fun y => ROTCM.rotL B (-θ) (FUSSRAY.wL cs w y)) h
      rw [h3', h4, h5'] at this; exact this.symm
  have h1 := (LinearEquiv.ofSubmodule' (cjE B) (FUSSRAY.eigS χ m ⊤ {(k, w)})).finrank_eq
  rwa [e] at h1

theorem eigD_inv (k : ℕ) (w : W) : eigD cs w⁻¹ (Complex.exp (2 * Real.pi * Complex.I * k / ((m : ℂ) * χ.order + 2))) =
    Module.finrank ℝ (FUSSRAY.eigS χ m ⊤ {(k, w)}) / 2 := by
  rw [← eig_inv, finrank_eigS]; omega

end Dim

end N3Mixed

namespace N3Mixed

open Finset F1 F16 F48 RT Conj86

open scoped Classical

open FUSSPL FUSSRAY

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite

/-- the group of a factor is a finite type -/
@[instance_reducible] noncomputable def fG (Q : F18.CoxFactor) : Fintype Q.G := Fintype.ofFinite Q.G

attribute [local instance] fG

section Build

open F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux ROTCM

variable (Q : F18.CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ) {m : ℕ} (hm : 1 ≤ m)

/-- the change of frame -/
noncomputable def kp : Q.G := Q.chi.prod true

noncomputable def dd (x : ℤ × Q.B) : Q.B →₀ ℝ := grp Q (kp Q) (dq Q x)

noncomputable def ll (x : ℤ × Q.B) : Q.B →₀ ℝ := grp Q (kp Q) (lq Q x)

theorem kp_sq : kp Q * kp Q = 1 := F44.Bridge.prod_mul_self Q.cs Q.chi true

include hχ in
theorem cox_eq : cox χ = Q.chi.prod false * Q.chi.prod true := by
  change χ.prod true * χ.prod false = _
  rw [pr_J Q hχ, pr_K Q hχ]

include hχ in
theorem kp_gam (k : ℤ) : kp Q * (Q.chi.prod true * Q.chi.prod false) ^ k = cox χ ^ k * kp Q := by
  have h : kp Q * (Q.chi.prod true * Q.chi.prod false) * (kp Q)⁻¹ = cox χ := by
    rw [cox_eq Q hχ]
    have h1 : (kp Q)⁻¹ = kp Q := inv_eq_of_mul_eq_one_right (kp_sq Q)
    rw [h1]; unfold kp
    have h2 := kp_sq Q; unfold kp at h2
    rw [← mul_assoc (Q.chi.prod true) (Q.chi.prod true), h2, one_mul]
  rw [← h, conj_zpow]; group

theorem ll_grp (g : Q.G) (x : ℤ × Q.B) : grp Q g (ll Q x) = grp Q (g * kp Q) (lq Q x) := by unfold ll; rw [grp_mul]

theorem lq_ll (g : Q.G) (x : ℤ × Q.B) : grp Q g (lq Q x) = grp Q (g * kp Q) (ll Q x) := by
  rw [ll_grp, mul_assoc, kp_sq, mul_one]

include hχ in
theorem dd_step (x : ℤ × Q.B) : dd Q (x.1 + 2, x.2) = grp Q (cox χ) (dd Q x) := by
  unfold dd
  rw [d_gam, ← grp_mul, ← grp_mul]
  have := kp_gam Q hχ 1; rw [zpow_one, zpow_one] at this; rw [this]

include hχ in
theorem ll_step (x : ℤ × Q.B) : ll Q (x.1 + 2, x.2) = grp Q (cox χ) (ll Q x) := by
  unfold ll
  rw [l_gam, ← grp_mul, ← grp_mul]
  have := kp_gam Q hχ 1; rw [zpow_one, zpow_one] at this; rw [this]

theorem dq_root (x : ℤ × Q.B) : dd Q x ∈ roots Q.cs := by
  unfold dd dq
  exact F16.Glue.geometricRepresentation_mem_roots Q.cs _ (F16.Glue.geometricRepresentation_mem_roots Q.cs _ (F16.Glue.simpleRoot_mem_roots Q.cs x.2))

theorem dd_zero {i : Q.B} (h : PlQ Q (0, i)) : dd Q (0, i) = -simpleRoot i := by
  unfold dd dq
  have h1 : FZ Q (0 : ℤ) = 1 := by unfold FZ; simp
  dsimp only
  rw [h1, ← grp_mul, mul_one]
  exact col_simple Q (by unfold PlQ at h; simpa using h)

theorem dd_one (i : Q.B) : dd Q (1, i) = simpleRoot i := by
  unfold dd dq
  have h1 : FZ Q (1 : ℤ) = Q.chi.prod true := by unfold FZ; simp
  dsimp only
  rw [h1, ← grp_mul]
  have h2 := kp_sq Q; unfold kp at h2 ⊢
  rw [h2]; exact F16.Glue.geometricRepresentation_one_apply Q.cs _

include hχ in
theorem Pl_col (x : ℤ × Q.B) : PlQ Q x ↔ χ.colour x.2 = decide (x.1 % 2 = 1) := by
  unfold PlQ
  rw [hχ]
  change (!χ.colour x.2) = _ ↔ _
  rcases Int.emod_two_eq_zero_or_one x.1 with h | h <;> rw [h] <;> cases χ.colour x.2 <;> decide

theorem Pl_step (t : ℤ) (i : Q.B) : PlQ Q (t + 2, i) ↔ PlQ Q (t, i) := by
  unfold PlQ; dsimp only; rw [show (t + 2) % 2 = t % 2 by omega]

variable (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order)

include hχ hL h2 in
theorem s_mem' : ∀ (t : ℕ) (i : Q.B), PlQ Q (t, i) → rootRefl Q.cs (dd Q (t, i)) ∈ Ts χ t
  | 0, i, h => by
    have h' : PlQ Q ((0 : ℤ), i) := by simpa using h
    rw [mem_Ts_lev hL h2 (by omega)]
    refine ⟨-simpleRoot i, (Levels.mem_lev_zero_iff χ _).mpr ⟨i, ?_, rfl⟩, ?_⟩
    · have := (Pl_col Q hχ _).1 h'; simpa using this
    · rw [Nat.cast_zero, dd_zero Q h']
  | 1, i, h => by
    have h' : PlQ Q ((1 : ℤ), i) := by simpa using h
    rw [mem_Ts_lev hL h2 (by omega)]
    refine ⟨simpleRoot i, (Levels.mem_lev_one_iff χ _).mpr ⟨i, ?_, rfl⟩, ?_⟩
    · have := (Pl_col Q hχ _).1 h'; simpa using this
    · rw [Nat.cast_one, dd_one Q]
  | t + 2, i, h => by
    push_cast at h ⊢
    have h1 := s_mem' t i ((Pl_step Q t i).1 h)
    rw [← Ts_conj_c hL h2, mem_image]
    refine ⟨_, h1, ?_⟩
    have h3 := dd_step Q hχ (t, i)
    dsimp only at h3
    rw [h3]
    exact (RootApi.rootRefl_conj Q.cs (dq_root Q _) _).symm

include hχ hL h2 in
theorem s_sur' : ∀ (t : ℕ), ∀ s ∈ Ts χ t, ∃ i : Q.B, PlQ Q (t, i) ∧ rootRefl Q.cs (dd Q (t, i)) = s
  | 0, s, h => by
    rw [mem_Ts_lev hL h2 (by omega)] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨i, hi, rfl⟩ := (Levels.mem_lev_zero_iff χ a).mp ha
    have h1 : PlQ Q ((0 : ℤ), i) := (Pl_col Q hχ _).2 (by simpa using hi)
    exact ⟨i, by simpa using h1, by rw [Nat.cast_zero, dd_zero Q h1]⟩
  | 1, s, h => by
    rw [mem_Ts_lev hL h2 (by omega)] at h
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨i, hi, rfl⟩ := (Levels.mem_lev_one_iff χ a).mp ha
    have h1 : PlQ Q ((1 : ℤ), i) := (Pl_col Q hχ _).2 (by simpa using hi)
    exact ⟨i, by simpa using h1, by rw [Nat.cast_one, dd_one Q]⟩
  | t + 2, s, h => by
    rw [← Ts_conj_c hL h2, mem_image] at h
    obtain ⟨s', hs', rfl⟩ := h
    obtain ⟨i, h1, rfl⟩ := s_sur' t s' hs'
    refine ⟨i, by push_cast; exact (Pl_step Q t i).2 h1, ?_⟩
    push_cast
    have h3 := dd_step Q hχ (t, i)
    dsimp only at h3
    rw [h3]
    exact RootApi.rootRefl_conj Q.cs (dq_root Q _) _

theorem simple_ne_neg (i j : Q.B) : (simpleRoot i : Q.B →₀ ℝ) ≠ -simpleRoot j := by
  intro h
  have h1 := congrArg (bf Q (om Q i)) h
  rw [bf_comm, bf_om, if_pos rfl, bf_neg, bf_comm, bf_om] at h1
  split_ifs at h1 <;> norm_num at h1

theorem simple_inj' {i j : Q.B} (h : (simpleRoot i : Q.B →₀ ℝ) = simpleRoot j) : i = j := by
  by_contra hne
  have h1 := congrArg (bf Q (om Q i)) h
  rw [bf_comm, bf_om, if_pos rfl, bf_comm, bf_om, if_neg (Ne.symm hne)] at h1
  norm_num at h1

/-- the place model -/
noncomputable def pm : PM Q.cs χ m where
  P := PlQ Q
  dd := dd Q
  ll := ll Q
  V := VV Q χ m
  sh := shQ Q m
  up := fun x => (x.1 + hh Q, pe Q x.2)
  root := fun x _ => dq_root Q x
  xv_d := by
    intro x hx
    rw [F44.Bridge.xv_eq_iff]
    have h1 := ll_step Q hχ x
    have h3 : dd Q x = ll Q x - ll Q (x.1 + 2, x.2) := by
      unfold dd ll; rw [d_l Q hx, map_sub]
    rw [h3, h1]; rfl
  sh_t := by intro k x; rw [sh_fst, hh_order Q hχ]
  sh_zero := sh_zero Q
  sh_P := fun k x hx => sh_pl Q hx k
  sh_d := by
    intro k x
    unfold dd
    rw [sh_d, sgv_map, ← grp_mul, kp_gam Q hχ]
    exact congrArg (sgv (m * k)) (grp_mul Q _ _ _)
  sh_l := by
    intro k x
    unfold ll
    rw [sh_l, sgv_map, ← grp_mul, kp_gam Q hχ]
    exact congrArg (sgv (m * k)) (grp_mul Q _ _ _)
  up_t := by intro x; dsimp only; rw [hh_order Q hχ]
  up_P := fun x hx => up_pl Q hx
  up_d := by intro x; unfold dd; rw [up_d, map_neg]
  up_l := by intro x; unfold ll; rw [up_l, map_neg]
  s_inj := by
    rintro ⟨t, i⟩ ⟨t', j⟩ _ _ ht hs
    dsimp only at ht; subst ht
    have h : dd Q (t, i) = dd Q (t, j) ∨ dd Q (t, i) = -dd Q (t, j) := RootApi.rootRefl_inj Q.cs (dq_root Q _) (dq_root Q _) hs
    have h3 : ∀ x y : Q.B →₀ ℝ, grp Q (kp Q) (grp Q (FZ Q t) x) = grp Q (kp Q) (grp Q (FZ Q t) y) → x = y := fun x y h =>
      grp_inj Q _ (grp_inj Q _ h)
    rcases h with h | h
    · exact congrArg (Prod.mk t) (simple_inj' Q (h3 _ _ h))
    · exact absurd (h3 _ (-simpleRoot j) (h.trans (by unfold dd dq; rw [map_neg, map_neg]))) (simple_ne_neg Q i j)
  s_mem := by
    rintro ⟨t', i⟩ hx t ht
    dsimp only at ht; subst ht
    exact s_mem' Q hχ hL h2 t i hx
  s_sur := by
    intro t s hs
    obtain ⟨i, h1, h3⟩ := s_sur' Q hχ hL h2 t s hs
    exact ⟨(t, i), h1, rfl, h3⟩
  orth := by
    rintro ⟨t, i⟩ ⟨t', j⟩ _ _ ht hne
    dsimp only at ht; subst ht
    change bf Q (dd Q (t, i)) (ll Q (t, j)) = 0
    unfold dd ll dq lq
    rw [bf_grp, bf_grp, bf_om, if_neg (fun h => hne (congrArg (Prod.mk t) h))]
  V_eq := by
    intro x x' hx hx' g g'
    have h := VV_fib Q hχ hm hx hx' (g * kp Q) (g' * kp Q)
    rw [← ll_grp, ← ll_grp] at h
    exact h
  V_act := by
    intro x hx g w
    have h := (VV_grp Q hχ hm hx (g * kp Q)).1 w
    rw [← ll_grp, ← grp_mul] at h
    exact h
  V_R := by
    intro x hx g
    have h := (VV_grp Q hχ hm hx (g * kp Q)).2.1
    rw [← ll_grp] at h
    exact h
  faces := by
    intro f
    rw [face_zero Q hχ hm f]
    have hb : ∀ x y, bf Q (dd Q x) (ll Q y) = bf Q (dq Q x) (lq Q y) := fun x y => by unfold dd ll; rw [bf_grp]
    have hc : ∀ C, CQ Q m 0 C ↔ (∀ x ∈ C, PlQ Q x ∧ 0 ≤ x.1 ∧ x.1 < (m : ℤ) * χ.order + 2) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → bf Q (dd Q x) (ll Q y) = 0 := by
      intro C
      unfold CQ
      simp only [hb, hh_order Q hχ, zero_add, Int.lt_iff_add_one_le]
      refine and_congr (forall₂_congr fun x _ => and_congr Iff.rfl (and_congr Iff.rfl ?_)) Iff.rfl
      omega
    constructor
    · rintro ⟨C, g, h1, rfl⟩
      obtain ⟨h3, h4⟩ := (hc C).1 h1
      refine ⟨C, g * kp Q, h3, h4, ?_⟩
      have e : (fun x => VV Q χ m x (grp Q g (lq Q x))) = fun x => VV Q χ m x (F16.CoxeterSystem.geometricRepresentation Q.cs (g * kp Q) (ll Q x)) :=
        funext fun x => congrArg (VV Q χ m x) (lq_ll Q g x)
      rw [e]; congr!
    · rintro ⟨C, g, h1, h3, rfl⟩
      refine ⟨C, g * kp Q, (hc C).2 ⟨h1, h3⟩, ?_⟩
      have e : (fun x => VV Q χ m x (F16.CoxeterSystem.geometricRepresentation Q.cs g (ll Q x))) = fun x => VV Q χ m x (grp Q (g * kp Q) (lq Q x)) :=
        funext fun x => congrArg (VV Q χ m x) (ll_grp Q g x)
      rw [e]; congr!

end Build

end N3Mixed

namespace N3Mixed

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

attribute [local instance] FUSS.FussVtx.linearOrder

theorem fullcount : FULLCOUNT := by
  intro B W _ _ M _ _ cs hI χ m hm w k
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  let Q' : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hI
  letI : Fintype W := fG Q
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two Q'
  have h := PM.count_all (pm Q (χ := χ) rfl hm hL h2) hL h2 (C86.nc hI χ) k w
  rw [eigD_inv] at h
  have e : cpfmOn cs χ m ⊤ = P1OF.cpfL cs χ m := by unfold cpfmOn; simp
  have h' : ((∑ t ∈ (cpfmOn cs χ m ⊤).filter (fun t => t.image (rotT χ m (k, w)) = t), (-1 : ℤ) ^ orbN (rotT χ m (k, w)) t : ℤ) : ℚ) =
      (((-((m : ℤ) * (χ.order : ℤ) + 1)) ^ (Module.finrank ℝ (eigS χ m ⊤ {(k, w)}) / 2) : ℤ) : ℚ) := by
    rw [e]
    push_cast
    refine Eq.trans ?_ (h.trans ?_)
    · congr!
    · congr 1; ring
  unfold Count
  exact_mod_cast h'

end N3Mixed

namespace N3Mixed

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

section Choice

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local notation "σr" => F16.CoxeterSystem.geometricRepresentation

local notation "bf" => F16.CoxeterMatrix.geometricForm M

local notation "V2" => ((B →₀ ℝ) × (B →₀ ℝ))

theorem wL_app (w : W) (z : V2) : wL cs w z = (σr cs w z.1, σr cs w z.2) := rfl

theorem wL_mul (a b : W) (z : V2) : wL cs (a * b) z = wL cs a (wL cs b z) := by
  simp only [wL_app, F16.Glue.geometricRepresentation_mul_apply]

theorem drop_step (u : W) (θ : ℝ) (β : B →₀ ℝ) (t : W) (ht : ∀ v, σr cs t v = v - (2 * bf β v) • β)
    (z : V2) (hz : wL cs u z = rotL B θ z) (hm : ¬ (bf β z.1 = 0 ∧ bf β z.2 = 0))
    (v : V2) (hv : wL cs (u * t) v = rotL B θ v) : bf β v.1 = 0 ∧ bf β v.2 = 0 := by
  set a := bf β v.1 with ha
  set b := bf β v.2 with hb
  have hinv : ∀ x y : B →₀ ℝ, bf (σr cs u x) (σr cs u y) = bf x y := fun x y => F16.Glue.geometricForm_geometricRepresentation cs u x y
  have hrot : ∀ x y : V2, bf (rotL B θ x).1 (rotL B θ y).1 + bf (rotL B θ x).2 (rotL B θ y).2 = bf x.1 y.1 + bf x.2 y.2 := by
    intro x y
    simp only [rotL_apply, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (bf x.1 y.1 + bf x.2 y.2) * Real.sin_sq_add_cos_sq θ
  have key : ∀ y : V2, wL cs u y = rotL B θ y → a * bf β y.1 + b * bf β y.2 = 0 := by
    intro y hy
    have h1 := hrot v y
    rw [← hv, ← hy, wL_mul] at h1
    simp only [wL_app, hinv] at h1
    rw [ht, ht] at h1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← ha, ← hb] at h1
    linarith
  have hJ : wL cs u (rotL B (Real.pi / 2) z) = rotL B θ (rotL B (Real.pi / 2) z) := by
    rw [rotL_comm, ← hz]
    simp only [wL_app, rotL_apply, map_sub, map_add, map_smul]
  have k1 := key z hz
  have k2 := key _ hJ
  rw [rotL_apply] at k2
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_sub, add_zero, map_neg] at k2
  set c := bf β z.1 with hc
  set d := bf β z.2 with hd
  have hcd : 0 < c ^ 2 + d ^ 2 := by
    rcases not_and_or.1 hm with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg d]
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg c]
  have e1 : a * (c ^ 2 + d ^ 2) = 0 := by linear_combination c * k1 - d * k2
  have e2 : b * (c ^ 2 + d ^ 2) = 0 := by linear_combination d * k1 + c * k2
  exact ⟨(mul_eq_zero.1 e1).resolve_right hcd.ne', (mul_eq_zero.1 e2).resolve_right hcd.ne'⟩

variable (E : Set W)

theorem mem_flat (y : B →₀ ℝ) : y ∈ flatOf cs E ↔ ∀ q ∈ E, σr cs q y = y := by
  unfold flatOf
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- the elements that fix each point of the flat -/
def PS : Set W := {q | ∀ y ∈ flatOf cs E, σr cs q y = y}

/-- the solutions for `u` -/
noncomputable def Sol (u : W) (θ : ℝ) : Submodule ℝ V2 := LinearMap.ker (wL cs u - rotL B θ)

theorem mem_Sol (u : W) (θ : ℝ) (z : V2) : z ∈ Sol cs u θ ↔ wL cs u z = rotL B θ z := by
  unfold Sol; rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- **one element**: some `p` in the pointwise stabilizer of the flat has all the solutions for `w p` over the flat (method of `ROTHOM.exists_one`) -/
theorem exists_p (w : W) (θ : ℝ) : ∃ p ∈ PS cs E, ∀ z : V2, wL cs (w * p) z = rotL B θ z → z.1 ∈ flatOf cs E ∧ z.2 ∈ flatOf cs E := by
  classical
  obtain ⟨X, hX⟩ : (flatOf cs E).FG := IsNoetherian.noetherian _
  have hXY : ∀ v : W, (∀ x ∈ X, σr cs v x = x) ↔ v ∈ PS cs E := by
    intro v
    constructor
    · intro h y hy
      have hsub : Submodule.span ℝ (X : Set (B →₀ ℝ)) ≤ LinearMap.eqLocus (σr cs v) LinearMap.id :=
        Submodule.span_le.2 (fun x hx => LinearMap.mem_eqLocus.2 (h x hx))
      exact LinearMap.mem_eqLocus.1 (hsub (hX ▸ hy))
    · intro h x hx
      exact h x (hX ▸ Submodule.subset_span hx)
  obtain ⟨z0, J, hJ⟩ := F53.StabApi.fix_parabolic cs X
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image (PS cs E) (fun x => Module.finrank ℝ (Sol cs (w * x) θ)) (Set.toFinite _)
    ⟨1, fun y _ => F16.Glue.geometricRepresentation_one_apply cs y⟩
  refine ⟨p, hp, ?_⟩
  intro z hz
  rw [mem_flat, mem_flat, ← forall₂_and]
  intro g hg
  by_contra hcon
  let S : Subgroup W :=
    { carrier := {v | σr cs v z.1 = z.1 ∧ σr cs v z.2 = z.2}
      mul_mem' := by
        rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
        exact ⟨by rw [F16.Glue.geometricRepresentation_mul_apply, hb1, ha1], by rw [F16.Glue.geometricRepresentation_mul_apply, hb2, ha2]⟩
      one_mem' := ⟨F16.Glue.geometricRepresentation_one_apply cs _, F16.Glue.geometricRepresentation_one_apply cs _⟩
      inv_mem' := by
        rintro a ⟨ha1, ha2⟩
        constructor
        · have := F16.Glue.geometricRepresentation_inv_apply_apply cs a z.1
          rwa [ha1] at this
        · have := F16.Glue.geometricRepresentation_inv_apply_apply cs a z.2
          rwa [ha2] at this }
  have hgPS : g ∈ PS cs E := fun y hy => (mem_flat cs E y).1 hy g hg
  have hgP : g ∈ (F16.parabolic cs (J : Set B)).map (MulAut.conj z0).toMonoidHom := (hJ g).1 ((hXY g).2 hgPS)
  have hnot : ¬ ∀ j ∈ (J : Set B), cs.simple j ∈ S.comap (MulAut.conj z0).toMonoidHom := by
    intro hall
    have h1 := (F16.Glue.parabolic_le_iff cs (J := (J : Set B)) (H := S.comap (MulAut.conj z0).toMonoidHom)).2 hall
    obtain ⟨v, hv, hvg⟩ := Subgroup.mem_map.1 hgP
    have h2 := h1 hv
    rw [Subgroup.mem_comap, hvg] at h2
    exact hcon h2
  push Not at hnot
  obtain ⟨j, hj, hjS⟩ := hnot
  have htS : z0 * cs.simple j * z0⁻¹ ∉ S := fun h => hjS (by rw [Subgroup.mem_comap]; exact h)
  have htP : z0 * cs.simple j * z0⁻¹ ∈ PS cs E := (hXY _).1 ((hJ _).2 (Subgroup.mem_map.2 ⟨cs.simple j, F16.Glue.simple_mem_parabolic cs hj, rfl⟩))
  set t := z0 * cs.simple j * z0⁻¹ with htdef
  have htv := F16.Glue.geometricRepresentation_conj_apply cs z0 j
  rw [← htdef] at htv
  set β := σr cs z0 (F16.simpleRoot j) with hβ
  have hmz : ¬ (bf β z.1 = 0 ∧ bf β z.2 = 0) := by
    rintro ⟨h1, h2⟩
    exact htS ⟨by rw [htv, h1]; simp, by rw [htv, h2]; simp⟩
  have hstep : ∀ v ∈ Sol cs (w * (p * t)) θ, bf β v.1 = 0 ∧ bf β v.2 = 0 := by
    intro v hv
    rw [mem_Sol, ← mul_assoc] at hv
    exact drop_step cs (w * p) θ β t htv z hz hmz v hv
  have hlt : Sol cs (w * (p * t)) θ < Sol cs (w * p) θ := by
    refine lt_of_le_of_ne ?_ ?_
    · intro v hv
      obtain ⟨h1, h2⟩ := hstep v hv
      rw [mem_Sol, ← mul_assoc, wL_mul, wL_app cs t, htv, htv, h1, h2] at hv
      rw [mem_Sol]
      simpa using hv
    · intro he
      exact hmz (hstep z (he ▸ (mem_Sol cs _ _ _).2 hz))
  exact absurd (hmin (p * t) fun y hy => by rw [F16.Glue.geometricRepresentation_mul_apply, htP y hy, hp y hy])
    (not_le.2 (Submodule.finrank_lt_finrank_of_lt hlt))

end Choice

/-- in a complete simplicial fan the sum of the rays determines the cone (from `ROTHOM.sub_of_zsum`) -/
theorem fan_sub {U V' ι : Type} [AddCommGroup U] [Module ℝ U] [LinearOrder ι] [DecidableEq V'] {ρ : ι → U} {Φ : Finset (Finset ι)}
    (hF : F74.IsCompleteFan ⊤ ρ Φ) {e : V' → ι} (hinj : Function.Injective e) {s s' : Finset V'} (hc : s.image e ∈ Φ) (hc' : s'.image e ∈ Φ)
    (h : ∑ v ∈ s, ρ (e v) = ∑ v ∈ s', ρ (e v)) : s ⊆ s' := by
  have e1 : ∀ t : Finset V', ∑ v ∈ t, ρ (e v) = ∑ a ∈ t.image e, (1 : ℝ) • ρ a := by
    intro t
    rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    simp
  have m1 : ∑ v ∈ s, ρ (e v) ∈ F74.coneOf ρ (s.image e) := ⟨fun _ => 1, fun _ _ => zero_le_one, e1 s⟩
  have m2 : ∑ v ∈ s, ρ (e v) ∈ F74.coneOf ρ (s'.image e) := ⟨fun _ => 1, fun _ _ => zero_le_one, h.trans (e1 s')⟩
  have m3 : ∑ v ∈ s, ρ (e v) ∈ F74.coneOf ρ (s.image e ∩ s'.image e) := by
    rw [← hF.2.2.2.1 _ hc _ hc']; exact ⟨m1, m2⟩
  obtain ⟨l, -, hl⟩ := m3
  have hli := hF.2.2.1 _ hc
  have e2 : ∑ a ∈ s.image e, (1 : ℝ) • ρ a = ∑ a ∈ s.image e, (if a ∈ s'.image e then l a else 0) • ρ a := by
    rw [← e1 s, hl, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  intro v hv
  have h3 := eq_of hli e2 (Finset.mem_image_of_mem e hv)
  by_contra hv'
  rw [if_neg] at h3
  · exact one_ne_zero h3
  · intro hh
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 hh
    exact hv' (hinj hwv ▸ hw)

attribute [local instance] FUSS.FussVtx.linearOrder

/-- the sum of the rays of a face determines the face -/
def FanP {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∀ f ∈ cpfL cs χ m, ∀ f' ∈ cpfL cs χ m, ∑ v ∈ f, ray χ m false v = ∑ v ∈ f', ray χ m false v → f ⊆ f'

section Fan

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs)

include hI in
theorem fanP_two (m : ℕ) (hm : 2 ≤ m) : FanP cs χ m := by
  obtain ⟨Φ, hΦ, -⟩ := FUSSFAN.unitProof_FUSSFAN.1 B W M cs hI χ m hm
  intro f hf f' hf' h
  letI := FUSSRED.Cop.linearOrder (κ := Bool) (V := FussVtx B)
  exact fan_sub hΦ.1 (e := FUSSRED.Cop.mk false) (fun a b hab => (FUSSRED.Cop.mk.inj hab).2) ((hΦ.2.1 false f).2 hf) ((hΦ.2.1 false f').2 hf') h

end Fan

end N3Mixed

namespace N3Mixed

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY

section Cpf

attribute [local instance] F16.CPFVtx.linearOrder

/-- a face of `CPF(W)` from a face of the cluster complex and a group element -/
theorem cpf_mem {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : Bicolouring cs) {f : Finset (B →₀ ℝ)}
    (hf : f ∈ gammaC χ) (g : W) : ∃ s ∈ cpf cs χ, ∀ v, v ∈ s ↔ ∃ a ∈ f, v = ⟨a, F16.CoxeterSystem.geometricRepresentation cs g (xv χ a)⟩ := by
  unfold cpf
  refine ⟨_, Finset.mem_image.2 ⟨(f, g), Finset.mem_product.2 ⟨hf, @Finset.mem_univ W (Fintype.ofFinite W) _⟩, rfl⟩, ?_⟩
  intro v
  rw [Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

end Cpf

section One

open Finset F48 RT Conj86 FUSSPL

open F74 F18 HXRF DIMC F16.Glue P1MK HXR3EVENAux

open scoped Classical

attribute [local instance] F18.CoxFactor.instFintype F18.CoxFactor.instDecEq F18.CoxFactor.instGroup F18.CoxFactor.instFinite fG

variable (Q : F18.CoxFactor) {χ : Bicolouring Q.cs} (hχ : Q.chi = P1MKB.swapC χ)

variable (hL : LevelsL1 χ) (h2 : 2 ≤ χ.order)

include hχ hL h2 in
/-- the label of a place of the window is in the level of its time -/
theorem dd_lev : ∀ (t : ℕ) (i : Q.B), t ≤ χ.order + 1 → PlQ Q (t, i) → dd Q (t, i) ∈ lev χ t
  | 0, i, _, h => by
    have h' : PlQ Q ((0 : ℤ), i) := by simpa using h
    rw [Nat.cast_zero, dd_zero Q h']
    exact (Levels.mem_lev_zero_iff χ _).mpr ⟨i, by have := (Pl_col Q hχ _).1 h'; simpa using this, rfl⟩
  | 1, i, _, h => by
    have h' : PlQ Q ((1 : ℤ), i) := by simpa using h
    rw [Nat.cast_one, dd_one Q]
    exact (Levels.mem_lev_one_iff χ _).mpr ⟨i, by have := (Pl_col Q hχ _).1 h'; simpa using this, rfl⟩
  | t + 2, i, ht, h => by
    push_cast at h ⊢
    have h1 := dd_lev t i (by omega) ((Pl_step Q t i).1 h)
    rw [Levels.mem_lev_add_two_iff Q.cs χ hL (by omega)]
    exact ⟨_, h1, (dd_step Q hχ (t, i)).symm⟩

/-- a vertex of `CPF(W)` as a vertex of colour 1 -/
def jv {B : Type} (v : CPFVtx B) : FussVtx B := ⟨v.root, 1, v.pt⟩

theorem jv_inj {B : Type} : Function.Injective (jv (B := B)) := by
  rintro ⟨a, p⟩ ⟨a', p'⟩ h
  obtain ⟨h1, -, h3⟩ := FussVtx.mk.inj h
  exact congrArg₂ CPFVtx.mk h1 h3

include hχ in
/-- the vertex of a place of the window at `m = 1` -/
theorem V_one {x : ℤ × Q.B} (hx : PlQ Q x) (h0 : 0 ≤ x.1) (h1 : x.1 < ((1 : ℕ) : ℤ) * χ.order + 2) (g : Q.G) :
    VV Q χ 1 x (grp Q g (ll Q x)) = jv ⟨dd Q x, grp Q g (ll Q x)⟩ := by
  have hl := labels Q hχ le_rfl hx (g * kp Q)
  rw [← ll_grp] at hl
  have hho := hh_order Q (χ := χ) hχ
  have hd : col Q true (dq Q x) = dd Q x := rfl
  rcases (show x.1 = 0 ∨ (0 < x.1 ∧ x.1 ≤ χ.order) ∨ x.1 = χ.order + 1 by push_cast at h1; omega) with h | h | h
  · rw [hl.1 h, hd]; rfl
  · rw [hl.2.1 1 le_rfl le_rfl (by push_cast; omega) (by push_cast; rw [hho]; omega), hd]
    rw [sgv_even (by simp), sgv_even (by simp)]; rfl
  · rw [hl.2.2 (by push_cast; rw [hho]; omega), hd]
    rw [sgv_even (by simp), sgv_even (by simp)]; rfl

include hχ in
theorem one_ray {k : (Q.B →₀ ℝ) → ZMod (2 * (χ.order + 2))} {x : ℤ × Q.B} (hx : PlQ Q x) (h0 : 0 ≤ x.1) (h1 : x.1 < ((1 : ℕ) : ℤ) * χ.order + 2) (g : Q.G)
    {t : ℕ} (h4 : x.1 = t) (h6 : (k (dd Q x)).val = t) :
    ray χ 1 false (jv ⟨dd Q x, grp Q g (ll Q x)⟩) = xiRay χ k ⟨false, ⟨dd Q x, grp Q g (ll Q x)⟩⟩ := by
  have h3 := (VV_spec Q hχ (m := 1) le_rfl hx (g * kp Q)).2
  rw [← ll_grp, V_one Q hχ hx h0 h1 g] at h3
  rw [h3]
  have ha : xiAngle χ k ⟨false, ⟨dd Q x, grp Q g (ll Q x)⟩⟩ = Real.pi * ((((1 : ℕ) : ℤ) * x.1 : ℤ) : ℝ) / (((1 * hh Q : ℕ) : ℝ) + 2) := by
    unfold xiAngle
    dsimp only
    rw [h6, h4, hh_order Q hχ]
    push_cast
    simp
  unfold xiRay phv
  rw [ha]

include hχ hL h2 in
/-- each face of `cpfL` at `m = 1` is a face of `CPF(W)`, and the rays are the rays of the doubled fan -/
theorem one_face {k : (Q.B →₀ ℝ) → ZMod (2 * (χ.order + 2))} (hk : IsDecoration Q.cs χ k) {f : Finset (FussVtx Q.B)} (hf : f ∈ cpfL Q.cs χ 1) :
    ∃ s ∈ cpf Q.cs χ, (∀ y, y ∈ f ↔ ∃ v ∈ s, jv v = y) ∧ ∀ v ∈ s, ray χ 1 false (jv v) = xiRay χ k ⟨false, v⟩ := by
  set p := pm Q hχ (m := 1) le_rfl hL h2 with hp
  obtain ⟨C, g, hC, hc, rfl⟩ := (p.faces f).1 hf
  have hCw : p.Win C := hC
  have hC' : ∀ x ∈ C, PlQ Q x ∧ 0 ≤ x.1 ∧ x.1 < ((1 : ℕ) : ℤ) * χ.order + 2 := hC
  have hw : ∀ x ∈ C, ∃ t : ℕ, x.1 = t ∧ t ≤ χ.order + 1 := by
    intro x hx
    have h1 := (hC x hx).2
    refine ⟨x.1.toNat, (Int.toNat_of_nonneg h1.1).symm, ?_⟩
    have := h1.2; push_cast at this; omega
  have hlev : ∀ x ∈ C, ∀ t : ℕ, x.1 = t → t ≤ χ.order + 1 → dd Q x ∈ lev χ t := by
    rintro ⟨t', i⟩ hx t h h3
    dsimp only at h; subst h
    exact dd_lev Q hχ hL h2 t i h3 (hC _ hx).1
  have hxv : ∀ x ∈ C, xv χ (dd Q x) = ll Q x := fun x hx => p.xv_d x (hC x hx).1
  have hpos : ∀ x ∈ C, dd Q x ∈ aPos Q.cs := by
    intro x hx
    obtain ⟨t, h1, h3⟩ := hw x hx
    exact Levels.mem_aPos_of_mem_lev Q.cs χ hL h3 (hlev x hx t h1 h3)
  have hdinj : ∀ x ∈ C, ∀ y ∈ C, dd Q x = dd Q y → x = y := by
    intro x hx y hy h
    obtain ⟨t, h1, h3⟩ := hw x hx
    obtain ⟨t', h1', h3'⟩ := hw y hy
    have h4 := hlev x hx t h1 h3
    have h5 := hlev y hy t' h1' h3'
    rw [← h] at h5
    have := Levels.lev_unique Q.cs χ hL h3 h3' h4 h5
    exact p.s_inj x y (hC x hx).1 (hC y hy).1 (by rw [h1, h1', this]) (congrArg (rootRefl Q.cs) h)
  have hFL : ∀ i : ℕ, i < 1 * χ.order + 2 → FL χ (C.image (dd Q)) i = p.FP C i := by
    intro i hi
    ext t
    rw [mem_Fl, PM.mem_FP]
    constructor
    · rintro ⟨a, ha, h1, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨t, h3, h4⟩ := hw x hx
      have := Levels.lev_unique Q.cs χ hL (by omega) h4 h1 (hlev x hx t h3 h4)
      exact ⟨x, hx, by rw [h3, this], rfl⟩
    · rintro ⟨x, hx, h1, rfl⟩
      exact ⟨_, mem_image_of_mem _ hx, hlev x hx i h1 (by omega), rfl⟩
  have hcm := (PM.cm_iff (p := p) hL h2 hCw).1 hc
  have hgam : C.image (dd Q) ∈ gammaC χ := by
    rw [gamma_iff' Q.irr hL]
    have e : PP (fun i => RT.pi (FL χ (C.image (dd Q)) i)) (χ.order + 2) = p.q C := by
      unfold PM.q; rw [one_mul]; exact PP_congr fun i hi => by rw [hFL i (by omega)]
    rw [e, card_image_of_injOn (fun x hx y hy h => hdinj x hx y hy h)]
    refine ⟨?_, hcm⟩
    intro a ha; obtain ⟨x, hx, rfl⟩ := mem_image.1 ha; exact hpos x hx
  have hs : ∃ s ∈ cpf Q.cs χ, ∀ v, v ∈ s ↔ ∃ x ∈ C, v = ⟨dd Q x, grp Q g (ll Q x)⟩ := by
    obtain ⟨s, hs, h⟩ := cpf_mem Q.cs χ hgam g
    refine ⟨s, hs, fun v => (h v).trans ?_⟩
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact ⟨x, hx, by rw [hxv x hx]; rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, mem_image_of_mem _ hx, by rw [hxv x hx]; rfl⟩
  obtain ⟨s, hs, hsm⟩ := hs
  have hv1 : ∀ x ∈ C, p.V x (F16.CoxeterSystem.geometricRepresentation Q.cs g (p.ll x)) = jv ⟨dd Q x, grp Q g (ll Q x)⟩ := fun x hx =>
    V_one Q hχ (hC x hx).1 (hC x hx).2.1 (hC x hx).2.2 g
  clear_value p
  refine ⟨s, hs, ?_, ?_⟩
  · intro y
    rw [mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (hsm _).2 ⟨x, hx, rfl⟩, (hv1 x hx).symm⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hsm _).1 hv
      exact ⟨x, hx, hv1 x hx⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := (hsm _).1 hv
    obtain ⟨t, h4, h5⟩ := hw x hx
    obtain ⟨h8, h9, h10⟩ := hC' x hx
    have h6 : (k (dd Q x)).val = t := by
      rw [SGC.kval Q.cs χ Q.irr hk (hpos x hx)]
      exact HXT41.levIdx_eq Q.cs Q.irr χ h5 (hlev x hx t h4 h5)
    exact one_ray Q hχ h8 h9 h10 g h4 h6

end One

attribute [local instance] FUSS.FussVtx.linearOrder

section Final

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hI : IsIrreducible M) (χ : Bicolouring cs)

include hI in
theorem fanP_one : FanP cs χ 1 := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  let Q' : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hI
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two Q'
  obtain ⟨ω, hω⟩ := F9.Glue.exists_isFundamentalWeights cs
  obtain ⟨k, hk⟩ := F78.decorationExists_glue B W M cs hI χ
  have hF := SIGN1FAN.unitProof_SIGN1FAN.2.2.1 B W M cs hI χ ω hω k hk
  have hU := u1e B W M cs hI χ ω hω k hk
  have hX := F74.xi_half_faces cs χ ω k hU
  intro f hf f' hf' h
  obtain ⟨s, hs, h3, h4⟩ := one_face Q (χ := χ) rfl hL h2 hk hf
  obtain ⟨s', hs', h3', h4'⟩ := one_face Q (χ := χ) rfl hL h2 hk hf'
  have e : ∀ (f : Finset (FussVtx B)) (s : Finset (CPFVtx B)), (∀ y, y ∈ f ↔ ∃ v ∈ s, jv v = y) → (∀ v ∈ s, ray χ 1 false (jv v) = F74.xiRay χ k ⟨false, v⟩) →
      ∑ v ∈ f, ray χ 1 false v = ∑ v ∈ s, F74.xiRay χ k ⟨false, v⟩ := by
    intro f s h3 h4
    have : f = s.image jv := by ext y; rw [h3, Finset.mem_image]
    rw [this, Finset.sum_image fun a _ b _ hab => jv_inj hab]
    exact Finset.sum_congr rfl h4
  rw [e f s h3 h4, e f' s' h3' h4'] at h
  letI := F74.XiVtx.linearOrder B
  letI := F16.CPFVtx.linearOrder B
  have := fan_sub hF (e := F74.XiVtx.mk false) (fun a b hab => (F74.XiVtx.mk.inj hab).2) ((hX false s).2 hs) ((hX false s').2 hs') h
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (h3 y).1 hy
  exact (h3' _).2 ⟨v, this hv, rfl⟩

include hI in
theorem fanP (m : ℕ) (hm : 1 ≤ m) : FanP cs χ m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    exact fanP_one cs hI χ
  · exact fanP_two cs hI χ m h

end Final

/-- **from a flat to the whole space**, for every `w` (the hypothesis that `w` keeps the flat is not needed) -/
theorem count_flat (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W] (cs : CoxeterSystem M W) (hI : IsIrreducible M)
    (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (hfull : ∀ (w : W) (k : ℕ), Count cs χ m ⊤ w k) (E : Set W) (w : W) (k : ℕ) : Count cs χ m (flatOf cs E) w k := by
  classical
  let Q : F18.CoxFactor := F18.CoxFactor.mk B M W cs (P1MKB.swapC χ) hI
  let Q' : F18.CoxFactor := F18.CoxFactor.mk B M W cs χ hI
  have hL := F44.OptApi.levelsL1_at cs hI χ
  have h2 : 2 ≤ χ.order := F59.Orb.order_ge_two Q'
  letI : Fintype W := fG Q
  let pp := pm Q (χ := χ) rfl hm hL h2
  set A := flatOf cs E with hA
  set θ : ℝ := 2 * Real.pi * (k : ℝ) / ((m : ℝ) * (χ.order : ℝ) + 2) with hθ
  obtain ⟨p, hp, hsol⟩ := exists_p cs E w θ
  set u := w * p with hu
  have huA : ∀ y ∈ A, F16.CoxeterSystem.geometricRepresentation cs u y = F16.CoxeterSystem.geometricRepresentation cs w y := fun y hy => by
    rw [hu, F16.Glue.geometricRepresentation_mul_apply, hp y hy]
  have hTT : ∀ v : FussVtx B, v.pt ∈ A → rotT χ m (k, u) v = rotT χ m (k, w) v := by
    intro v hv
    unfold rotT fuAct; dsimp only; rw [huA _ hv]
  have hover : ∀ f ∈ cpfL cs χ m, f.image (rotT χ m (k, u)) = f → ∀ v ∈ f, v.pt ∈ A := by
    intro f hf hfix
    have hvert : ∀ v ∈ f, v ∈ verts (cpfL cs χ m) := fun v hv => face_vert Q (χ := χ) rfl hm hf hv
    have hinj : Set.InjOn (rotT χ m (k, u)) f := Finset.card_image_iff.1 (by rw [hfix])
    set x := ∑ v ∈ f, ray χ m false v with hx
    have hxs : wL cs u x = rotL B θ x := by
      have h1 : rotL B θ (∑ v ∈ f.image (rotT χ m (k, u)), ray χ m false v) = wL cs u x := by
        rw [Finset.sum_image fun a ha b hb hab => hinj ha hb hab, map_sum, hx, map_sum]
        exact Finset.sum_congr rfl fun v hv => ray_row Q (χ := χ) rfl hm (k, u) (hvert v hv)
      rw [← h1, hfix]
    obtain ⟨hx1, hx2⟩ := hsol x hxs
    intro v hv
    rw [mem_flat]
    intro q hq
    have hqx : wL cs q x = x := by
      rw [wL_app]; exact Prod.ext ((mem_flat cs E _).1 hx1 q hq) ((mem_flat cs E _).1 hx2 q hq)
    have hqinj : Function.Injective (fuAct cs q) := by
      rintro ⟨a, c, y⟩ ⟨a', c', y'⟩ h
      obtain ⟨h1, h3, h4⟩ := FussVtx.mk.inj h
      have h5 := congrArg (F16.CoxeterSystem.geometricRepresentation cs q⁻¹) h4
      dsimp only at h5 h1 h3
      rw [F16.Glue.geometricRepresentation_inv_apply_apply, F16.Glue.geometricRepresentation_inv_apply_apply] at h5
      rw [h1, h3, h5]
    have hqf : f.image (fuAct cs q) ∈ cpfL cs χ m := by
      obtain ⟨C, g, hC, hc, he⟩ := (pp.faces f).1 hf
      refine (pp.faces _).2 ⟨C, q * g, hC, hc, ?_⟩
      ext y
      rw [he]
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, (pp.V_act x (hC x hx).1 g q).symm⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, pp.V_act x (hC x hx).1 g q⟩
    have hsum : ∑ v ∈ f.image (fuAct cs q), ray χ m false v = ∑ v ∈ f, ray χ m false v := by
      rw [Finset.sum_image fun a _ b _ hab => hqinj hab, ← hx, ← hqx, hx, map_sum]
      exact Finset.sum_congr rfl fun v _ => ray_W Q (χ := χ) rfl q false v
    have h3 := fanP cs hI χ m hm _ hqf f hf hsum (Finset.mem_image_of_mem _ hv)
    have h4 : fuAct cs q v = v := FUSSRED.lab_inj Q (χ := χ) rfl hm hf h3 hv rfl rfl
    exact congrArg FussVtx.pt h4
  have hset : (cpfmOn cs χ m A).filter (fun t => t.image (rotT χ m (k, w)) = t) =
      (cpfmOn cs χ m ⊤).filter (fun t => t.image (rotT χ m (k, u)) = t) := by
    ext t
    unfold cpfmOn
    simp only [Finset.mem_filter, Submodule.mem_top, implies_true, and_true]
    constructor
    · rintro ⟨⟨h1, h3⟩, h4⟩
      exact ⟨h1, by rw [Finset.image_congr (fun v hv => hTT v (h3 v hv))]; exact h4⟩
    · rintro ⟨h1, h4⟩
      have h3 := hover t h1 h4
      exact ⟨⟨h1, h3⟩, by rw [← Finset.image_congr (fun v hv => hTT v (h3 v hv))]; exact h4⟩
  have heig : eigS χ m A {(k, w)} = eigS χ m ⊤ {(k, u)} := by
    ext z
    rw [mem_eigT]
    unfold eigS
    rw [Submodule.mem_inf, Submodule.mem_prod]
    simp only [Set.mem_singleton_iff, Submodule.mem_iInf, forall_eq, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    have h1 : z.1 ∈ A → z.2 ∈ A → wL cs u z = wL cs w z := fun h1 h3 => by rw [wL_app, wL_app, huA _ h1, huA _ h3]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩; rw [h1 h3 h4]; exact h5
    · intro h; obtain ⟨h3, h4⟩ := hsol z h; exact ⟨⟨h3, h4⟩, by rw [← h1 h3 h4]; exact h⟩
  have h := hfull u k
  unfold Count at h ⊢
  rw [hset, heig, ← h]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨h1, h3⟩ := Finset.mem_filter.1 ht
  unfold cpfmOn at h1
  have h4 := hover t (Finset.mem_filter.1 h1).1 h3
  have h5 : ∀ v ∈ t, rotT χ m (k, u) v = (rotT χ m (k, w))^[1] v := fun v hv => by rw [Function.iterate_one, hTT v (h4 v hv)]
  have h6 : ∀ v ∈ t, rotT χ m (k, w) v = (rotT χ m (k, u))^[1] v := fun v hv => by rw [Function.iterate_one, hTT v (h4 v hv)]
  rw [orb_pow h6 h5 (by convert h3)]

end N3Mixed
