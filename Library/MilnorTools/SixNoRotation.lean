/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib
public import Library.MilnorTools.OddeqLow
public import Library.MilnorTools.IsMapToCycle
public import Library.MilnorTools.RepSimpleRo

@[expose] public section

/-!
# Two regular summands at the fixed spaces of dimension at least 3, for the exceptional types

HAND PROOF. Let `m ≥ 3` be odd and let `H` be a closed subgroup of `W × μ_D` with a fixed space of dimension at least 3. The statement `Reg2` says that the module of `H` has two classes and two functionals that split off two regular summands.
(1) `from_spheres`: it is sufficient to find two spheres of invariant faces, each with a free facet, such that no element of the normalizer carries the free facet of one sphere to a facet of the other one. The class of a sphere and the coefficient at its free facet are the class and the functional.
(2) Real fixed spaces. If `H` has a member with a part in `μ_D` that is not 1, use `real_rotation`. If the opposition acts on the nodes as the identity, the two spheres exist (`real_minus`). For rank at most 5 each fixed space of dimension at least 3 is real, because a space that is not real has twice its dimension at most equal to the rank (`real_small`).
(3) The model of the opposition is the opposition of the longest element (`model_opposition`).
(4) Type `E₆`, no such member. The fixed space has a chamber frame: an element `g` and a set `I` of nodes such that `H` fixes the vectors `g ω_i`, `i ∈ I` (`Frame`). For a node `z ∈ I` with a second node of its colour in `I` the two copies of each vertex make a sphere (`singleton_sphere`). An element that maps the free facet of the sphere of `z` to a facet of the sphere of `t` has `t = z` or `t` opposite to `z`, by the times and the colours of the vertices (`hit_colour`, `hit_key`). So two marked nodes give two spheres that are not translates (`marked_pair`), and they exist if `I` is not stable under the opposition (`escaping_pair`). If `I` is stable, it has two suitable pairs or it is one of six sets (`symmetric_cases`). For each of the six sets a short word changes the frame to one that is not stable (`move0135` to `move234`); these six facts are finite computations on integral vectors.
(5) `reg2_e6`, `reg2_e7`, `reg2_e8`, `reg2_f4`, `reg2_h4` put the cases together. For `E₈` and a fixed space that is not real the two spheres come from `E8Sph.has34`.

FIDELITY. This is a support file. It states no printed result of the paper.
-/

set_option autoImplicit false

set_option maxHeartbeats 4000000

set_option maxRecDepth 4096

set_option synthInstance.maxHeartbeats 500000

noncomputable section

namespace NoJac

open F1 F16 FUSS P1OF R3EVEN ROTCM FUSSRAY FUSSPL HXR3EVENAux Fr1G3

open N3Cor N3REC N3RATL N3CANC N3LAT Fr1Eich Fr1Eich.Sp

attribute [local instance] FUSS.FussVtx.linearOrder F16.AtomOf.linearOrder

local notation "ρ" => F16.CoxeterSystem.geometricRepresentation

local notation "β" => F16.CoxeterMatrix.geometricForm

section General

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}

theorem from_spheres (hI : IsIrreducible M) (hm : 3 ≤ m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) [GInv (GD χ m) (KA A)]
    (H : Subgroup (GD χ m)) (h : HasSph (Fin 2) A H) : Reg2 (Nq H) (KE A H) := by
  classical
  obtain ⟨w, l, h2⟩ := Fr1Eich.reg_of_sph A hI (by omega) H h
  refine ⟨w, l, fun i j n => ?_⟩
  split_ifs with hn
  · exact (h2 i j n).1 ⟨hn.2, hn.1⟩
  · exact (h2 i j n).2 hn

theorem real_rotation (hI : IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hr : L101EIG.IsRealSp (FS H)) (hn : ∃ g ∈ H, g.2 ≠ 1) (hd : 3 ≤ ds H) :
    Reg2 (Nq H) (KE A H) :=
  Fr1Eich.eichtwo B W M cs hI (Fr1Eich.rank3 hd) χ m hm ho A hA H hc hr hn hd

theorem real_minus (hI : IsIrreducible M) (hn : HXREM5.OppTrivialOne M)
    (hm : 3 ≤ m) (ho : Odd m) (A : GD χ m →* Equiv.Perm (Vx cs χ m))
    (hA : IsFull A) [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hr : L101EIG.IsRealSp (FS H)) (hd : 3 ≤ ds H) : Reg2 (Nq H) (KE A H) := by
  apply from_spheres hI hm A H
  apply Fr1Eich.has_two' hI hm ho A hA hc hr hd
  intro g u i j hij hu _
  obtain ⟨op, w0, vt, hM⟩ := Fr1Eich.Sp.model cs hI χ m (by omega)
  have ht := (hn W cs).1 (TWM.fundW M j)
  unfold P5T427.opp0 at ht
  apply hij
  refine hM.same u (F16.longest cs Set.univ) i j ?_
  exact hu.trans (by simpa only [neg_neg] using congrArg (fun v => -v) ht.symm)

theorem real_small (hn : Fintype.card B ≤ 5) (H : Subgroup (GD χ m))
    (hd : 3 ≤ ds H) : L101EIG.IsRealSp (FS H) := by
  by_contra h
  have h2 : 2 * ds H ≤ Fintype.card B :=
    OddLow.two_dim (cs := cs) (χ := χ) (m := m) ∅ (Hp H) h
  omega

theorem model_opposition {op : B → B} {w0 : W} {vt : W → B → ℕ → FussVtx B}
    (hM : Mdl cs χ m op w0 vt) (i : B) : op i = F16.opp cs Set.univ i := by
  let j := F16.opp cs Set.univ i
  have hw : P5T427.opp0 cs (TWM.fundW M i) = TWM.fundW M j := by
    rw [Fr1Eich.Sp.expand cs hM.form (P5T427.opp0 cs (TWM.fundW M i)),
        Fr1Eich.Sp.expand cs hM.form (TWM.fundW M j)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← HXP5T427Aux.opp0_form (cs := cs), HXP5T427Aux.opp0_simple,
        hM.form, hM.form]
    have he : F16.opp cs Set.univ t = i ↔ t = j := by
      constructor
      · intro h
        exact (HXREM5.opp_inv cs t).symm.trans (congrArg (F16.opp cs Set.univ) h)
      · rintro rfl
        exact HXREM5.opp_inv cs i
    simp only [he]
  unfold P5T427.opp0 at hw
  have h : ρ cs (F16.longest cs Set.univ) (TWM.fundW M i) =
      -ρ cs (1 : W) (TWM.fundW M j) := by
    rw [map_one, Module.End.one_apply, ← hw, neg_neg]
  have he := hM.anti _ _ _ _ h
  exact (congrArg op he).trans (hM.opop j)

end General

section Singletons

variable {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : Bicolouring cs} {m : ℕ}
  {op : B → B} {w0 : W} {vt : W → B → ℕ → FussVtx B}
  (hM : Mdl cs χ m op w0 vt) (hI : IsIrreducible M)
  (hm : 3 ≤ m) (ho : Odd m) (h3 : 3 ≤ χ.order) (he : Even χ.order)
  (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
  [GInv (GD χ m) (KA A)] {H : Subgroup (GD χ m)} (hc : Cl H)
  {g : W} {I : Finset B}

/-- A chamber frame needs only the forward fixing condition. -/
def Frame (H : Subgroup (GD χ m)) (g : W) (I : Finset B) : Prop :=
  ∀ u ∈ H, (pr u).1 = 0 ∧ ∀ i ∈ I,
    ρ cs u.1 (ρ cs g (TWM.fundW M i)) = ρ cs g (TWM.fundW M i)

def Escapes (op : B → B) (I : Finset B) : Prop := ∃ i ∈ I, op i ∉ I

/-- The distinguished node and a second node of its colour. -/
def Mark (χ : Bicolouring cs) (op : B → B) (I : Finset B) (z : B) : Prop :=
  z ∈ I ∧ (∃ y ∈ I, y ≠ z ∧ χ.colour y = χ.colour z) ∧
    (Escapes op I ∨ op z ≠ z)

def Hits (g : W) (I : Finset B) (z t : B) (u : GD χ m) : Prop :=
  ∀ i ∈ I, ∃ j ∈ I, ∃ s,
    u • vA hM A g i (LL χ op False true z i) = vA hM A g j (LL χ op False s t j)

include hI hm ho h3 he hA in
/-- A move cannot change the colour of the distinguished node. The phase
    difference used in Sp.phase is -4 for either choice of colour. -/
theorem hit_colour {z t : B} (hz : Mark χ op I z) (u : GD χ m)
    (hh : Hits hM A g I z t u) : χ.colour t = χ.colour z := by
  classical
  obtain ⟨hz, ⟨y, hy, hyz, hcy⟩, _⟩ := hz
  obtain ⟨j, _, s, h⟩ := hh z hz
  obtain ⟨j', _, s', h'⟩ := hh y hy
  obtain ⟨n, a, b⟩ := (act_v hM hI hm A hA u _ _ _ _).1 h
  obtain ⟨n', a', _⟩ := (act_v hM hI hm A hA u _ _ _ _).1 h'
  have hj : χ.colour j = χ.colour z := by
    rcases b with ⟨_, b⟩ | ⟨_, b⟩
    · have hb : ρ cs (u.1 * g) (TWM.fundW M z) = ρ cs g (TWM.fundW M j) := by
        rw [map_mul]; exact b
      rw [hM.same _ _ _ _ hb]
    · have hb : ρ cs (u.1 * g) (TWM.fundW M z) = -ρ cs g (TWM.fundW M j) := by
        rw [map_mul]; exact b
      rw [hM.anti _ _ _ _ hb, hM.colr he]
  have hzy : y ∉ orb op False z := by simp [Fr1Eich.Sp.mem_orb, hyz]
  have az : LL χ op False true z z = la (χ.colour z) (χ.colour z) true := by
    unfold LL; rw [decide_eq_true ((Fr1Eich.Sp.mem_orb op False z z).2 (Or.inl rfl))]; rfl
  have ay : LL χ op False true z y = la (χ.colour z) (χ.colour z) false := by
    unfold LL; rw [decide_eq_false hzy, hcy]; rfl
  rw [az, tm_tb, tm_tb] at a
  rw [ay, tm_tb, tm_tb, hcy] at a'
  have hL : (3 : ℤ) * m + 2 ≤ ((m * χ.order : ℕ) : ℤ) + 2 := by push_cast; nlinarith
  have hm' : (3 : ℤ) ≤ m := by exact_mod_cast hm
  have ho' : (m : ℤ) % 2 = 1 := by obtain ⟨r, hr⟩ := ho; omega
  have diff (c : Bool) :
      ((m : ℤ) * tb c - 2 * la c c true) - (m * tb c - 2 * la c c false) = -4 := by
    cases c <;> simp [la, tb] <;> ring
  have hp := Fr1Eich.Sp.phase hm' ho' hL (χ.colour t)
    s (χ.colour j) (decide (j ∈ orb op False t))
    s' (χ.colour j') (decide (j' ∈ orb op False t)) (n - n') (by
      rw [diff, ← diff (χ.colour z), sub_mul]
      unfold LL at a a'
      linarith)
  exact hp.1.symm.trans hj

include hI hm ho h3 he hA in
theorem hit_key {z t : B} (hz : Mark χ op I z) (u : GD χ m)
    (hh : Hits hM A g I z t u) :
    (t = z ∧ (pr u).1 = 0 ∧ ∀ i ∈ I,
        ρ cs u.1 (ρ cs g (TWM.fundW M i)) = ρ cs g (TWM.fundW M i)) ∨
    (t = op z ∧ ¬ Escapes op I) := by
  have hcol := hit_colour hM hI hm ho h3 he A hA hz u hh
  obtain ⟨hz, ⟨y, hy, hyz, hcy⟩, _⟩ := hz
  have hn : y ∉ orb op False z := by simp [Fr1Eich.Sp.mem_orb, hyz]
  obtain ⟨t', ht', h⟩ := Fr1Eich.Sp.key hM hI hm ho h3 A hA hz hy hn hcy hcol u hh
  have ht : t' = t := by simpa [Fr1Eich.Sp.mem_orb] using ht'
  subst t'
  rcases h with ⟨a,b,c⟩ | ⟨_,b,c⟩
  · exact Or.inl ⟨b,a,c⟩
  · exact Or.inr ⟨b, fun ⟨i,hi,hn⟩ => hn (c i hi).1⟩

variable {k : ℕ} (e : Fin (k+2) ≃ ↥I)

def pt (g : W) (e : Fin (k+2) ≃ ↥I) (z : B) (s : Bool) (i : Fin (k+2)) : VA A :=
  vA hM A g (e i).1 (LL χ op False s z (e i).1)

theorem hits_of_map (z t : B) (u : GD χ m) (S : Fin (k+2) → Bool)
    (h : ∀ i, ∀ v ∈ ({pt hM A g e z true i} : Finset (VA A)),
      ∃ j, u • v ∈ if S j then ({pt hM A g e t true j} : Finset (VA A))
                              else {pt hM A g e t false j}) :
    Hits hM A g I z t u := by
  intro i hi
  obtain ⟨r, hr⟩ := e.surjective ⟨i,hi⟩
  obtain ⟨j,hj⟩ := h r _ (Finset.mem_singleton_self _)
  refine ⟨(e j).1, (e j).2, S j, ?_⟩
  unfold pt at hj
  rw [hr] at hj
  cases hs : S j <;> simp [hs] at hj <;> exact hj

include hM hI hm ho h3 he hA hc in
theorem singleton_sphere (hk : ds H = k+2) (hf : Frame H g I) {z : B} (hz : Mark χ op I z) :
    Sp.Sph (KA A) H (fun i => {pt hM A g e z true i}) (fun i => {pt hM A g e z false i}) := by
  classical
  have fixedPt (s : Bool) (u : GD χ m) (hu : u ∈ H) (i : Fin (k+2)) :
      u • pt hM A g e z s i = pt hM A g e z s i := by
    unfold pt
    refine (act_v hM hI hm A hA u _ _ _ _).2 ⟨0, ?_, Or.inl ⟨by decide, (hf u hu).2 _ (e i).2⟩⟩
    rw [(hf u hu).1]; simp
  refine E8Sph.sph_gen A hA hI hm H hc hk _ _ (fun _ => Finset.singleton_nonempty _)
    (fun _ => Finset.singleton_nonempty _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u hu i v hv
    rw [Finset.mem_singleton.mp hv, fixedPt true u hu]; exact Finset.mem_singleton_self _
  · intro u hu i v hv
    rw [Finset.mem_singleton.mp hv, fixedPt false u hu]; exact Finset.mem_singleton_self _
  · intro i v hv w hw
    exact ⟨1,H.one_mem, by rw [one_smul, Finset.mem_singleton.mp hv, Finset.mem_singleton.mp hw]⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hv hw
    have h := (Finset.mem_singleton.mp hv).symm.trans (Finset.mem_singleton.mp hw)
    unfold pt at h
    have hn := vA_inj hM hI hm ho h3 A hA (lv2_le _ _ _ _) (lv2_le _ _ _ _) h
    exact hij (e.injective (Subtype.ext hn.1))
  · intro i j
    rw [Finset.disjoint_left]
    intro v hv hw
    have h := (Finset.mem_singleton.mp hv).symm.trans (Finset.mem_singleton.mp hw)
    unfold pt at h
    have hn := vA_inj hM hI hm ho h3 A hA (lv2_le _ _ _ _) (lv2_le _ _ _ _) h
    have hij : i = j := e.injective (Subtype.ext hn.1)
    subst j
    exact la_ne _ _ _ hn.2
  · intro S
    let l : B → ℕ := fun j => LL χ op False (if h : j ∈ I then S (e.symm ⟨j,h⟩) else true) z j
    have hf0 := hM.face g l (fun i => (lv2_le _ _ _ _).trans hm) (fun i j hj hi => by
      change lv2 _ _ _ _ ≤ lv2 _ _ _ _
      rw [hj, hi]; exact lv2_mono _ _ _ _ _)
    have hf2 : (Finset.univ.image fun j => vA hM A g j (l j)) ∈ KA A := by
      rw [mem_KA]
      convert hf0 using 1
      ext u
      simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
    refine (KA_cx A hI (by omega)).2 _ hf2 _ fun v hv => ?_
    obtain ⟨i, _, hv⟩ := Finset.mem_biUnion.1 hv
    refine Finset.mem_image.2 ⟨(e i).1, Finset.mem_univ _, ?_⟩
    have hl : l (e i).1 = LL χ op False (S i) z (e i).1 := by
      unfold l
      rw [dif_pos (e i).2, Equiv.symm_apply_apply]
    rw [hl]
    cases hs : S i <;> simp [hs, pt] at hv <;> exact hv.symm
  · intro u S h
    have hh := hits_of_map hM A e z z u S h
    rcases hit_key hM hI hm ho h3 he A hA hz u hh with ⟨_,hu,hfix⟩ | ⟨hop,hno⟩
    · intro i v hv
      rw [Finset.mem_singleton.mp hv, Finset.mem_singleton]
      unfold pt
      refine (act_v hM hI hm A hA u _ _ _ _).2 ⟨0, ?_, Or.inl ⟨by decide, hfix _ (e i).2⟩⟩
      rw [hu]; simp
    · exact False.elim ((hz.2.2.resolve_left hno) hop.symm)

include hM hI hm ho h3 he hA hc in
theorem marked_pair (hcard : ds H = I.card) (hd : 3 ≤ ds H) (hf : Frame H g I)
    {z t : B} (hz : Mark χ op I z) (ht : Mark χ op I t) (hne : t ≠ z)
    (hsep : Escapes op I ∨ t ≠ op z) : HasSph (Fin 2) A H := by
  classical
  obtain ⟨k,hk⟩ : ∃ k, ds H = k+2 := ⟨ds H - 2, by omega⟩
  let f : Fin (k+2) ≃ ↥I := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, ← hcard, hk])).symm
  let node : Fin 2 → B := fun i => if i = 0 then z else t
  have good (i : Fin 2) : Mark χ op I (node i) := by
    unfold node; split <;> assumption
  have sep (i j : Fin 2) (hij : i ≠ j) :
      node j ≠ node i ∧ (Escapes op I ∨ node j ≠ op (node i)) := by
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact absurd (hi.trans hj.symm) hij
    · simp only [node, if_pos hi, if_neg hj]; exact ⟨hne,hsep⟩
    · simp only [node, if_neg hi, if_pos hj]
      exact ⟨Ne.symm hne, hsep.imp id fun h heq => h (by rw [heq, hM.opop])⟩
    · exfalso; omega
  refine ⟨k,hk,fun i j => {pt hM A g f (node i) true j},
    fun i j => {pt hM A g f (node i) false j},
    fun i => singleton_sphere hM hI hm ho h3 he A hA hc f hk hf (good i), ?_⟩
  intro i j hij u _ S h
  have hh := hits_of_map hM A f (node i) (node j) u S h
  rcases hit_key hM hI hm ho h3 he A hA (good i) u hh with ⟨h1,_⟩ | ⟨h1,h2⟩
  · exact (sep i j hij).1 h1
  · exact ((sep i j hij).2.resolve_left h2) h1

include hM hI hm ho h3 he hA hc in
theorem escaping_pair (hcard : ds H = I.card) (hd : 3 ≤ ds H) (hf : Frame H g I)
    (hs : Escapes op I) : HasSph (Fin 2) A H := by
  have hin : Function.Injective (orb op False) := by
    intro i j hij
    simpa [Fr1Eich.Sp.orb] using hij
  obtain ⟨z,hz,t,ht,htz,htc⟩ := Fr1Eich.pair_col hM (I := I) (N := False)
    (by rw [Finset.card_image_of_injective _ hin, ← hcard]; exact hd)
  have hne : t ≠ z := by simpa [Fr1Eich.Sp.mem_orb] using htz
  exact marked_pair hM hI hm ho h3 he A hA hc hcard hd hf
    (z := z) (t := t) ⟨hz,⟨t,ht,hne,htc⟩,Or.inl hs⟩
    ⟨ht,⟨z,hz,Ne.symm hne,htc.symm⟩,Or.inl hs⟩ hne (Or.inl hs)

end Singletons

section Six

local notation "E" => CoxeterMatrix.E₆

local notation "D6" => Fin 6

variable {W : Type} [Group W] [Finite W] {cs : CoxeterSystem E W}
  {χ : Bicolouring cs} {m : ℕ} {op : D6 → D6} {w0 : W}
  {vt : W → D6 → ℕ → FussVtx D6}

def rev6 : D6 → D6 := ![5,1,4,3,2,0]

set_option synthInstance.maxSize 2000 in
theorem opp6 (hM : Mdl cs χ m op w0 vt) : op = rev6 := by
  have aut : ∀ a3 a2 : D6, HXREM5.mx E a2 a3 = 3 →
      ∀ a0, HXREM5.mx E a0 a2 = 3 → HXREM5.mx E a0 a3 = 2 → a0 ≠ 0 →
      ∀ a1, HXREM5.mx E a1 a3 = 3 → HXREM5.mx E a1 a2 = 2 →
      ∀ a4, HXREM5.mx E a4 a3 = 3 → HXREM5.mx E a4 a2 = 2 → HXREM5.mx E a4 a1 = 2 →
      ∀ a5, HXREM5.mx E a5 a4 = 3 → HXREM5.mx E a5 a3 = 2 →
        HXREM5.mx E a5 a2 = 2 → HXREM5.mx E a5 a0 = 2 →
        a0 = 5 ∧ a1 = 1 ∧ a2 = 4 ∧ a3 = 3 ∧ a4 = 2 ∧ a5 = 0 := by decide +kernel
  have h : ∀ i j, HXREM5.mx E (F16.opp cs Set.univ i) (F16.opp cs Set.univ j) =
      HXREM5.mx E i j := HXREM5.opp_M cs
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := aut _ _ (h 2 3) _ (h 0 2) (h 0 3)
    (HXREM5.opp_E6 cs).1 _ (h 1 3) (h 1 2) _ (h 4 3) (h 4 2) (h 4 1)
    _ (h 5 4) (h 5 3) (h 5 2) (h 5 0)
  funext i
  rw [model_opposition hM]
  fin_cases i <;> first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5

/-- Each column indexed by J of this word has support contained in I. -/
def Supports (I J : Finset D6) (l : List D6) : Prop :=
  ∀ j : D6, j ∈ J → ∀ i : D6, i ∉ I →
    l.foldr FLATFALSE.wr (fun t => if t = j then (1 : ℤ) else 0) i = 0

theorem change_frame (hM : Mdl cs χ m op w0 vt) {H : Subgroup (GD χ m)}
    {g : W} {I J : Finset D6} (hf : Frame H g I) {l : List D6}
    (hs : Supports I J l) : Frame H (g * cs.wordProd l) J := by
  intro u hu
  obtain ⟨hu0,hfix⟩ := hf u hu
  refine ⟨hu0, fun j hj => ?_⟩
  let v := ρ cs (cs.wordProd l) (TWM.fundW E j)
  have hz (i : D6) (hi : i ∉ I) : FLATFALSE.p v i = 0 := by
    have hcoord : ∀ t : D6, FLATFALSE.p (TWM.fundW E j) t =
        (Int.cast (if t = j then (1 : ℤ) else 0) : ℝ) := by
      intro t
      unfold FLATFALSE.p
      rw [hM.form]; split <;> simp
    have h := FLATFALSE.p_rep_word cs l (TWM.fundW E j)
      (fun t => if t = j then (1 : ℤ) else 0) hcoord i
    rw [hs j hj i hi, Int.cast_zero] at h
    exact h
  rw [map_mul, Module.End.mul_apply]
  change ρ cs u.1 (ρ cs g v) = ρ cs g v
  rw [Fr1Eich.Sp.expand cs hM.form v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [map_smul, map_smul, hfix i hi]
  · have h : 2 * β E (simpleRoot i) v = 0 := hz i hi
    rw [h, zero_smul, map_zero, map_zero]

/-- Two node pairs, or one of the six proper symmetric frames. -/
theorem symmetric_cases (I : Finset D6) (hc : 3 ≤ I.card) (hs : ¬ Escapes rev6 I) :
    (0 ∈ I ∧ 5 ∈ I ∧ 2 ∈ I ∧ 4 ∈ I) ∨
    I = {0,1,3,5} ∨ I = {0,1,5} ∨ I = {0,3,5} ∨
    I = {1,2,3,4} ∨ I = {1,2,4} ∨ I = {2,3,4} := by
  let mask (a b c d : Bool) : Finset D6 :=
    Finset.univ.filter (fun i => (![a,b,c,d,c,a] : D6 → Bool) i = true)
  have eq : I = mask (decide (0 ∈ I)) (decide (1 ∈ I)) (decide (2 ∈ I)) (decide (3 ∈ I)) := by
    have stay (i : D6) (hi : i ∈ I) : rev6 i ∈ I := by
      by_contra hn
      exact hs ⟨i,hi,hn⟩
    have e4 : (4 : D6) ∈ I ↔ 2 ∈ I := ⟨stay 4, stay 2⟩
    have e5 : (5 : D6) ∈ I ↔ 0 ∈ I := ⟨stay 5, stay 0⟩
    ext i
    fin_cases i <;> simp [mask,e4,e5]
  have aux : ∀ a b c d : Bool, 3 ≤ (mask a b c d).card →
      (0 ∈ mask a b c d ∧ 5 ∈ mask a b c d ∧ 2 ∈ mask a b c d ∧ 4 ∈ mask a b c d) ∨
      mask a b c d = {0,1,3,5} ∨ mask a b c d = {0,1,5} ∨ mask a b c d = {0,3,5} ∨
      mask a b c d = {1,2,3,4} ∨ mask a b c d = {1,2,4} ∨ mask a b c d = {2,3,4} := by
    unfold mask
    decide +kernel
  rw [eq] at hc ⊢
  exact aux _ _ _ _ hc

def Transport6 (I : Finset D6) : Prop :=
  ∃ (J : Finset D6) (l : List D6), I.card = J.card ∧ Escapes rev6 J ∧ Supports I J l

theorem move0135 : Transport6 {0,1,3,5} := by
  refine ⟨{1,2,3,5}, [0,2], by decide, ⟨5,by decide,by decide⟩, ?_⟩
  unfold Supports; decide +kernel

theorem move015 : Transport6 {0,1,5} := by
  refine ⟨{1,4,5}, [0,2,3,4], by decide, ⟨5,by decide,by decide⟩, ?_⟩
  unfold Supports; decide +kernel

theorem move035 : Transport6 {0,3,5} := by
  refine ⟨{2,3,5}, [0,2], by decide, ⟨5,by decide,by decide⟩, ?_⟩
  unfold Supports; decide +kernel

theorem move1234 : Transport6 {1,2,3,4} := by
  refine ⟨{0,1,3,4}, [2,0], by decide, ⟨0,by decide,by decide⟩, ?_⟩
  unfold Supports; decide +kernel

theorem move124 : Transport6 {1,2,4} := by
  refine ⟨{0,3,4}, [1,3,2,0], by decide, ⟨0,by decide,by decide⟩, ?_⟩
  unfold Supports; decide +kernel

theorem move234 : Transport6 {2,3,4} := by
  refine ⟨{0,3,4}, [2,0], by decide, ⟨0,by decide,by decide⟩, ?_⟩
  unfold Supports; decide +kernel

theorem six_frame (hM : Mdl cs χ m rev6 w0 vt) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H) (hd : 3 ≤ ds H)
    {g : W} {I : Finset D6} (hf : Frame H g I) (hi : ds H = I.card) :
    HasSph (Fin 2) A H := by
  have h3 : 3 ≤ χ.order := by rw [L85Row.TE6.order cs χ]; decide
  have he : Even χ.order := by rw [L85Row.TE6.order cs χ]; decide
  by_cases hs : Escapes rev6 I
  · exact escaping_pair hM L85Row.TE6.irr hm ho h3 he A hA hc hi hd hf hs
  rcases symmetric_cases I (by omega) hs with ⟨h0,h5,h2,h4⟩ | h
  · have hz : Mark χ rev6 I 0 :=
      ⟨h0, ⟨5,h5,by decide,hM.colr he 0⟩, Or.inr (by decide)⟩
    have ht : Mark χ rev6 I 2 :=
      ⟨h2, ⟨4,h4,by decide,hM.colr he 2⟩, Or.inr (by decide)⟩
    exact marked_pair hM L85Row.TE6.irr hm ho h3 he A hA hc hi hd hf hz ht
      (by decide) (Or.inr (by decide))
  · have ht : Transport6 I := by
      rcases h with h | h | h | h | h | h <;> rw [h]
      · exact move0135
      · exact move015
      · exact move035
      · exact move1234
      · exact move124
      · exact move234
    obtain ⟨J,l,hcard,hesc,hsupp⟩ := ht
    exact escaping_pair hM L85Row.TE6.irr hm ho h3 he A hA hc (hi.trans hcard) hd
      (change_frame hM hf hsupp) hesc

theorem six_no_rotation (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hr : L101EIG.IsRealSp (FS H)) (hn : ¬ ∃ u ∈ H, u.2 ≠ 1)
    (hd : 3 ≤ ds H) : Reg2 (Nq H) (KE A H) := by
  obtain ⟨op', w, v, hM⟩ := Fr1Eich.Sp.model cs L85Row.TE6.irr χ m (by omega)
  have hop := opp6 hM
  subst op'
  obtain ⟨g,I,N,hC⟩ := Fr1Eich.Sp.cha_ex hM hc hr (by omega)
  have hN : ¬ N := by
    intro h
    obtain ⟨u,hu,ht⟩ := hC.c2 h
    refine hn ⟨u,hu,fun heq => ?_⟩
    have hzero : (pr u).1 = 0 := (ZMod.val_eq_zero (n := dg χ m) _).2
      (show Multiplicative.toAdd u.2 = 0 from heq)
    omega
  have hf : Frame H g I := by
    intro u hu
    rcases hC.c1 u hu with h | ⟨_,h,_⟩
    · exact h
    · exact (hN h).elim
  have hin : Function.Injective (orb rev6 N) := by
    intro i j hij
    simpa [Fr1Eich.Sp.orb, hN] using hij
  have hi := hC.c3
  rw [Finset.card_image_of_injective _ hin] at hi
  exact from_spheres L85Row.TE6.irr hm A H (six_frame hM hm ho A hA H hc hd hf hi)

end Six

section Rows

theorem e8_nonreal (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hr : ¬ L101EIG.IsRealSp (FS H)) (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) :=
  from_spheres L85Row.TE8.irr hm A H
    (E8Sph.has34 Fr1Oj.inputs.2.2.2.1 cs χ m hm ho A hA H hc hr hd)

theorem e8_real (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hr : L101EIG.IsRealSp (FS H)) (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) :=
  real_minus L85Row.TE8.irr HXREM5.triv_E8 hm ho A hA H hc hr hd

theorem reg2_e6 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₆ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) := by
  have hr : L101EIG.IsRealSp (FS H) := by
    by_contra h
    exact absurd (hd.trans (L101EIG.unitProof_L101EIG.1 W cs χ m ∅ (Hp H) h)) (by norm_num)
  by_cases hn : ∃ u ∈ H, u.2 ≠ 1
  · exact real_rotation L85Row.TE6.irr hm ho A hA H hc hr hn hd
  · exact six_no_rotation hm ho A hA H hc hr hn hd

theorem reg2_e7 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₇ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) := by
  have hr : L101EIG.IsRealSp (FS H) := by
    by_contra h
    exact absurd (hd.trans (L101EIG.unitProof_L101EIG.2.1 W cs χ m ∅ (Hp H) h)) (by norm_num)
  exact real_minus L85Row.TE7.irr HXREM5.triv_E7 hm ho A hA H hc hr hd

theorem reg2_e8 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.E₈ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) := by
  by_cases hr : L101EIG.IsRealSp (FS H)
  · exact e8_real W cs χ m hm ho A hA H hc hr hd
  · exact e8_nonreal W cs χ m hm ho A hA H hc hr hd

theorem reg2_f4 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.F₄ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) := by
  exact real_minus L85Row.TF4.irr HXREM5.triv_F4 hm ho A hA H hc (real_small (by simp) H hd) hd

theorem reg2_h4 (W : Type) [Group W] [Finite W] (cs : CoxeterSystem CoxeterMatrix.H₄ W)
    (χ : Bicolouring cs) (m : ℕ) (hm : 3 ≤ m) (ho : Odd m)
    (A : GD χ m →* Equiv.Perm (Vx cs χ m)) (hA : IsFull A)
    [GInv (GD χ m) (KA A)] (H : Subgroup (GD χ m)) (hc : Cl H)
    (hd : 3 ≤ ds H) : Fr1Eich.Reg2 (Nq H) (KE A H) := by
  exact real_minus L85Row.TH4.irr HXREM5.triv_H4 hm ho A hA H hc (real_small (by simp) H hd) hd

end Rows

end NoJac

end
