# Verification guide, third part: the other definitions

This file belongs to [VERIFY.md](VERIFY.md), release `milnor-fibres-v1.10`. Lean printed the definitions for `milnor-fibres-v1.5`; "Status of this release" in `VERIFY.md` says how they were compared with the present files. The file names and the line numbers are those of this release. The two files `VERIFY-DEFINITIONS.md` and `VERIFY-DEFINITIONS-2.md` have the 724 definitions of the project that only the statements in [VERIFY-OTHER.md](VERIFY-OTHER.md) and [VERIFY-OTHER-2.md](VERIFY-OTHER-2.md) use. Some comments of the Lean files that are quoted here name numbers of older working texts, such as "(Z1)" or "Lemma 1.2 (a)"; they are not numbers of the paper.

### File `Library/MilnorBase/ComplexReflection/Groups.lean`

<a id="def-complexparking-mat"></a>
**`ComplexParking.mat`** (line 5842 of `Library/MilnorBase/ComplexReflection/GroupsParts/Part1.lean`). The matrix of an element of the group.

```lean
@[reducible] def ComplexParking.mat : {n : ℕ} → {W : Subgroup (GL (Fin n) ℂ)} → ↥W → Matrix (Fin n) (Fin n) ℂ :=
fun {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (w : ↥W) ↦ ↑↑w
```

<a id="def-complexparking-isfinirr"></a>
**`ComplexParking.IsFinIrr`** (line 5845 of `Library/MilnorBase/ComplexReflection/GroupsParts/Part1.lean`). A finite irreducible group of complex matrices, not trivial.

```lean
structure ComplexParking.IsFinIrr {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) : Prop
number of parameters: 2
fields:
  ComplexParking.IsFinIrr.finite : Finite ↥W
  ComplexParking.IsFinIrr.irr : ∀ (U : Submodule ℂ (Fin n → ℂ)),
      (∀ (w : ↥W), ∀ x ∈ U, (ComplexParking.mat w).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤
  ComplexParking.IsFinIrr.nontriv : ∃ (w : ↥W), w ≠ 1
constructor:
  ComplexParking.IsFinIrr.mk {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (finite : Finite ↥W)
    (irr : ∀ (U : Submodule ℂ (Fin n → ℂ)), (∀ (w : ↥W), ∀ x ∈ U, (ComplexParking.mat w).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤)
    (nontriv : ∃ (w : ↥W), w ≠ 1) : ComplexParking.IsFinIrr W
```

Uses: [`ComplexParking.mat`](#def-complexparking-mat).

<a id="def-complexparking-basicinv"></a>
**`ComplexParking.BasicInv`** (line 5851 of `Library/MilnorBase/ComplexReflection/GroupsParts/Part1.lean`). `f` is a system of basic invariants of degrees `d`.

```lean
structure ComplexParking.BasicInv {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (f : Fin n → MvPolynomial (Fin n) ℂ)
  (d : Fin n → ℕ) : Prop
number of parameters: 4
fields:
  ComplexParking.BasicInv.hom : ∀ (i : Fin n), (f i).IsHomogeneous (d i)
  ComplexParking.BasicInv.inv : ∀ (i : Fin n) (w : ↥W) (x : Fin n → ℂ),
      (MvPolynomial.eval ((ComplexParking.mat w).mulVec x)) (f i) = (MvPolynomial.eval x) (f i)
  ComplexParking.BasicInv.gen : ∀ (p : MvPolynomial (Fin n) ℂ),
      (∀ (w : ↥W) (x : Fin n → ℂ), (MvPolynomial.eval ((ComplexParking.mat w).mulVec x)) p = (MvPolynomial.eval x) p) →
        ∃ (q : MvPolynomial (Fin n) ℂ), p = (MvPolynomial.aeval f) q
constructor:
  ComplexParking.BasicInv.mk {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {f : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hom : ∀ (i : Fin n), (f i).IsHomogeneous (d i))
    (inv :
      ∀ (i : Fin n) (w : ↥W) (x : Fin n → ℂ),
        (MvPolynomial.eval ((ComplexParking.mat w).mulVec x)) (f i) = (MvPolynomial.eval x) (f i))
    (gen :
      ∀ (p : MvPolynomial (Fin n) ℂ),
        (∀ (w : ↥W) (x : Fin n → ℂ),
            (MvPolynomial.eval ((ComplexParking.mat w).mulVec x)) p = (MvPolynomial.eval x) p) →
          ∃ (q : MvPolynomial (Fin n) ℂ), p = (MvPolynomial.aeval f) q) :
    ComplexParking.BasicInv W f d
```

Uses: [`ComplexParking.mat`](#def-complexparking-mat).

<a id="def-complexparking-isrefl"></a>
**`ComplexParking.IsRefl`** (line 6017 of `Library/MilnorBase/ComplexReflection/GroupsParts/Part1.lean`). `w` is a complex reflection: `1 - w` has rank one.

```lean
def ComplexParking.IsRefl : {n : ℕ} → {W : Subgroup (GL (Fin n) ℂ)} → ↥W → Prop :=
fun {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (w : ↥W) ↦ (1 - ComplexParking.mat w).rank = 1
```

Uses: [`ComplexParking.mat`](#def-complexparking-mat).

<a id="def-complexparking-iscrg"></a>
**`ComplexParking.IsCRG`** (line 2619). A finite irreducible complex reflection group, not trivial.

```lean
structure ComplexParking.IsCRG {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) : Prop
number of parameters: 2
parents:
  ComplexParking.IsCRG.toIsFinIrr : ComplexParking.IsFinIrr W
fields:
  ComplexParking.IsFinIrr.finite : Finite ↥W
  ComplexParking.IsFinIrr.irr : ∀ (U : Submodule ℂ (Fin n → ℂ)),
      (∀ (w : ↥W), ∀ x ∈ U, (ComplexParking.mat w).mulVec x ∈ U) → U = ⊥ ∨ U = ⊤
  ComplexParking.IsFinIrr.nontriv : ∃ (w : ↥W), w ≠ 1
  ComplexParking.IsCRG.gen : Subgroup.closure {r : ↥W | ComplexParking.IsRefl r} = ⊤
constructor:
  ComplexParking.IsCRG.mk {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (toIsFinIrr : ComplexParking.IsFinIrr W)
    (gen : Subgroup.closure {r : ↥W | ComplexParking.IsRefl r} = ⊤) : ComplexParking.IsCRG W
field notation resolution order:
  ComplexParking.IsCRG, ComplexParking.IsFinIrr
```

Uses: [`ComplexParking.IsFinIrr`](#def-complexparking-isfinirr), [`ComplexParking.IsRefl`](#def-complexparking-isrefl).

<a id="def-complexparking-isdegrees"></a>
**`ComplexParking.IsDegrees`** (line 2623). `d` is a list of the degrees of `W`.

```lean
def ComplexParking.IsDegrees : {n : ℕ} → Subgroup (GL (Fin n) ℂ) → (Fin n → ℕ) → Prop :=
fun {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (d : Fin n → ℕ) ↦
  ∃ (f : Fin n → MvPolynomial (Fin n) ℂ), ComplexParking.BasicInv W f d
```

Uses: [`ComplexParking.BasicInv`](#def-complexparking-basicinv).

### File `Library/MilnorBase/Noncrossing/InvariantTheory.lean`

<a id="def-ncl-dat-grad"></a>
**`NCL.Dat.grad`** (line 4267 of `Library/MilnorBase/Noncrossing/InvariantTheoryParts/Part1.lean`). The source file has no comment on this definition; its meaning is the text below.

```lean
def NCL.Dat.grad : {σ : Type} → MvPolynomial σ ℂ → (σ → ℂ) → σ → ℂ :=
fun {σ : Type} (f : MvPolynomial σ ℂ) (x : σ → ℂ) (s : σ) ↦ (MvPolynomial.eval x) ((MvPolynomial.pderiv s) f)
```

<a id="def-ncl-basicinv"></a>
**`NCL.BasicInv`** (line 4997). Basic invariants of `W`, over the complex numbers.

```lean
structure NCL.BasicInv {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (p : Fin n → MvPolynomial (Fin n) ℂ)
  (d : Fin n → ℕ) : Prop
number of parameters: 4
fields:
  NCL.BasicInv.hom : ∀ (j : Fin n), (p j).IsHomogeneous (d j)
  NCL.BasicInv.pos : ∀ (j : Fin n), 0 < d j
  NCL.BasicInv.inv : ∀ g ∈ W,
      ∀ (x : Fin n → ℂ) (j : Fin n), (MvPolynomial.eval ((NCL.cmat g).mulVec x)) (p j) = (MvPolynomial.eval x) (p j)
  NCL.BasicInv.alg : AlgebraicIndependent ℂ p
  NCL.BasicInv.gen : ∀ (f : MvPolynomial (Fin n) ℂ),
      (∀ g ∈ W, ∀ (x : Fin n → ℂ), (MvPolynomial.eval ((NCL.cmat g).mulVec x)) f = (MvPolynomial.eval x) f) →
        ∃ (q : MvPolynomial (Fin n) ℂ), f = (MvPolynomial.aeval p) q
constructor:
  NCL.BasicInv.mk {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ}
    (hom : ∀ (j : Fin n), (p j).IsHomogeneous (d j)) (pos : ∀ (j : Fin n), 0 < d j)
    (inv :
      ∀ g ∈ W,
        ∀ (x : Fin n → ℂ) (j : Fin n), (MvPolynomial.eval ((NCL.cmat g).mulVec x)) (p j) = (MvPolynomial.eval x) (p j))
    (alg : AlgebraicIndependent ℂ p)
    (gen :
      ∀ (f : MvPolynomial (Fin n) ℂ),
        (∀ g ∈ W, ∀ (x : Fin n → ℂ), (MvPolynomial.eval ((NCL.cmat g).mulVec x)) f = (MvPolynomial.eval x) f) →
          ∃ (q : MvPolynomial (Fin n) ℂ), f = (MvPolynomial.aeval p) q) :
    NCL.BasicInv W p d
```

Uses: [`NCL.cmat`](VERIFY.md#def-ncl-cmat), [`NCL.EV`](VERIFY.md#def-ncl-ev).

### File `Library/MilnorBase/RootSystem/FormB.lean`

<a id="def-f16-parabolic"></a>
**`F16.parabolic`** (line 100). The standard parabolic subgroup `W_J` of a Coxeter system: the subgroup generated by the simple reflections `s_j`, `j ∈ J`.

```lean
def F16.parabolic.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set B → Subgroup W :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B) ↦
  Subgroup.closure (cs.simple '' J)
```

<a id="def-f16-isrootreflection"></a>
**`F16.IsRootReflection`** (line 176). The source file has no comment on this definition; its meaning is the text below.

```lean
def F16.IsRootReflection.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → W → Prop :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β : B →₀ ℝ) (t : W) ↦
  ∃ (w : W) (i : B),
    ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) = β ∧ t = w * cs.simple i * w⁻¹
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-f16-rootrefl"></a>
**`F16.rootRefl`** (line 321). The source file has no comment on this definition; its meaning is the text below.

```lean
def F16.rootRefl : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (β : B →₀ ℝ) ↦
  Classical.epsilon (F16.IsRootReflection cs β)
```

Uses: [`F16.IsRootReflection`](#def-f16-isrootreflection).

### File `Library/MilnorBase/Strong/Definitions.lean`

<a id="def-parkstrong-pideal"></a>
**`PARKSTRONG.pideal`** (line 45). The ideal `(Θ - x)`.

```lean
def PARKSTRONG.pideal : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → Ideal (MvPolynomial (Fin n) ℂ) :=
fun {n : ℕ} (θ : Fin n → MvPolynomial (Fin n) ℂ) ↦ Ideal.span (Set.range fun (i : Fin n) ↦ θ i - MvPolynomial.X i)
```

### File `Library/MilnorBase/Strong/EverySystem.lean`

<a id="def-parkdegen-denom"></a>
**`PARKDEGEN.denom`** (line 320). The denominators of the local ring at `v`: the classes, modulo the coordinates of `T - id`, of the polynomials that are not `0` at `v`.

```lean
def PARKDEGEN.denom : {n : ℕ} →
  (T : Fin n → MvPolynomial (Fin n) ℂ) → (Fin n → ℂ) → Submonoid (MvPolynomial (Fin n) ℂ ⧸ PARKSTRONG.pideal T) :=
fun {n : ℕ} (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) ↦
  Submonoid.map (Ideal.Quotient.mk (PARKSTRONG.pideal T))
    { carrier := {p : MvPolynomial (Fin n) ℂ | (MvPolynomial.eval v) p ≠ 0}, mul_mem' := @PARKDEGEN.denom._proof_3 n v,
      one_mem' := PARKDEGEN.denom._proof_4 v }
```

Uses: [`PARKSTRONG.pideal`](#def-parkstrong-pideal).

<a id="def-parkdegen-mult"></a>
**`PARKDEGEN.mult`** (line 331). **the multiplicity** of `v` as a solution of `T(v) = v`: the dimension of the local ring at `v` of the quotient of `ℂ[V]` by the coordinates of `T - id`.

```lean
def PARKDEGEN.mult : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → (Fin n → ℂ) → ℕ :=
fun {n : ℕ} (T : Fin n → MvPolynomial (Fin n) ℂ) (v : Fin n → ℂ) ↦ Module.finrank ℂ (Localization (PARKDEGEN.denom T v))
```

Uses: [`PARKSTRONG.pideal`](#def-parkstrong-pideal), [`PARKDEGEN.denom`](#def-parkdegen-denom).

### File `Library/MilnorLevelOne/FlatNearVertex.lean`

<a id="def-k1-fanvm-lnk"></a>
**`K1.FANVM.lnk`** (line 281). The facet `A'_c` of the fan of `W_c`: the vertices whose image is in `A`.

```lean
def K1.FANVM.lnk : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [inst_3 : Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {m : ℕ} →
                  1 ≤ m →
                    {i : B} →
                      {r : ℕ} →
                        {P : Fin r → Set B} →
                          {s' : (c : Fin r) → ↑(P c) → ↑(P c)} →
                            FUSSLINK.Comps M {i} P →
                              (∀ (c : Fin r) (j : ↑(P c)),
                                  ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
                                        (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
                                      (F16.simpleRoot j) =
                                    -F16.simpleRoot (s' c j)) →
                                B →
                                  ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                                    ((c : Fin r) → ℤ × ↑(P c) → ℝ) →
                                      W → (c : Fin r) → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Finset (TUBE.Vx ↑(P c)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {i : B} {r : ℕ} {P : Fin r → Set B}
    {s' : (c : Fin r) → ↑(P c) → ↑(P c)} (hP : FUSSLINK.Comps M {i} P)
    (hs :
      ∀ (c : Fin r) (j : ↑(P c)),
        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
            (F16.simpleRoot j) =
          -F16.simpleRoot (s' c j))
    (i_1 : B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (g : W) (c : Fin r)
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {v ∈ (K1.FLATCHARTS.MP (K1.FANVM.lnk._proof_2 hP c) (FUSSLINK.pchi χ (P c)) hm2 (hs c)).V |
    LINKM.ph cs i_1 κ τ g c v ∈ A}
```

Uses: [`FLATCHARTS.PM.V`](#def-flatcharts-pm-v), [`LINKM.ph`](VERIFY-DEFINITIONS-2.md#def-linkm-ph), [`FLATCHARTS.cdec`](#def-flatcharts-cdec), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](#def-tube-vx), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`K1.FLATCHARTS.MP`](#def-k1-flatcharts-mp), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-k1-fanvm-pz"></a>
**`K1.FANVM.pz`** (line 542). **THE POINT MAP** `p_c : {ψ_u > 0} → V'_c` of Lemma FANV.

```lean
def K1.FANVM.pz : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [inst_3 : Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} →
                    1 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          {i : B} →
                            {r : ℕ} →
                              {P : Fin r → Set B} →
                                {s' : (c : Fin r) → ↑(P c) → ↑(P c)} →
                                  {κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B} →
                                    {τ : (c : Fin r) → ℤ × ↑(P c) → ℝ} →
                                      FUSSLINK.Comps M {i} P →
                                        (∀ (c : Fin r) (j : ↑(P c)),
                                            ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
                                                  (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
                                                (F16.simpleRoot j) =
                                              -F16.simpleRoot (s' c j)) →
                                          LINKM.FACETS cs χ st m i P s' κ τ →
                                            LINKM.WALLS cs χ st m i P s' κ τ →
                                              W → (c : Fin r) → (B →₀ ℝ) × (B →₀ ℝ) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    {i : B} {r : ℕ} {P : Fin r → Set B} {s' : (c : Fin r) → ↑(P c) → ↑(P c)} {κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B}
    {τ : (c : Fin r) → ℤ × ↑(P c) → ℝ} (hP : FUSSLINK.Comps M {i} P)
    (hs :
      ∀ (c : Fin r) (j : ↑(P c)),
        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
            (F16.simpleRoot j) =
          -F16.simpleRoot (s' c j))
    (hF : LINKM.FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (g : W) (c : Fin r) ↦
  Classical.choose (K1.FANVM.pz._proof_1 hM χ hm2 hst hP hs hF hW g c)
```

Uses: [`LINKM.ph`](VERIFY-DEFINITIONS-2.md#def-linkm-ph), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FLATCHARTS.PM.At`](#def-flatcharts-pm-at), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FANVM.Rl`](#def-fanvm-rl), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FLATCHARTS.PM`](#def-flatcharts-pm), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`K1.FANVM.lnk`](#def-k1-fanvm-lnk), [`LINKM.WALLS`](VERIFY-DEFINITIONS-2.md#def-linkm-walls), [`LINKM.vt`](VERIFY-DEFINITIONS-2.md#def-linkm-vt), [`LINKM.FACETS`](VERIFY-DEFINITIONS-2.md#def-linkm-facets), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`K1.FLATCHARTS.MP`](#def-k1-flatcharts-mp), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorLevels/InvariantFibres.lean`

<a id="def-crgfib-isinvform"></a>
**`CRGFIB.IsInvForm`** (line 725). `F` is invariant under `W`.

```lean
def CRGFIB.IsInvForm : {n : ℕ} → Subgroup (GL (Fin n) ℂ) → MvPolynomial (Fin n) ℂ → Prop :=
fun {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (F : MvPolynomial (Fin n) ℂ) ↦
  ∀ (w : ↥W) (x : Fin n → ℂ), (MvPolynomial.eval ((ComplexParking.mat w).mulVec x)) F = (MvPolynomial.eval x) F
```

Uses: [`ComplexParking.mat`](#def-complexparking-mat).

<a id="def-crgfib-orb"></a>
**`CRGFIB.orb`** (line 803). The orbits of `W` on `{F = 1}`.

```lean
def CRGFIB.orb : {n : ℕ} → Subgroup (GL (Fin n) ℂ) → (F : MvPolynomial (Fin n) ℂ) → Setoid (CRGFIB.Fib F) :=
fun {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (F : MvPolynomial (Fin n) ℂ) ↦
  { r := fun (v v' : CRGFIB.Fib F) ↦ ∃ (w : ↥W), (ComplexParking.mat w).mulVec ↑v = ↑v',
    iseqv := CRGFIB.orb._proof_1 W F }
```

Uses: [`ComplexParking.mat`](#def-complexparking-mat), [`CRGFIB.Fib`](VERIFY-DEFINITIONS-2.md#def-crgfib-fib).

<a id="def-crgfib-isreflgroup"></a>
**`CRGFIB.IsReflGroup`** (line 866). A finite group that is generated by complex reflections; it can be reducible or trivial.

```lean
structure CRGFIB.IsReflGroup {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) : Prop
number of parameters: 2
fields:
  CRGFIB.IsReflGroup.finite : Finite ↥W
  CRGFIB.IsReflGroup.gen : Subgroup.closure {r : ↥W | ComplexParking.IsRefl r} = ⊤
constructor:
  CRGFIB.IsReflGroup.mk {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (finite : Finite ↥W)
    (gen : Subgroup.closure {r : ↥W | ComplexParking.IsRefl r} = ⊤) : CRGFIB.IsReflGroup W
```

Uses: [`ComplexParking.IsRefl`](#def-complexparking-isrefl).

<a id="def-crgfib-iscritform"></a>
**`CRGFIB.IsCritForm`** (line 871). `F` is a `W`-invariant form of degree `N`, and `dF(v) = 0` only at `v = 0`.

```lean
structure CRGFIB.IsCritForm {n : ℕ} (W : Subgroup (GL (Fin n) ℂ)) (N : ℕ) (F : MvPolynomial (Fin n) ℂ) : Prop
number of parameters: 4
fields:
  CRGFIB.IsCritForm.hom : F.IsHomogeneous N
  CRGFIB.IsCritForm.inv : CRGFIB.IsInvForm W F
  CRGFIB.IsCritForm.crit : ∀ (v : Fin n → ℂ), NCL.Dat.grad F v = 0 → v = 0
constructor:
  CRGFIB.IsCritForm.mk {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} {N : ℕ} {F : MvPolynomial (Fin n) ℂ}
    (hom : F.IsHomogeneous N) (inv : CRGFIB.IsInvForm W F) (crit : ∀ (v : Fin n → ℂ), NCL.Dat.grad F v = 0 → v = 0) :
    CRGFIB.IsCritForm W N F
```

Uses: [`NCL.Dat.grad`](#def-ncl-dat-grad), [`CRGFIB.IsInvForm`](#def-crgfib-isinvform).

<a id="def-crgfib-iswedge"></a>
**`CRGFIB.IsWedge`** (line 877). `X` has the homotopy type of a wedge of `m` spheres of dimension `d - 1`; for `d = 0` it is empty (the sphere of dimension -1).

```lean
def CRGFIB.IsWedge : (X : Type) → [TopologicalSpace X] → ℕ → ℕ → Prop :=
fun (X : Type) [TopologicalSpace X] (d m : ℕ) ↦
  (d = 0 → IsEmpty X) ∧ (0 < d → PaperIV.HomotopyEquivalent X (PaperIV.SphereWedge (d - 1) m))
```

Uses: [`PaperIV.wedgeRelation`](VERIFY-DEFINITIONS-2.md#def-paperiv-wedgerelation), [`PaperIV.UnitSphere`](VERIFY-DEFINITIONS-2.md#def-paperiv-unitsphere), [`PaperIV.SphereWedge`](VERIFY-DEFINITIONS-2.md#def-paperiv-spherewedge), [`PaperIV.HomotopyEquivalent`](VERIFY-DEFINITIONS-2.md#def-paperiv-homotopyequivalent).

### File `Library/MilnorLevels/LevelOneReduction.lean`

<a id="def-levone-rep"></a>
**`LEVONE.Rep`** (line 61). `x` has the coordinates `l` in the cone `c`.

```lean
def LEVONE.Rep : {N ι : Type} →
  [inst : NormedAddCommGroup N] → [NormedSpace ℝ N] → (ι → N) → Finset (Finset ι) → N → Finset ι → (ι → ℝ) → Prop :=
fun {N ι : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] (r : ι → N) (Φ : Finset (Finset ι)) (x : N) (c : Finset ι)
    (l : ι → ℝ) ↦
  c ∈ Φ ∧ (∀ (a : ι), 0 ≤ l a) ∧ (∀ a ∉ c, l a = 0) ∧ x = ∑ a ∈ c, l a • r a
```

<a id="def-levone-half"></a>
**`LEVONE.half`** (line 74). **the retraction**: keep the coordinates with `S`, drop the others.

```lean
def LEVONE.half : {N ι : Type} →
  [inst : NormedAddCommGroup N] →
    [inst_1 : NormedSpace ℝ N] →
      [FiniteDimensional ℝ N] →
        [inst_3 : LinearOrder ι] →
          (r : ι → N) → (Φ : Finset (Finset ι)) → (ι → Prop) → F74.IsCompleteFan ⊤ r Φ → N → N :=
fun {N ι : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [LinearOrder ι] (r : ι → N)
    (Φ : Finset (Finset ι)) (S : ι → Prop) (h : F74.IsCompleteFan ⊤ r Φ) (x : N) ↦
  ∑ a ∈ (LEVONE.rep_ex h x).choose, (if S a then (LEVONE.half._proof_1 r Φ h x).choose a else 0) • r a
```

Uses: [`LEVONE.Rep`](#def-levone-rep), [`F74.IsCompleteFan`](VERIFY.md#def-f74-iscompletefan).

<a id="def-levone-ff"></a>
**`LEVONE.FF`** (line 236). The fan.

```lean
def LEVONE.FF : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                F16.Bicolouring cs → {m : ℕ} → 1 ≤ m → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) ↦
  (LEVONE.fan_all hM χ hm).choose
```

Uses: [`FUSSRED.IsFussFan`](#def-fussred-isfussfan), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx).

<a id="def-levone-rcv"></a>
**`LEVONE.rcv`** (line 241). The ray of a vertex of a copy, in complex coordinates.

```lean
def LEVONE.rcv : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSSRED.Cop Bool (FUSS.FussVtx B) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
  (MILROT.kap cs) (FUSSRAY.ray χ m a.cp a.vx)
```

Uses: [`MILROT.kap`](#def-milrot-kap), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY.md#def-fussray-ray).

<a id="def-levone-eta"></a>
**`LEVONE.eta`** (line 244). `exp(πi/(mh+2))`.

```lean
def LEVONE.eta : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Complex.exp (↑(Real.pi / (↑m * ↑χ.order + 2)) * Complex.I)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-levone-cone"></a>
**`LEVONE.Cone`** (line 283). The cone over the first copy of `CPF^(m)(W)`.

```lean
def LEVONE.Cone : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {y : B → ℂ |
    ∃ s ∈ P1OF.cpfL cs χ m, y ∈ F74.coneOf (fun (v : FUSS.FussVtx B) ↦ LEVONE.rcv χ m { cp := false, vx := v }) s}
```

Uses: [`P1OF.cpfL`](VERIFY.md#def-p1of-cpfl), [`F74.coneOf`](VERIFY.md#def-f74-coneof), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`LEVONE.rcv`](#def-levone-rcv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx).

<a id="def-levone-rt0"></a>
**`LEVONE.rt0`** (line 300). The retraction onto the cone.

```lean
def LEVONE.rt0 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} → F16.IsIrreducible M → F16.Bicolouring cs → {m : ℕ} → 1 ≤ m → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) (y : B → ℂ) ↦
  LEVONE.half (LEVONE.rcv χ m) (LEVONE.FF hM χ hm) (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ a.cp = false)
    (LEVONE.FF_c hM χ hm) y
```

Uses: [`LEVONE.half`](#def-levone-half), [`FUSSRED.Cop.linearOrder`](VERIFY.md#def-fussred-cop-linearorder), [`LEVONE.FF`](#def-levone-ff), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`LEVONE.rcv`](#def-levone-rcv), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx).

<a id="def-levone-isinv"></a>
**`LEVONE.IsInv`** (line 1038). A `W`-invariant form of degree `D`.

```lean
structure LEVONE.IsInv {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ)
  (P : MvPolynomial B ℂ) : Prop
number of parameters: 8
fields:
  LEVONE.IsInv.hom : P.IsHomogeneous D
  LEVONE.IsInv.inv : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P
constructor:
  LEVONE.IsInv.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {D : ℕ}
    {P : MvPolynomial B ℂ} (hom : P.IsHomogeneous D)
    (inv : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P) :
    LEVONE.IsInv cs D P
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc).

### File `Library/MilnorSteps/BallReg.lean`

<a id="def-plz5-ispc"></a>
**`PLZ5.IsPc`** (line 163). **`P` is the coordinate of the print at `z_v`** (paragraph before (eq:qPj)): admissible at `z_v`, it maps `C^j` near `z_v` into `C'^j`, and `q_l = q'_l ∘ P` there; `C^j = e C`, `C'^j = e' C'` with `e = 1` or `ζ^(-m)`.

```lean
structure PLZ5.IsPc {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (p : B → (B → ℂ) → ℂ)
  (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ) (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ) : Prop
number of parameters: 17
fields:
  PLZ5.IsPc.loc : ∀ (c : Fin r),
      VROT.IsLocC cs χ m (P c) (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) (t c) (P0 c)
  PLZ5.IsPc.val : ∀ᶠ (x : B → ℝ) in nhds ⇑(TWM.fundW M i),
      x ∈ OBEDGE.oCh M →
        ∀ (c : Fin r),
          ∃ x' ∈ OBEDGE.oCh (F13.restrictMatrix M (P c)),
            P0 c (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c x) =
                PLZ5.zq (FUSSLINK.pchi χ (P c)) m (χ.colour i) • OBEDGE.re2c x' ∧
              ∀ (l : ↑(P c)), p (↑l) (OBEDGE.re2c x) = p' c l (OBEDGE.re2c x')
constructor:
  PLZ5.IsPc.mk {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B} {p : B → (B → ℂ) → ℂ}
    {p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ} {t : Fin r → ℂ} {P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ}
    (loc :
      ∀ (c : Fin r), VROT.IsLocC cs χ m (P c) (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) (t c) (P0 c))
    (val :
      ∀ᶠ (x : B → ℝ) in nhds ⇑(TWM.fundW M i),
        x ∈ OBEDGE.oCh M →
          ∀ (c : Fin r),
            ∃ x' ∈ OBEDGE.oCh (F13.restrictMatrix M (P c)),
              P0 c (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c x) =
                  PLZ5.zq (FUSSLINK.pchi χ (P c)) m (χ.colour i) • OBEDGE.re2c x' ∧
                ∀ (l : ↑(P c)), p (↑l) (OBEDGE.re2c x) = p' c l (OBEDGE.re2c x')) :
    PLZ5.IsPc cs χ m i P p p' t P0
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VROT.IsLocC`](VERIFY-DEFINITIONS-2.md#def-vrot-islocc), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`OBEDGE.oCh`](VERIFY-DEFINITIONS-2.md#def-obedge-och), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`PLZ5.zq`](#def-plz5-zq-2), [`OBEDGE.re2c`](VERIFY-DEFINITIONS-2.md#def-obedge-re2c), [`TWM.fundW`](VERIFY.md#def-twm-fundw).

### File `Library/MilnorSteps/CKApply.lean`

<a id="def-plz5-flatch"></a>
**`PLZ5.FlatCh`** (line 69). The flat charts of the regular part: homeomorphisms `c` from an open set without mirror points onto an open set of `ℂ^B` such that on each star `c = T_A Q^A` and `Q^A = S_A c` with real matrices.

```lean
def PLZ5.FlatCh : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → (B → B) → ℕ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) ↦
  (∀ z ∈ c.source, ¬FLATCHARTS.OnMir cs z) ∧ ∃ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)), EXTENDM.FCh χ st m z₀ c
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`EXTENDM.FCh`](#def-extendm-fch), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir).

<a id="def-plz5-compat"></a>
**`PLZ5.Compat`** (line 73). `c` and `c'` are holomorphic in each other where both are defined.

```lean
def PLZ5.Compat : {B : Type} →
  [Fintype B] →
    OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ) → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ) → Prop :=
fun {B : Type} [Fintype B] (c c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) ↦
  ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c' (↑c.symm x)) (c.target ∩ ↑c.symm ⁻¹' c'.source) ∧
    ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c (↑c'.symm x)) (c'.target ∩ ↑c'.symm ⁻¹' c.source)
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop).

<a id="def-plz5-iscx"></a>
**`PLZ5.IsCx`** (line 77). A structure of a complex manifold on `𝓜 ∖ {0}`, as a maximal holomorphic atlas, that extends the structure of the regular part.

```lean
structure PLZ5.IsCx {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) : Prop
number of parameters: 10
fields:
  PLZ5.IsCx.src : ∀ c ∈ 𝒜, 0 ∉ c.source
  PLZ5.IsCx.cov : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), z ≠ 0 → ∃ c ∈ 𝒜, z ∈ c.source
  PLZ5.IsCx.hol : ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, PLZ5.Compat c c'
  PLZ5.IsCx.max : ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
      0 ∉ c.source → (∀ c' ∈ 𝒜, PLZ5.Compat c c') → c ∈ 𝒜
  PLZ5.IsCx.ext : ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), PLZ5.FlatCh cs χ st m c → c ∈ 𝒜
constructor:
  PLZ5.IsCx.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))}
    (src : ∀ c ∈ 𝒜, 0 ∉ c.source) (cov : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), z ≠ 0 → ∃ c ∈ 𝒜, z ∈ c.source)
    (hol : ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, PLZ5.Compat c c')
    (max :
      ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), 0 ∉ c.source → (∀ c' ∈ 𝒜, PLZ5.Compat c c') → c ∈ 𝒜)
    (ext : ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), PLZ5.FlatCh cs χ st m c → c ∈ 𝒜) :
    PLZ5.IsCx cs χ st m 𝒜
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.Compat`](#def-plz5-compat), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.FlatCh`](#def-plz5-flatch).

<a id="def-plz5-hol"></a>
**`PLZ5.Hol`** (line 85). `f` is holomorphic for the atlas.

```lean
def PLZ5.Hol : {B : Type} →
  [Fintype B] →
    Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) → ((B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) → Prop :=
fun {B : Type} [Fintype B] (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)))
    (f : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∀ c ∈ 𝒜, ∀ c' ∈ 𝒜, ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c' (f (↑c.symm x))) (c.target ∩ ↑c.symm ⁻¹' f ⁻¹' c'.source)
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop).

<a id="def-plz5-ahol"></a>
**`PLZ5.AHol`** (line 89). `f` is antiholomorphic for the atlas: its composition with the complex conjugation of the coordinates is holomorphic.

```lean
def PLZ5.AHol : {B : Type} →
  [Fintype B] →
    Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) → ((B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) → Prop :=
fun {B : Type} [Fintype B] (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)))
    (f : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∀ c ∈ 𝒜,
    ∀ c' ∈ 𝒜,
      ContDiffOn ℂ 1 (fun (x : B → ℂ) (i : B) ↦ (starRingEnd ℂ) (↑c' (f (↑c.symm x)) i))
        (c.target ∩ ↑c.symm ⁻¹' f ⁻¹' c'.source)
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop).

<a id="def-plz5-um"></a>
**`PLZ5.uM`** (line 93). The complex coordinates of the period map from the fan to the system.

```lean
def PLZ5.uM : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → CLCHART.VC cs ≃ₜ CLCHART.VC cs → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  (ENDN.tv cs).trans (Φ'.symm.trans (CLFOLDOPP.vcH cs))
```

Uses: [`ENDN.tv`](#def-endn-tv), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`CLFOLDOPP.vcH`](#def-clfoldopp-vch), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc).

<a id="def-plz5-at0"></a>
**`PLZ5.At0`** (line 96). The atlas of all charts that are holomorphic in the coordinates `u`.

```lean
def PLZ5.At0 : {B : Type} →
  [Fintype B] → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ) → Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) :=
fun {B : Type} [Fintype B] (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) ↦
  {c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ) |
    0 ∉ c.source ∧
      ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c (u.symm x)) (⇑u.symm ⁻¹' c.source) ∧
        ContDiffOn ℂ 1 (fun (y : B → ℂ) ↦ u (↑c.symm y)) c.target}
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop).

<a id="def-plz5-u0"></a>
**`PLZ5.u0`** (line 113). The coordinates `u` outside of 0.

```lean
def PLZ5.u0 : {B : Type} → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ) → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ) :=
fun {B : Type} (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) ↦ u.toOpenPartialHomeomorph.restrOpen {0}ᶜ PLZ5.u0._proof_1
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop).

### File `Library/MilnorSteps/ConjugationActions.lean`

<a id="def-pldih-unit-dihall"></a>
**`PLDIH.UNIT_DIHALL`** (line 207). The proposition that `PLDIH.dihall` proves.

```lean
def PLDIH.UNIT_DIHALL : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (st : B → B),
          (∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) →
            ∀ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
              EXTENDM.IsHolForm cs χ st m Φ' →
                ∀ (AC : MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
                  PLDIH.IsCj cs (m * χ.order + 2) AC →
                    (∀ (g : PLDIH.DG cs (m * χ.order + 2)),
                        ∀ z ∈ SETCMP.KC cs χ st m Φ', SMul.smul g z ∈ SETCMP.KC cs χ st m Φ') ∧
                      (∀ (P₀ : MvPolynomial B ℂ),
                          P₀.IsHomogeneous (m * χ.order + 2) →
                            (∀ (w : W) (z : B → ℂ),
                                (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀) →
                              (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P₀).re) →
                                ∃ (P : MvPolynomial B ℂ),
                                  MILROT.IsGood cs (m * χ.order + 2) P ∧
                                    (∀ (z : B → ℂ),
                                        (MvPolynomial.eval (MILROT.cjv z)) P =
                                          (starRingEnd ℂ) ((MvPolynomial.eval z) P)) ∧
                                      ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) ∧
                        ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P),
                          (∀ (z : B → ℂ),
                              (MvPolynomial.eval (MILROT.cjv z)) P = (starRingEnd ℂ) ((MvPolynomial.eval z) P)) →
                            (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) →
                              ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m))
                                (h : PLDIH.IsDih χ m s a),
                                ∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hP.Lev)),
                                  (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                      ↑(f (g • t)) = SMul.smul g ↑(f t)) ∧
                                    ∃ (f' : C(↥hP.Lev, HXP3T95HT.R (MILROT.Kx χ m))),
                                      (∀ (w : W) (i : ZMod (m * χ.order + 2)) (x y : ↥hP.Lev),
                                          ↑y = SMul.smul (w, DihedralGroup.r i) ↑x →
                                            f' y = (w, DihedralGroup.r i) • f' x) ∧
                                        (∃ (H :
                                            C(↑unitInterval × HXP3T95HT.R (MILROT.Kx χ m),
                                              HXP3T95HT.R (MILROT.Kx χ m))),
                                            (∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), H (0, t) = f' (f t)) ∧
                                              (∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), H (1, t) = t) ∧
                                                ∀ (u : ↑unitInterval) (w : W) (i : ZMod (m * χ.order + 2))
                                                  (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                                  H (u, (w, DihedralGroup.r i) • t) =
                                                    (w, DihedralGroup.r i) • H (u, t)) ∧
                                          ∃ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                                            (∀ (x : ↥hP.Lev), H (0, x) = f (f' x)) ∧
                                              (∀ (x : ↥hP.Lev), H (1, x) = x) ∧
                                                ∀ (u : ↑unitInterval) (w : W) (i : ZMod (m * χ.order + 2))
                                                  (x y : ↥hP.Lev),
                                                  ↑y = SMul.smul (w, DihedralGroup.r i) ↑x →
                                                    ↑(H (u, y)) = SMul.smul (w, DihedralGroup.r i) ↑(H (u, x))
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`PLDIH.IsCj`](VERIFY.md#def-pldih-iscj), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`PLDIH.IsDih`](VERIFY.md#def-pldih-isdih), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`PLDIH.DG`](VERIFY.md#def-pldih-dg), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorSteps/CoordWall.lean`

<a id="def-plz5-xc"></a>
**`PLZ5.Xc`** (line 157). The coordinate `x_l = ⟨α_l, ·⟩` of the first part of a point of the fan.

```lean
def PLZ5.Xc : {B : Type} → CoxeterMatrix B → B → (B →₀ ℝ) × (B →₀ ℝ) → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (l : B) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ ((VIII11M.ip M) (F16.simpleRoot l)) z.1
```

Uses: [`VIII11M.ip`](VERIFY.md#def-viii11m-ip), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `Library/MilnorSteps/DecayTop.lean`

<a id="def-plz1-scx"></a>
**`PLZ1.scx`** (line 127). The coefficients of `S`.

```lean
def PLZ1.scx : {n : ℕ} → ℕ → (Fin n → ℂ) → ℤ → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (k : ℤ) ↦ if 0 ≤ k then PLZ1.bb m x k else PLZ1.aa m x k
```

Uses: [`PLZ1.bb`](#def-plz1-bb), [`PLZ1.aa`](#def-plz1-aa).

<a id="def-plz1-mm"></a>
**`PLZ1.MM`** (line 136). The range of the sums.

```lean
def PLZ1.MM : ℕ → ℕ → ℤ :=
fun (n m : ℕ) ↦ 2 * ↑(m * (n - 1)) + 5
```

### File `Library/MilnorSteps/DimTwo.lean`

<a id="def-plz5-sta"></a>
**`PLZ5.stA`** (line 154). The action `e^t * z = ϱ_(κβ)(e^(κα) z)`, `t = α + iβ`, of `ℂ` on the fan side.

```lean
def PLZ5.stA : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ → (ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) → ℂ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (ro (EXTENDM.ka χ m * t.im)) (Real.exp (EXTENDM.ka χ m * t.re) • z)
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`EXTENDM.ka`](#def-extendm-ka).

<a id="def-plz5-xr"></a>
**`PLZ5.XR`** (line 157). The real flat given by a set `S` of roots.

```lean
def PLZ5.XR : {B : Type} → CoxeterMatrix B → Set (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) :=
fun {B : Type} (M : CoxeterMatrix B) (S : Set (B →₀ ℝ)) ↦ ⨅ b ∈ S, ((VIII11M.ip M) b).ker
```

Uses: [`VIII11M.ip`](VERIFY.md#def-viii11m-ip).

<a id="def-plz5-xc-2"></a>
**`PLZ5.XC`** (line 160). Its complexification in the coordinates of `V_ℂ`.

```lean
def PLZ5.XC : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B →₀ ℝ) → Submodule ℂ (B → ℂ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (S : Set (B →₀ ℝ)) ↦ ⨅ b ∈ S, (↑(CLFOLDOPP.pr M b)).ker
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr).

<a id="def-plz5-xmo"></a>
**`PLZ5.XMo`** (line 163). The points `≠ 0` of the flat on the fan side: `z` is on the mirrors of all `b ∈ S`.

```lean
def PLZ5.XMo : {B : Type} → CoxeterMatrix B → Set (B →₀ ℝ) → Type :=
fun {B : Type} (M : CoxeterMatrix B) (S : Set (B →₀ ℝ)) ↦ { z : (B →₀ ℝ) × (B →₀ ℝ) // z ≠ 0 ∧ ∀ b ∈ S, PLZ5.OnM M b z }
```

Uses: [`PLZ5.OnM`](#def-plz5-onm).

<a id="def-plz5-insttopologicalspacexmo"></a>
**`PLZ5.instTopologicalSpaceXMo`** (line 166). An instance: `TopologicalSpace (PLZ5.XMo M S)`.

```lean
@[instance_reducible] def PLZ5.instTopologicalSpaceXMo : {B : Type} →
  {M : CoxeterMatrix B} → (S : Set (B →₀ ℝ)) → TopologicalSpace (PLZ5.XMo M S) :=
fun {B : Type} {M : CoxeterMatrix B} (S : Set (B →₀ ℝ)) ↦
  { IsOpen := PLZ5.instTopologicalSpaceXMo._aux_1 S, isOpen_univ := PLZ5.instTopologicalSpaceXMo._proof_3 S,
    isOpen_inter := PLZ5.instTopologicalSpaceXMo._proof_4 S, isOpen_sUnion := PLZ5.instTopologicalSpaceXMo._proof_5 S }
```

Uses: [`PLZ5.XMo`](#def-plz5-xmo).

<a id="def-plz5-orbr"></a>
**`PLZ5.OrbR`** (line 239). Two points of the flat are in one orbit of the action `*`.

```lean
def PLZ5.OrbR : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          (S : Set (B →₀ ℝ)) →
            F16.Bicolouring cs →
              ℕ → (ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) → PLZ5.XMo M S → PLZ5.XMo M S → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (S : Set (B →₀ ℝ))
    (χ : F16.Bicolouring cs) (m : ℕ) (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (z z' : PLZ5.XMo M S) ↦
  ∃ (t : ℂ), ↑z' = PLZ5.stA χ m ro t ↑z
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.OnM`](#def-plz5-onm), [`PLZ5.stA`](#def-plz5-sta), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.XMo`](#def-plz5-xmo).

<a id="def-plz5-ux"></a>
**`PLZ5.uX`** (line 242). The homeomorphism of the flat on the fan side onto the complex linear space without 0.

```lean
def PLZ5.uX : {B : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        (S : Set (B →₀ ℝ)) →
          (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) →
            u 0 = 0 →
              (∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0) →
                PLZ5.XMo M S ≃ₜ { x : ↥(PLZ5.XC M S) // x ≠ 0 } :=
fun {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (S : Set (B →₀ ℝ)) (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ))
    (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0) ↦
  { toFun := fun (z : PLZ5.XMo M S) ↦ ⟨⟨u ↑z, PLZ5.uX._proof_1 S u hu z⟩, PLZ5.uX._proof_2 S u h0 hu z⟩,
    invFun := fun (x : { x : ↥(PLZ5.XC M S) // x ≠ 0 }) ↦ ⟨u.symm ↑↑x, PLZ5.uX._proof_3 S u h0 hu x⟩,
    left_inv := PLZ5.uX._proof_5 S u h0 hu, right_inv := PLZ5.uX._proof_8 S u h0 hu,
    continuous_toFun := PLZ5.uX._proof_11 S u h0 hu, continuous_invFun := PLZ5.uX._proof_12 S u h0 hu }
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.OnM`](#def-plz5-onm), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`PLZ5.XC`](#def-plz5-xc-2), [`PLZ5.XMo`](#def-plz5-xmo), [`PLZ5.instTopologicalSpaceXMo`](#def-plz5-insttopologicalspacexmo).

<a id="def-plz5-exf"></a>
**`PLZ5.exF`** (line 274). The function on the complex linear space that is `f` off 0.

```lean
def PLZ5.exF : {B : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        (S : Set (B →₀ ℝ)) →
          (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) →
            u 0 = 0 →
              (∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0) →
                (PLZ5.XMo M S → ℂ) → ↥(PLZ5.XC M S) → ℂ :=
fun {B : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (S : Set (B →₀ ℝ)) (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ))
    (h0 : u 0 = 0) (hu : ∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0)
    (f : PLZ5.XMo M S → ℂ) (x : ↥(PLZ5.XC M S)) ↦
  if h : x ≠ 0 then f ((PLZ5.uX S u h0 hu).symm ⟨x, h⟩) else 0
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.OnM`](#def-plz5-onm), [`PLZ5.uX`](#def-plz5-ux), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`PLZ5.XC`](#def-plz5-xc-2), [`PLZ5.XMo`](#def-plz5-xmo), [`PLZ5.instTopologicalSpaceXMo`](#def-plz5-insttopologicalspacexmo).

### File `Library/MilnorSteps/FanFacts.lean`

<a id="def-plz5-compl"></a>
**`PLZ5.Compl`** (line 28). `q` is a complement of `N` (a set of lifts of `m`-labels): `N` and the `m`-label of `q` form an `m`-cluster.

```lean
def PLZ5.Compl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (q : ℤ × B) ↦
  FUSSPL.IsPl χ q ∧ VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N q)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl).

<a id="def-plz5-nextcompl"></a>
**`PLZ5.NextCompl`** (line 31). `b₁` is the next complement of `b`, and `b` is the previous complement of `b₁`: both are complements of `N`, `t_b < t_(b₁) ≤ t_b + h`, and no complement of `N` other than `b` has a time in `[t_b, t_(b₁))`.

```lean
structure PLZ5.NextCompl {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b₁ : ℤ × B) : Prop
number of parameters: 12
fields:
  PLZ5.NextCompl.left : PLZ5.Compl χ st m N b
  PLZ5.NextCompl.right : PLZ5.Compl χ st m N b₁
  PLZ5.NextCompl.lo : b.1 < b₁.1
  PLZ5.NextCompl.hi : b₁.1 ≤ b.1 + ↑χ.order
  PLZ5.NextCompl.none : ∀ (q : ℤ × B), PLZ5.Compl χ st m N q → b.1 ≤ q.1 → q.1 < b₁.1 → q = b
constructor:
  PLZ5.NextCompl.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {N : Set (ℤ × B)} {b b₁ : ℤ × B} (left : PLZ5.Compl χ st m N b)
    (right : PLZ5.Compl χ st m N b₁) (lo : b.1 < b₁.1) (hi : b₁.1 ≤ b.1 + ↑χ.order)
    (none : ∀ (q : ℤ × B), PLZ5.Compl χ st m N q → b.1 ≤ q.1 → q.1 < b₁.1 → q = b) : PLZ5.NextCompl χ st m N b b₁
```

Uses: [`PLZ5.Compl`](#def-plz5-compl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-exrel"></a>
**`PLZ5.ExRel`** (line 39). The numbers `c_e` of the relation `d_b + d_(b₁) = ∑ c_e d_e`, `c_e ≥ 0`, where `e` runs through the lifts of `N` with `t_b < t_e < t_(b₁)`; `c` is `0` at all other `e`.

```lean
structure PLZ5.ExRel {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (N : Set (ℤ × B)) (b b₁ : ℤ × B) (c : ℤ × B →₀ ℝ) : Prop
number of parameters: 11
fields:
  PLZ5.ExRel.sup : ∀ e ∈ c.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1
  PLZ5.ExRel.nonneg : ∀ (e : ℤ × B), 0 ≤ c e
  PLZ5.ExRel.rel : FUSSPL.dv χ b + FUSSPL.dv χ b₁ = c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e
constructor:
  PLZ5.ExRel.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {N : Set (ℤ × B)} {b b₁ : ℤ × B} {c : ℤ × B →₀ ℝ}
    (sup : ∀ e ∈ c.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1) (nonneg : ∀ (e : ℤ × B), 0 ≤ c e)
    (rel : FUSSPL.dv χ b + FUSSPL.dv χ b₁ = c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e) : PLZ5.ExRel χ N b b₁ c
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-hw"></a>
**`PLZ5.Hw`** (line 46). The lifts `x ∈ C` with `s ≤ t_x ≤ s + h`.

```lean
def PLZ5.Hw : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Set (ℤ × B) → ℤ → Finset (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (C : Set (ℤ × B)) (s : ℤ) ↦
  {x ∈ Finset.Icc s (s + ↑χ.order) ×ˢ Finset.univ | x ∈ C}
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-matg"></a>
**`PLZ5.MatG`** (line 50). `G` is the matrix `G^(A,B)`: `d_b = ∑_a G_ab d_a` over the lifts `a` with `t_b - h ≤ t_a ≤ t_b`.

```lean
structure PLZ5.MatG {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) : Prop
number of parameters: 11
fields:
  PLZ5.MatG.root : ∀ b ∈ D, FUSSPL.dv χ b = ∑ a ∈ PLZ5.Hw χ C (b.1 - ↑χ.order), G a b • FUSSPL.dv χ a
  PLZ5.MatG.zero : ∀ b ∈ D, ∀ a ∈ C, ↑χ.order < b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → G a b = 0
constructor:
  PLZ5.MatG.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {C D : Set (ℤ × B)} {G : ℤ × B → ℤ × B → ℝ}
    (root : ∀ b ∈ D, FUSSPL.dv χ b = ∑ a ∈ PLZ5.Hw χ C (b.1 - ↑χ.order), G a b • FUSSPL.dv χ a)
    (zero : ∀ b ∈ D, ∀ a ∈ C, ↑χ.order < b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → G a b = 0) : PLZ5.MatG χ m C D G
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.Hw`](#def-plz5-hw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-math"></a>
**`PLZ5.MatH`** (line 55). `H` is the matrix `H^(A,B)`: `d_a = ∑_b H_ba d_b` over the lifts `b` with `t_a ≤ t_b ≤ t_a + h`.

```lean
structure PLZ5.MatH {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (m : ℕ) (C D : Set (ℤ × B)) (H : ℤ × B → ℤ × B → ℝ) : Prop
number of parameters: 11
fields:
  PLZ5.MatH.root : ∀ a ∈ C, FUSSPL.dv χ a = ∑ b ∈ PLZ5.Hw χ D a.1, H b a • FUSSPL.dv χ b
  PLZ5.MatH.zero : ∀ a ∈ C, ∀ b ∈ D, ↑χ.order < b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → H b a = 0
constructor:
  PLZ5.MatH.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {C D : Set (ℤ × B)} {H : ℤ × B → ℤ × B → ℝ}
    (root : ∀ a ∈ C, FUSSPL.dv χ a = ∑ b ∈ PLZ5.Hw χ D a.1, H b a • FUSSPL.dv χ b)
    (zero : ∀ a ∈ C, ∀ b ∈ D, ↑χ.order < b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → H b a = 0) : PLZ5.MatH χ m C D H
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.Hw`](#def-plz5-hw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorSteps/FctCongr.lean`

<a id="def-plz5-lpc"></a>
**`PLZ5.lpC`** (line 55). The loop `T_j` based at `C`: the path `κ` back to `int St(O)`, the turn `γ` with the join in `int St(s_j O)`, and `s_j κ`.

```lean
def PLZ5.lpC : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] →
      CoxeterSystem M W → ℕ → B → (ℝ → (B →₀ ℝ) × (B →₀ ℝ)) → (ℝ → (B →₀ ℝ) × (B →₀ ℝ)) → ℝ → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (m : ℕ) (j : B)
    (κ γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)) (s : ℝ) ↦
  if s ≤ 1 then κ (1 - s)
  else if s ≤ 2 then γ ((s - 1) * ((↑m + 1) * Real.pi + 1)) else (FUSSRAY.wL cs (cs.simple j)) (κ (s - 2))
```

Uses: [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl).

### File `Library/MilnorSteps/FibEx.lean`

<a id="def-plz5-stv"></a>
**`PLZ5.StV`** (line 52). The star `St(v)` of the vertex `v = v_i`.

```lean
def PLZ5.StV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → B → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (i : B) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) | 0 < FLATCHARTS.psiV χ st m z (PLZ5.vO cs χ st m i)}
```

Uses: [`PLZ5.vO`](#def-plz5-vo), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorSteps/FixedPlanes.lean`

<a id="def-z3planes-face"></a>
**`Z3Planes.Face`** (line 92). The faces of `K`: the components of the set of the nonzero vectors whose line does not meet `K`.

```lean
def Z3Planes.Face : {V : Type} → [inst : NormedAddCommGroup V] → [InnerProductSpace ℂ V] → Set V → Type :=
fun {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (K : Set V) ↦
  { C : Set V // ∃ x ∈ Fr1Pl.Uc K, C = connectedComponentIn (Fr1Pl.Uc K) x }
```

Uses: [`Fr1Pl.Uc`](#def-fr1pl-uc).

<a id="def-z3planes-spl"></a>
**`Z3Planes.SpL`** (line 311). `x` spans a special line of `E = E_H`: an element of the normalizer keeps the line of `x` and is not a scalar on `E`.

```lean
def Z3Planes.SpL : {G : Type} →
  [inst : Group G] →
    {E : Type} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : InnerProductSpace ℂ E] → [inst_3 : DistribMulAction G E] → [N3RATL.UA G E] → Subgroup G → E → Prop :=
fun {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) (x : E) ↦
  x ∈ N3RATL.EH E H ∧ x ≠ 0 ∧ ∃ g ∈ Subgroup.normalizer ↑H, Fr1G3.KeepL g x ∧ ¬Fr1G3.ScalarOn H g
```

Uses: [`Fr1G3.ScalarOn`](VERIFY-DEFINITIONS-2.md#def-fr1g3-scalaron), [`N3RATL.EH`](#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`Fr1G3.KeepL`](VERIFY-DEFINITIONS-2.md#def-fr1g3-keepl).

<a id="def-z3planes-inx"></a>
**`Z3Planes.InX`** (line 336). The line of `x` meets the period cone.

```lean
def Z3Planes.InX : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {E : Type} →
              [inst_2 : NormedAddCommGroup E] →
                [inst_3 : InnerProductSpace ℂ E] →
                  (cs : CoxeterSystem M W) →
                    F16.Bicolouring cs →
                      (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → (ROTHOM.VC B ≃ₗ[ℂ] E) → E → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (st : B → B)
    (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) (L : ROTHOM.VC B ≃ₗ[ℂ] E) (x : E) ↦
  ∃ (c : ℂ), c ≠ 0 ∧ (Fr1M.co cs L) (c • x) ∈ SETCMP.KC cs χ st m Φ'
```

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Fr1M.co`](#def-fr1m-co).

### File `Library/MilnorSteps/FlatSpan.lean`

<a id="def-plz5-inn"></a>
**`PLZ5.Inn`** (line 76). `z` is an interior point of the star of `A`.

```lean
def PLZ5.Inn : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  z ∈ FLATCHARTS.Stc χ st m A ∧ ∀ a ∈ A, 0 < FLATCHARTS.psiV χ st m z a
```

Uses: [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-isrot"></a>
**`PLZ5.IsRot`** (line 218). **the rotation** of the fan: a one-parameter group of homeomorphisms with the property (eq:rotstar) of the paper, and its other properties.

```lean
structure PLZ5.IsRot {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (R : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) : Prop
number of parameters: 10
fields:
  PLZ5.IsRot.zero : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (R 0) z = z
  PLZ5.IsRot.add : ∀ (s t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (R (s + t)) z = (R s) ((R t) z)
  PLZ5.IsRot.cont : Continuous fun (p : ℝ × (B →₀ ℝ) × (B →₀ ℝ)) ↦ (R p.1) p.2
  PLZ5.IsRot.star : ∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)),
      |t| < Real.pi / 2 →
        z ∈ FLATCHARTS.Stc χ st m A →
          (∀ s ∈ Set.Icc 0 1, ∀ a ∈ A, 0 ≤ (Complex.exp (↑(s * t) * Complex.I) * FLATCHARTS.QU χ st m A z a).re) →
            (R t) z ∈ FLATCHARTS.Stc χ st m A ∧
              ∀ a ∈ A, FLATCHARTS.QU χ st m A ((R t) z) a = Complex.exp (↑t * Complex.I) * FLATCHARTS.QU χ st m A z a
  PLZ5.IsRot.grp : ∀ (t : ℝ) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)),
      (R t) ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) ((R t) z)
  PLZ5.IsRot.scl : ∀ (t r : ℝ), 0 < r → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (R t) (r • z) = r • (R t) z
  PLZ5.IsRot.mir : ∀ (t : ℝ) (b : B →₀ ℝ),
      PLZ5.IsRoot cs b → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b ((R t) z) ↔ PLZ5.OnM M b z
  PLZ5.IsRot.conj : ∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.cjL B) ((R t) ((VIII11M.cjL B) z)) = (R (-t)) z
  PLZ5.IsRot.zeta : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (R (Real.pi / 2)) z = (VIII11M.ze χ m) z
constructor:
  PLZ5.IsRot.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {R : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)}
    (zero : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (R 0) z = z)
    (add : ∀ (s t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (R (s + t)) z = (R s) ((R t) z))
    (cont : Continuous fun (p : ℝ × (B →₀ ℝ) × (B →₀ ℝ)) ↦ (R p.1) p.2)
    (star :
      ∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ)),
        |t| < Real.pi / 2 →
          z ∈ FLATCHARTS.Stc χ st m A →
            (∀ s ∈ Set.Icc 0 1, ∀ a ∈ A, 0 ≤ (Complex.exp (↑(s * t) * Complex.I) * FLATCHARTS.QU χ st m A z a).re) →
              (R t) z ∈ FLATCHARTS.Stc χ st m A ∧
                ∀ a ∈ A, FLATCHARTS.QU χ st m A ((R t) z) a = Complex.exp (↑t * Complex.I) * FLATCHARTS.QU χ st m A z a)
    (grp : ∀ (t : ℝ) (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (R t) ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) ((R t) z))
    (scl : ∀ (t r : ℝ), 0 < r → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (R t) (r • z) = r • (R t) z)
    (mir :
      ∀ (t : ℝ) (b : B →₀ ℝ), PLZ5.IsRoot cs b → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b ((R t) z) ↔ PLZ5.OnM M b z)
    (conj : ∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.cjL B) ((R t) ((VIII11M.cjL B) z)) = (R (-t)) z)
    (zeta : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (R (Real.pi / 2)) z = (VIII11M.ze χ m) z) : PLZ5.IsRot cs χ st m R
```

Uses: [`VIII11M.cjL`](#def-viii11m-cjl), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`FLATCHARTS.QU`](#def-flatcharts-qu), [`VIII11M.ze`](#def-viii11m-ze), [`PLZ5.IsRoot`](#def-plz5-isroot), [`PLZ5.OnM`](#def-plz5-onm), [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorSteps/FlatYUniq.lean`

<a id="def-z3sec-yc"></a>
**`Z3Sec.YC`** (line 204). `Y_ℂ` for the smallest flat `Y` with `z ∈ Y_ℂ`: the points on all mirrors through `z`.

```lean
def Z3Sec.YC : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → (B → ℂ) → Submodule ℂ (B → ℂ) :=
fun {B W : Type} [inst : Fintype B] {M : CoxeterMatrix B} [inst_1 : Group W] (cs : CoxeterSystem M W) (z : B → ℂ) ↦
  { carrier := {y : B → ℂ | ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) z = 0 → (CLFOLDOPP.pr M b) y = 0},
    add_mem' := @Z3Sec.YC._proof_1 B W inst M inst_1 cs z, zero_mem' := Z3Sec.YC._proof_2 cs z,
    smul_mem' := Z3Sec.YC._proof_3 cs z }
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`F16.roots`](VERIFY.md#def-f16-roots).

<a id="def-z3sec-nz"></a>
**`Z3Sec.Nz`** (line 367). The positive roots that are not `0` at `z`.

```lean
def Z3Sec.Nz : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → (B → ℂ) → Finset (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (z : B → ℂ) ↦
  {b ∈ CLHREAL.PR cs | ¬(CLFOLDOPP.pr M b) z = 0}
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr).

<a id="def-z3sec-omy"></a>
**`Z3Sec.OmY`** (line 381). The right side of the restricted system `dw = m ∑_{b|_Y ≠ 0} dlog(b|_Y) π_b w` at the point `y` of `Y_ℂ`, as a linear map on `Y_ℂ`; the sum is over the positive roots `b` (of length 1) with `b(z) ≠ 0`, `π_b w = (b, w) b`.

```lean
def Z3Sec.OmY : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) → ℕ → (z : B → ℂ) → ↥(Z3Sec.YC cs z) → (B → ℂ) → ↥(Z3Sec.YC cs z) →L[ℂ] B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) (z : B → ℂ)
    (y : ↥(Z3Sec.YC cs z)) (x : B → ℂ) ↦
  ∑ b ∈ Z3Sec.Nz cs z,
    (↑m * ((CLFOLDOPP.pr M b) x / (CLFOLDOPP.pr M b) ↑y)) •
      (CLFOLDOPP.pr M b ∘SL (Z3Sec.YC cs z).subtypeL).smulRight (CLFOLDOPP.cv b)
```

Uses: [`Z3Sec.YC`](#def-z3sec-yc), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`Z3Sec.Nz`](#def-z3sec-nz), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv).

<a id="def-z3sec-isflaty"></a>
**`Z3Sec.IsFlatY`** (line 385). `w` is a solution of the restricted system on `N`, with values in `Y_ℂ`.

```lean
def Z3Sec.IsFlatY : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) → ℕ → (z : B → ℂ) → (↥(Z3Sec.YC cs z) → B → ℂ) → Set ↥(Z3Sec.YC cs z) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) (z : B → ℂ)
    (w : ↥(Z3Sec.YC cs z) → B → ℂ) (N : Set ↥(Z3Sec.YC cs z)) ↦
  ∀ y ∈ N, w y ∈ Z3Sec.YC cs z ∧ HasFDerivAt w (Z3Sec.OmY cs m z y (w y)) y
```

Uses: [`Z3Sec.YC`](#def-z3sec-yc), [`Z3Sec.OmY`](#def-z3sec-omy).

<a id="def-z3sec-by"></a>
**`Z3Sec.BY`** (line 434). The ball round `z` in `Y_ℂ`.

```lean
def Z3Sec.BY : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} → [inst_1 : Group W] → (cs : CoxeterSystem M W) → (z : B → ℂ) → ℝ → Set ↥(Z3Sec.YC cs z) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (z : B → ℂ) (ρ : ℝ) ↦
  {y : ↥(Z3Sec.YC cs z) | ↑y ∈ Metric.ball z ρ}
```

Uses: [`Z3Sec.YC`](#def-z3sec-yc).

<a id="def-z3sec-zr"></a>
**`Z3Sec.Zr`** (line 572). The flat function `f` on `S` vanishes on `Y_ℂ` near `z`.

```lean
def Z3Sec.Zr : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → (B → ℂ) → Set (B → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ))
    (f : (B → ℂ) → ℂ) ↦
  ∀ᶠ (y : B → ℂ) in nhds z, y ∈ Z3Sec.YC cs z → Filter.Tendsto f (nhdsWithin y S) (nhds 0)
```

Uses: [`Z3Sec.YC`](#def-z3sec-yc).

<a id="def-z3sec-kz"></a>
**`Z3Sec.Kz`** (line 1053). The space of the flat functions on `S` that vanish on `Y_ℂ` near `z`.

```lean
def Z3Sec.Kz : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) → (m : ℕ) → (B → ℂ) → (S : Set (B → ℂ)) → Submodule ℂ ↥(SOLM.Sol cs χ m S) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] {M : CoxeterMatrix B} [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (z : B → ℂ) (S : Set (B → ℂ)) ↦
  { carrier := {f : ↥(SOLM.Sol cs χ m S) | Z3Sec.Zr cs z S ↑f},
    add_mem' := @Z3Sec.Kz._proof_1 B W inst inst_1 M inst_2 inst_3 cs χ m z S,
    zero_mem' := Z3Sec.Kz._proof_2 cs χ m z S, smul_mem' := Z3Sec.Kz._proof_3 cs χ m z S }
```

Uses: [`SOLM.Sol`](#def-solm-sol), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Z3Sec.Zr`](#def-z3sec-zr).

### File `Library/MilnorSteps/FullLoops.lean`

<a id="def-plz5-zq-2"></a>
**`PLZ5.zq`** (line 29). The factor of the end point of the path: `1` for the first line of (eq:QC), `ζ^(-m)` for the second.

```lean
def PLZ5.zq : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (σ : Bool) ↦
  if σ = true then Complex.exp (↑(-(Real.pi * ↑m / (↑m * ↑χ.order + 2))) * Complex.I) else 1
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorSteps/FullSt.lean`

<a id="def-plz5-cham"></a>
**`PLZ5.Cham`** (line 37). The open chamber `C ⊂ V ⊂ V_ℂ`.

```lean
def PLZ5.Cham : {B' : Type} → [Fintype B'] → [DecidableEq B'] → CoxeterMatrix B' → (B' →₀ ℝ) × (B' →₀ ℝ) → Prop :=
fun {B' : Type} [Fintype B'] [DecidableEq B'] (M : CoxeterMatrix B') (z : (B' →₀ ℝ) × (B' →₀ ℝ)) ↦
  z.2 = 0 ∧ ∀ (j : B'), 0 < ((VIII11M.ip M) (F16.simpleRoot j)) z.1
```

Uses: [`VIII11M.ip`](VERIFY.md#def-viii11m-ip), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-plz5-fullst"></a>
**`PLZ5.FullSt`** (line 46). The statements (a) and (b') of `prop:full` for the map `Ψ`.

```lean
def PLZ5.FullSt : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs →
                ℕ →
                  (B → B) →
                    (ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) →
                      (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (st : B → B) (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ))
    (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) ↦
  Ψ 0 = 0 ∧
    ⇑Ψ '' {z : (B →₀ ℝ) × (B →₀ ℝ) | PLZ5.Cham M z} = {z : (B →₀ ℝ) × (B →₀ ℝ) | PLZ5.Cham M z} ∧
      (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), Ψ ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) (Ψ z)) ∧
        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), Ψ ((VIII11M.cjL B) z) = (VIII11M.cjL B) (Ψ z)) ∧
          (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), Ψ ((VIII11M.ze χ m) z) = (VIII11M.ze χ m) (Ψ z)) ∧
            (∀ (r : ℝ), 0 < r → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), Ψ (r ^ EXTENDM.ka χ m • z) = r • Ψ z) ∧
              (∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)),
                  CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ ((ro (EXTENDM.ka χ m * t)) z))) =
                    Complex.exp (↑t * Complex.I) • CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) ∧
                ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                  PLZ5.FlatCh cs χ st m c →
                    ∀ z ∈ c.source,
                      ∃ (G : (B → ℂ) → B → ℂ),
                        ENDN.IsFramem cs χ m G (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) ∧
                          ∃ (L : Matrix B B ℂ) (L' : Matrix B B ℂ) (b : B → ℂ) (b' : B → ℂ),
                            (∀ᶠ (z' : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z,
                                ↑c z' = L.mulVec (G (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z')))) + b) ∧
                              ∀ᶠ (z' : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z,
                                G (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z'))) = L'.mulVec (↑c z') + b'
```

Uses: [`VIII11M.cjL`](#def-viii11m-cjl), [`CLCHART.instAddCommGroupVC`](VERIFY.md#def-clchart-instaddcommgroupvc), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.Cham`](#def-plz5-cham), [`CLCHART.toVC`](VERIFY.md#def-clchart-tovc), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`VIII11M.ze`](#def-viii11m-ze), [`ENDN.IsFramem`](#def-endn-isframem), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY.md#def-clchart-instmodulerealvc), [`PLZ5.FlatCh`](#def-plz5-flatch), [`EXTENDM.ka`](#def-extendm-ka).

### File `Library/MilnorSteps/HalfO.lean`

<a id="def-plz5-che"></a>
**`PLZ5.chE`** (line 50). The end of the path: a point of `C` (`σ = false`) or of `ζ^(-m) C` (`σ = true`).

```lean
def PLZ5.chE : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → (B → ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (σ : Bool) (y : B → ℝ) ↦
  if σ = true then PLZ5.chZ χ m y else PLZ5.chP M y
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.chP`](#def-plz5-chp), [`PLZ5.chZ`](#def-plz5-chz).

### File `Library/MilnorSteps/ImEqOfReal.lean`

<a id="def-plz1-fromzero"></a>
**`PLZ1.FromZero`** (line 64). A path from a zero to `p`.

```lean
def PLZ1.FromZero : (ℂ → ℂ) → Set ℂ → ℂ → ℂ → Prop :=
fun (φ : ℂ → ℂ) (Pole : Set ℂ) (p v : ℂ) ↦
  ∃ (δ : ℝ → ℂ) (g : ℝ → ℂ) (s : ℝ) (t : ℝ), PLZ1.IsPath φ Pole δ g s t ∧ φ (δ s) = 0 ∧ δ t = p ∧ v = PLZ1.val δ g s t
```

Uses: [`PLZ1.IsPath`](#def-plz1-ispath), [`PLZ1.val`](#def-plz1-val).

<a id="def-plz1-upot"></a>
**`PLZ1.upot`** (line 69). `u(p) = |Im ∫ g|` over a path from a zero to `p`.

```lean
def PLZ1.upot : (ℂ → ℂ) → Set ℂ → ℂ → ℝ :=
fun (φ : ℂ → ℂ) (Pole : Set ℂ) (p : ℂ) ↦
  if h : φ p ≠ 0 ∧ ∃ (v : ℂ), PLZ1.FromZero φ Pole p v then |(PLZ1.upot._proof_1 φ Pole p h).choose.im| else 0
```

Uses: [`PLZ1.FromZero`](#def-plz1-fromzero).

### File `Library/MilnorSteps/InnConst.lean`

<a id="def-plz5-fl"></a>
**`PLZ5.Fl`** (line 63). `g` is near `z₀` a real flat function of the fan: on each star `St(A)` a real linear combination of the `Q^A_a`.

```lean
def PLZ5.Fl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → ((B →₀ ℝ) × (B →₀ ℝ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (g : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) ↦
  ∃ (T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
    ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
      ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
        z ∈ FLATCHARTS.Stc χ st m A → g z = ∑ a ∈ A, ↑(T A a) * FLATCHARTS.QU χ st m A z a
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`FLATCHARTS.QU`](#def-flatcharts-qu), [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-fct"></a>
**`PLZ5.FCt`** (line 67). `G t`, `0 ≤ t ≤ 1`, is a continuation of real flat functions along `γ`.

```lean
def PLZ5.FCt : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (ℝ → (B →₀ ℝ) × (B →₀ ℝ)) → (ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)) (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ) ↦
  ∀ t ∈ Set.Icc 0 1, PLZ5.Fl χ st m (γ t) (G t) ∧ ∀ᶠ (t' : ℝ) in nhdsWithin t (Set.Icc 0 1), G t' =ᶠ[nhds (γ t')] G t
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.Fl`](#def-plz5-fl).

<a id="def-plz5-vo"></a>
**`PLZ5.vO`** (line 71). The vertex `v_l = [v_l; ω_l]`.

```lean
@[reducible] def PLZ5.vO : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → B → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (l : B) ↦
  LINKM.vt χ st m l 1
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LINKM.vt`](VERIFY-DEFINITIONS-2.md#def-linkm-vt).

<a id="def-plz5-of"></a>
**`PLZ5.OF`** (line 74). The facet `O = {v_l : l ∈ I}`.

```lean
def PLZ5.OF : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  Finset.image (PLZ5.vO cs χ st m) Finset.univ
```

Uses: [`FLATCHARTS.cdec`](#def-flatcharts-cdec), [`PLZ5.vO`](#def-plz5-vo), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-isloop"></a>
**`PLZ5.IsLoop`** (line 77). **the path of the loop `T_l`** of (eq:monoM): it starts in the interior of `St(O)`, it is on no mirror, all facets on the way contain `O ∖ v_l`; the continuation of the chart `Q^O` along it turns `Q_l` counterclockwise by the angle `(m+1)π` and keeps the other coordinates; it ends in the interior of `St(s_l O)`.

```lean
structure PLZ5.IsLoop {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (l : B) (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)) : Prop
number of parameters: 12
fields:
  PLZ5.IsLoop.cont : ContinuousOn γ (Set.Icc 0 1)
  PLZ5.IsLoop.reg : ∀ t ∈ Set.Icc 0 1, ¬FLATCHARTS.OnMir cs (γ t)
  PLZ5.IsLoop.way : ∀ t ∈ Set.Icc 0 1, ∀ (k : B), k ≠ l → 0 < FLATCHARTS.psiV χ st m (γ t) (PLZ5.vO cs χ st m k)
  PLZ5.IsLoop.ini : PLZ5.Inn χ st m (PLZ5.OF cs χ st m) (γ 0)
  PLZ5.IsLoop.turn : ∀ (k : B),
      ∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
        PLZ5.FCt χ st m γ G ∧
          (G 0 =ᶠ[nhds (γ 0)] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
              FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m k)) ∧
            ∀ t ∈ Set.Icc 0 1,
              G t (γ t) =
                (if k = l then Complex.exp (↑(Real.pi * (↑m + 1) * t) * Complex.I) else 1) *
                  FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) (γ 0) (PLZ5.vO cs χ st m k)
  PLZ5.IsLoop.fin : PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple l)) (γ 1))
constructor:
  PLZ5.IsLoop.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {l : B} {γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)}
    (cont : ContinuousOn γ (Set.Icc 0 1)) (reg : ∀ t ∈ Set.Icc 0 1, ¬FLATCHARTS.OnMir cs (γ t))
    (way : ∀ t ∈ Set.Icc 0 1, ∀ (k : B), k ≠ l → 0 < FLATCHARTS.psiV χ st m (γ t) (PLZ5.vO cs χ st m k))
    (ini : PLZ5.Inn χ st m (PLZ5.OF cs χ st m) (γ 0))
    (turn :
      ∀ (k : B),
        ∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
          PLZ5.FCt χ st m γ G ∧
            (G 0 =ᶠ[nhds (γ 0)] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m k)) ∧
              ∀ t ∈ Set.Icc 0 1,
                G t (γ t) =
                  (if k = l then Complex.exp (↑(Real.pi * (↑m + 1) * t) * Complex.I) else 1) *
                    FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) (γ 0) (PLZ5.vO cs χ st m k))
    (fin : PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple l)) (γ 1))) : PLZ5.IsLoop cs χ st m l γ
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`FLATCHARTS.QU`](#def-flatcharts-qu), [`PLZ5.vO`](#def-plz5-vo), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.FCt`](#def-plz5-fct), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`PLZ5.OF`](#def-plz5-of), [`PLZ5.Inn`](#def-plz5-inn).

### File `Library/MilnorSteps/LemHBall.lean`

<a id="def-plz5-reach"></a>
**`PLZ5.Reach`** (line 120). Each point of `N_v°` is the end of a path in `N_v°` that starts in `C^j`.

```lean
def PLZ5.Reach : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [inst_1 : Finite W] →
          {M : CoxeterMatrix B} →
            {r : ℕ} →
              {P : Fin r → Set B} →
                (cs : CoxeterSystem M W) →
                  F16.Bicolouring cs →
                    (B → B) →
                      ℕ →
                        B →
                          ((c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))) →
                            ((B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) →
                              Set (VTX.US P) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} {P : Fin r → Set B}
    (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B)
    (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) (N : Set (VTX.US P)) ↦
  ∀ z ∈ PLZ5.StV cs χ st m i,
    PLZ5.Ptv Φ Pv z ∈ N →
      ¬FLATCHARTS.OnMir cs z →
        ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)) (ξ : B → ℝ),
          ContinuousOn γ (Set.Icc 0 1) ∧
            (∀ t ∈ Set.Icc 0 1, γ t ∈ PLZ5.StV cs χ st m i ∧ PLZ5.Ptv Φ Pv (γ t) ∈ N ∧ ¬FLATCHARTS.OnMir cs (γ t)) ∧
              (∀ (l : B), 0 < ξ l) ∧ γ 0 = PLZ5.chS χ m (χ.colour i) ξ ∧ γ 1 = z
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`PLZ5.StV`](#def-plz5-stv), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`PLZ5.Ptv`](#def-plz5-ptv), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`PLZ5.chS`](#def-plz5-chs), [`VTX.US`](VERIFY-DEFINITIONS-2.md#def-vtx-us), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc).

<a id="def-plz5-isbl"></a>
**`PLZ5.IsBl`** (line 125). A small convex neighbourhood of `0` that is invariant under `W'`, for example a small ball for an invariant norm.

```lean
structure PLZ5.IsBl {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} {P : Fin r → Set B}
  (cs : CoxeterSystem M W) (N : Set (VTX.US P)) : Prop
number of parameters: 10
fields:
  PLZ5.IsBl.op : IsOpen N
  PLZ5.IsBl.zero : 0 ∈ N
  PLZ5.IsBl.conv : Convex ℝ N
  PLZ5.IsBl.inv : ∀ (v : (c : Fin r) → ↥(F13.parabolic cs (P c))), ∀ u ∈ N, PLZ5.aU v u ∈ N
constructor:
  PLZ5.IsBl.mk {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} {P : Fin r → Set B}
    {cs : CoxeterSystem M W} {N : Set (VTX.US P)} (op : IsOpen N) (zero : 0 ∈ N) (conv : Convex ℝ N)
    (inv : ∀ (v : (c : Fin r) → ↥(F13.parabolic cs (P c))), ∀ u ∈ N, PLZ5.aU v u ∈ N) : PLZ5.IsBl cs N
```

Uses: [`PLZ5.aU`](#def-plz5-au), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`VTX.US`](VERIFY-DEFINITIONS-2.md#def-vtx-us).

### File `Library/MilnorSteps/LemHPz.lean`

<a id="def-plz5-act"></a>
**`PLZ5.ACt`** (line 53). `H t`, `0 ≤ t ≤ 1`, is an analytic continuation along `δ`: each `H t` is analytic at `δ t`, and `H t' = H t` near `δ t'` for `t'` near `t`.

```lean
def PLZ5.ACt : {E : Type} → [inst : NormedAddCommGroup E] → [NormedSpace ℂ E] → (ℝ → E) → (ℝ → E → ℂ) → Prop :=
fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (δ : ℝ → E) (H : ℝ → E → ℂ) ↦
  ∀ t ∈ Set.Icc 0 1, AnalyticAt ℂ (H t) (δ t) ∧ ∀ᶠ (t' : ℝ) in nhdsWithin t (Set.Icc 0 1), H t' =ᶠ[nhds (δ t')] H t
```

<a id="def-plz5-ptv"></a>
**`PLZ5.Ptv`** (line 97). The map `P̃_v = Ψ' ∘ P_v` of the print, `Pv = P_v`.

```lean
def PLZ5.Ptv : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [inst_1 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {r : ℕ} →
              {P : Fin r → Set B} →
                ((c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))) →
                  ((B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) →
                    (B →₀ ℝ) × (B →₀ ℝ) → VTX.US P :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {r : ℕ}
    {P : Fin r → Set B} (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) (z : (B →₀ ℝ) × (B →₀ ℝ)) (c : Fin r) ↦
  (PLZ5.uM (Φ c)) (Pv z c)
```

Uses: [`PLZ5.uM`](#def-plz5-um), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`VTX.US`](VERIFY-DEFINITIONS-2.md#def-vtx-us), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc).

<a id="def-plz5-au"></a>
**`PLZ5.aU`** (line 109). The action of `W' = ∏ W_c` on `V'_ℂ`.

```lean
def PLZ5.aU : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {r : ℕ} → {P : Fin r → Set B} → ((c : Fin r) → ↥(F13.parabolic cs (P c))) → VTX.US P → VTX.US P :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {r : ℕ}
    {P : Fin r → Set B} (v : (c : Fin r) → ↥(F13.parabolic cs (P c))) (u : VTX.US P) (c : Fin r) ↦
  (CLHREAL.wC (FUSSLINK.pcs cs (P c)) (v c)) (u c)
```

Uses: [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`CLHREAL.wC`](VERIFY-DEFINITIONS-2.md#def-clhreal-wc), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`VTX.US`](VERIFY-DEFINITIONS-2.md#def-vtx-us).

<a id="def-plz5-islemh"></a>
**`PLZ5.IsLemH`** (line 183). **the statement of Lemma A.15** for the function `h` on `N_v = {z ∈ St(v) : P̃_v(z) ∈ N}`.

```lean
structure PLZ5.IsLemH {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ}
  {P : Fin r → Set B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B)
  (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c)))
  (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) (p : B → (B → ℂ) → ℂ)
  (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ) (s : VTX.US P → B → ℂ) (N : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ) :
  Prop
number of parameters: 21
fields:
  PLZ5.IsLemH.nb : IsOpen N ∧ 0 ∈ N ∧ ∀ (v : (c : Fin r) → ↥(F13.parabolic cs (P c))), ∀ u ∈ N, PLZ5.aU v u ∈ N
  PLZ5.IsLemH.sec : ∀ u ∈ N, AnalyticAt ℂ s u ∧ ∀ (c : Fin r), P0 c (s u) = u c
  PLZ5.IsLemH.ext : ContinuousOn h {z : (B →₀ ℝ) × (B →₀ ℝ) | z ∈ PLZ5.StV cs χ st m i ∧ PLZ5.Ptv Φ Pv z ∈ N}
  PLZ5.IsLemH.inv : ∀ w ∈ F16.parabolic cs {j : B | j ≠ i},
      ∀ z ∈ PLZ5.StV cs χ st m i,
        PLZ5.Ptv Φ Pv z ∈ N →
          (FUSSRAY.wL cs w) z ∈ PLZ5.StV cs χ st m i ∧
            PLZ5.Ptv Φ Pv ((FUSSRAY.wL cs w) z) ∈ N ∧ h ((FUSSRAY.wL cs w) z) = h z
  PLZ5.IsLemH.ch : ∀ (ξ : B → ℝ),
      (∀ (l : B), 0 < ξ l) →
        PLZ5.Ptv Φ Pv (PLZ5.chS χ m (χ.colour i) ξ) ∈ N →
          PLZ5.chS χ m (χ.colour i) ξ ∈ PLZ5.StV cs χ st m i ∧
            (PLZ5.zq χ m (χ.colour i))⁻¹ • s (PLZ5.Ptv Φ Pv (PLZ5.chS χ m (χ.colour i) ξ)) ∈ OBEDGE.tube M ∧
              h (PLZ5.chS χ m (χ.colour i) ξ) =
                PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) ξ) i -
                  p i ((PLZ5.zq χ m (χ.colour i))⁻¹ • s (PLZ5.Ptv Φ Pv (PLZ5.chS χ m (χ.colour i) ξ)))
  PLZ5.IsLemH.one : ∀ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
      ContinuousOn γ (Set.Icc 0 1) →
        (∀ t ∈ Set.Icc 0 1, γ t ∈ PLZ5.StV cs χ st m i ∧ PLZ5.Ptv Φ Pv (γ t) ∈ N ∧ ¬FLATCHARTS.OnMir cs (γ t)) →
          ∀ (ξ : B → ℝ),
            (∀ (l : B), 0 < ξ l) →
              γ 0 = PLZ5.chS χ m (χ.colour i) ξ →
                (∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                    PLZ5.FCt χ st m γ G ∧
                      ∀ᶠ (ξ' : B → ℝ) in nhds ξ,
                        (∀ (l : B), 0 < ξ' l) →
                          G 0 (PLZ5.chS χ m (χ.colour i) ξ') =
                            PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) ξ') i) ∧
                  (∃ (H : ℝ → VTX.US P → ℂ),
                      PLZ5.ACt (fun (t : ℝ) ↦ PLZ5.Ptv Φ Pv (γ t)) H ∧
                        H 0 =ᶠ[nhds (PLZ5.Ptv Φ Pv (γ 0))] fun (u : VTX.US P) ↦
                          p i ((PLZ5.zq χ m (χ.colour i))⁻¹ • s u)) ∧
                    ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                      PLZ5.FCt χ st m γ G →
                        (∀ᶠ (ξ' : B → ℝ) in nhds ξ,
                            (∀ (l : B), 0 < ξ' l) →
                              G 0 (PLZ5.chS χ m (χ.colour i) ξ') =
                                PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) ξ') i) →
                          ∀ (H : ℝ → VTX.US P → ℂ),
                            PLZ5.ACt (fun (t : ℝ) ↦ PLZ5.Ptv Φ Pv (γ t)) H →
                              (H 0 =ᶠ[nhds (PLZ5.Ptv Φ Pv (γ 0))] fun (u : VTX.US P) ↦
                                  p i ((PLZ5.zq χ m (χ.colour i))⁻¹ • s u)) →
                                ∀ t ∈ Set.Icc 0 1, h (γ t) = G t (γ t) - H t (PLZ5.Ptv Φ Pv (γ t))
constructor:
  PLZ5.IsLemH.mk {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ}
    {P : Fin r → Set B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {i : B}
    {Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))}
    {Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)} {p : B → (B → ℂ) → ℂ}
    {P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ} {s : VTX.US P → B → ℂ} {N : Set (VTX.US P)} {h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ}
    (nb : IsOpen N ∧ 0 ∈ N ∧ ∀ (v : (c : Fin r) → ↥(F13.parabolic cs (P c))), ∀ u ∈ N, PLZ5.aU v u ∈ N)
    (sec : ∀ u ∈ N, AnalyticAt ℂ s u ∧ ∀ (c : Fin r), P0 c (s u) = u c)
    (ext : ContinuousOn h {z : (B →₀ ℝ) × (B →₀ ℝ) | z ∈ PLZ5.StV cs χ st m i ∧ PLZ5.Ptv Φ Pv z ∈ N})
    (inv :
      ∀ w ∈ F16.parabolic cs {j : B | j ≠ i},
        ∀ z ∈ PLZ5.StV cs χ st m i,
          PLZ5.Ptv Φ Pv z ∈ N →
            (FUSSRAY.wL cs w) z ∈ PLZ5.StV cs χ st m i ∧
              PLZ5.Ptv Φ Pv ((FUSSRAY.wL cs w) z) ∈ N ∧ h ((FUSSRAY.wL cs w) z) = h z)
    (ch :
      ∀ (ξ : B → ℝ),
        (∀ (l : B), 0 < ξ l) →
          PLZ5.Ptv Φ Pv (PLZ5.chS χ m (χ.colour i) ξ) ∈ N →
            PLZ5.chS χ m (χ.colour i) ξ ∈ PLZ5.StV cs χ st m i ∧
              (PLZ5.zq χ m (χ.colour i))⁻¹ • s (PLZ5.Ptv Φ Pv (PLZ5.chS χ m (χ.colour i) ξ)) ∈ OBEDGE.tube M ∧
                h (PLZ5.chS χ m (χ.colour i) ξ) =
                  PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) ξ) i -
                    p i ((PLZ5.zq χ m (χ.colour i))⁻¹ • s (PLZ5.Ptv Φ Pv (PLZ5.chS χ m (χ.colour i) ξ))))
    (one :
      ∀ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
        ContinuousOn γ (Set.Icc 0 1) →
          (∀ t ∈ Set.Icc 0 1, γ t ∈ PLZ5.StV cs χ st m i ∧ PLZ5.Ptv Φ Pv (γ t) ∈ N ∧ ¬FLATCHARTS.OnMir cs (γ t)) →
            ∀ (ξ : B → ℝ),
              (∀ (l : B), 0 < ξ l) →
                γ 0 = PLZ5.chS χ m (χ.colour i) ξ →
                  (∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                      PLZ5.FCt χ st m γ G ∧
                        ∀ᶠ (ξ' : B → ℝ) in nhds ξ,
                          (∀ (l : B), 0 < ξ' l) →
                            G 0 (PLZ5.chS χ m (χ.colour i) ξ') =
                              PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) ξ') i) ∧
                    (∃ (H : ℝ → VTX.US P → ℂ),
                        PLZ5.ACt (fun (t : ℝ) ↦ PLZ5.Ptv Φ Pv (γ t)) H ∧
                          H 0 =ᶠ[nhds (PLZ5.Ptv Φ Pv (γ 0))] fun (u : VTX.US P) ↦
                            p i ((PLZ5.zq χ m (χ.colour i))⁻¹ • s u)) ∧
                      ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                        PLZ5.FCt χ st m γ G →
                          (∀ᶠ (ξ' : B → ℝ) in nhds ξ,
                              (∀ (l : B), 0 < ξ' l) →
                                G 0 (PLZ5.chS χ m (χ.colour i) ξ') =
                                  PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) ξ') i) →
                            ∀ (H : ℝ → VTX.US P → ℂ),
                              PLZ5.ACt (fun (t : ℝ) ↦ PLZ5.Ptv Φ Pv (γ t)) H →
                                (H 0 =ᶠ[nhds (PLZ5.Ptv Φ Pv (γ 0))] fun (u : VTX.US P) ↦
                                    p i ((PLZ5.zq χ m (χ.colour i))⁻¹ • s u)) →
                                  ∀ t ∈ Set.Icc 0 1, h (γ t) = G t (γ t) - H t (PLZ5.Ptv Φ Pv (γ t))) :
    PLZ5.IsLemH cs χ st m i Φ Pv p P0 s N h
```

Uses: [`PLZ5.QC`](#def-plz5-qc), [`F16.parabolic`](#def-f16-parabolic), [`PLZ5.aU`](#def-plz5-au), [`PLZ5.ACt`](#def-plz5-act), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`PLZ5.StV`](#def-plz5-stv), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`PLZ5.Ptv`](#def-plz5-ptv), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`PLZ5.FCt`](#def-plz5-fct), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`PLZ5.zq`](#def-plz5-zq-2), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`PLZ5.chS`](#def-plz5-chs), [`VTX.US`](VERIFY-DEFINITIONS-2.md#def-vtx-us), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`OBEDGE.tube`](VERIFY.md#def-obedge-tube).

### File `Library/MilnorSteps/LemSigclosed.lean`

<a id="def-z3flat-iscont"></a>
**`Z3Flat.IsCont`** (line 360). `G t` is the germ at `γ t` of the continuation along the path `γ`.

```lean
def Z3Flat.IsCont : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → (ℝ → B → ℂ) → (ℝ → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (γ : ℝ → B → ℂ) (G : ℝ → (B → ℂ) → ℂ) ↦
  ∀ t ∈ Set.Icc 0 1,
    SOLM.IsSolm cs χ m (G t) (γ t) ∧ ∀ᶠ (t' : ℝ) in nhdsWithin t (Set.Icc 0 1), G t' =ᶠ[nhds (γ t')] G t
```

Uses: [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorSteps/LocalFan.lean`

<a id="def-plz5-maxoffan"></a>
**`PLZ5.MaxOfFan`** (line 45). `S` is the set of the maximal cones of a complete simplicial fan in the space `E`; the cones of the fan are the faces of the cones in `S`.

```lean
def PLZ5.MaxOfFan : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set (Set E) → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (S : Set (Set E)) ↦
  VIII11J.IsCSFan (FLATCHARTS.FanOf S) ∧ VIII11J.maxC (FLATCHARTS.FanOf S) = S
```

Uses: [`VIII11J.IsCSFan`](#def-viii11j-iscsfan), [`FLATCHARTS.FanOf`](#def-flatcharts-fanof), [`VIII11J.maxC`](#def-viii11j-maxc).

### File `Library/MilnorSteps/LoopsHtpy.lean`

<a id="def-plz5-rg"></a>
**`PLZ5.Rg`** (line 101). `V_ℂ^reg`: the points of `V_ℂ` on no mirror.

```lean
@[reducible] def PLZ5.Rg : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  { y : B → ℂ // ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) y ≠ 0 }
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`F16.roots`](VERIFY.md#def-f16-roots).

### File `Library/MilnorSteps/NormalCoordinate.lean`

<a id="def-plz5-normalpt"></a>
**`PLZ5.NormalPt`** (line 144). **the statement of Lemma A.1 at the point `z`** itself.

```lean
def PLZ5.NormalPt : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {r : ℕ} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → W → (Fin r → Set B) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (g : W) (P : Fin r → Set B) (z : B → ℂ) ↦
  ∃ (p : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ) (R : ℝ),
    0 < R ∧
      (∀ (c : Fin r), AnalyticAt ℂ (p c) z ∧ p c z = 0 ∧ HasFDerivAt (p c) (CXV.prL cs (P c) ∘SL CLHREAL.wC cs g) z) ∧
        (∀ (w : W) (u : (c : Fin r) → ↥(F13.parabolic cs (P c))),
            (CLHREAL.wC cs w) z = z →
              LINKM.Pts cs (g * w * g⁻¹) u →
                ∀ᶠ (x : B → ℂ) in nhds z,
                  ∀ (c : Fin r), p c ((CLHREAL.wC cs w) x) = (CLHREAL.wC (FUSSLINK.pcs cs (P c)) (u c)) (p c x)) ∧
          (∀ y ∈ Metric.ball z R, y ∈ Z3Sec.YC cs z → ∀ (c : Fin r), p c y = 0) ∧
            (∀ (c : Fin r),
                ∀ b ∈ CLSOL.RR (FUSSLINK.pcs cs (P c)),
                  ∃ (u : (B → ℂ) → ℂ),
                    AnalyticAt ℂ u z ∧
                      u z = 1 ∧
                        ∀ᶠ (x : B → ℂ) in nhds z,
                          u x ≠ 0 ∧
                            (CLFOLDOPP.pr (F13.restrictMatrix M (P c)) b) (p c x) =
                              (CLFOLDOPP.pr M
                                    (((F16.CoxeterSystem.geometricRepresentation cs) g⁻¹) (FUSSLINK.em (P c) b)))
                                  x *
                                u x) ∧
              (∀ (S : Set (B → ℂ)),
                  Z3Flat.IsSector cs z S →
                    ∀ x ∈ S,
                      x ∈ Metric.ball z R →
                        (∀ (f' : (c : Fin r) → (↑(P c) → ℂ) → ℂ),
                            (∀ (c : Fin r),
                                SOLM.IsSolm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (f' c) (p c x)) →
                              ∃ (F : (B → ℂ) → ℂ),
                                (∀ x ∈ S, SOLM.IsSolm cs χ m F x) ∧
                                  (F =ᶠ[nhds x] fun (y : B → ℂ) ↦ ∑ c : Fin r, f' c (p c y)) ∧ Z3Sec.Zr cs z S F) ∧
                          (∀ (f' g' : (c : Fin r) → (↑(P c) → ℂ) → ℂ),
                              (∀ (c : Fin r),
                                  SOLM.IsSolm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (f' c) (p c x)) →
                                (∀ (c : Fin r),
                                    SOLM.IsSolm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (g' c) (p c x)) →
                                  ((fun (y : B → ℂ) ↦ ∑ c : Fin r, f' c (p c y)) =ᶠ[nhds x] fun (y : B → ℂ) ↦
                                      ∑ c : Fin r, g' c (p c y)) →
                                    ∀ (c : Fin r), f' c =ᶠ[nhds (p c x)] g' c) ∧
                            ∀ (F : (B → ℂ) → ℂ),
                              (∀ x ∈ S, SOLM.IsSolm cs χ m F x) →
                                Z3Sec.Zr cs z S F →
                                  ∃ (f' : (c : Fin r) → (↑(P c) → ℂ) → ℂ),
                                    (∀ (c : Fin r),
                                        SOLM.IsSolm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (f' c) (p c x)) ∧
                                      F =ᶠ[nhds x] fun (y : B → ℂ) ↦ ∑ c : Fin r, f' c (p c y)) ∧
                ∀ (γ : ℝ → B → ℂ),
                  ContinuousOn γ (Set.Icc 0 1) →
                    (∀ t ∈ Set.Icc 0 1, γ t ∈ Metric.ball z R ∧ ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) (γ t) ≠ 0) →
                      (∀ t ∈ Set.Icc 0 1,
                          ∀ (c : Fin r),
                            ∀ b ∈ F16.roots (FUSSLINK.pcs cs (P c)),
                              (CLFOLDOPP.pr (F13.restrictMatrix M (P c)) b) (p c (γ t)) ≠ 0) ∧
                        ∀ (G' : (c : Fin r) → ℝ → (↑(P c) → ℂ) → ℂ),
                          (∀ (c : Fin r),
                              Z3Flat.IsCont (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (fun (t : ℝ) ↦ p c (γ t))
                                (G' c)) →
                            Z3Flat.IsCont cs χ m γ fun (t : ℝ) (y : B → ℂ) ↦ ∑ c : Fin r, G' c t (p c y)
```

Uses: [`Z3Flat.IsSector`](VERIFY.md#def-z3flat-issector), [`CLSOL.RR`](VERIFY-DEFINITIONS-2.md#def-clsol-rr), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`Z3Sec.YC`](#def-z3sec-yc), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`CLHREAL.wC`](VERIFY-DEFINITIONS-2.md#def-clhreal-wc), [`F16.roots`](VERIFY.md#def-f16-roots), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`Z3Flat.IsCont`](#def-z3flat-iscont), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSLINK.em`](VERIFY-DEFINITIONS-2.md#def-fusslink-em), [`CXV.prL`](VERIFY-DEFINITIONS-2.md#def-cxv-prl), [`LINKM.Pts`](VERIFY-DEFINITIONS-2.md#def-linkm-pts), [`Z3Sec.Zr`](#def-z3sec-zr).

### File `Library/MilnorSteps/NxtShift.lean`

<a id="def-plz5-oc"></a>
**`PLZ5.OC`** (line 38). The cluster of the facet `O`: the labels of the places `(0, i)`, `i ∈ I_0`, and `(-1, k)`, `k ∈ I_1`.

```lean
def PLZ5.OC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {x : ℤ × B |
    (∃ (i : B), χ.colour i = false ∧ VIII11M.SL χ st m (0, i) x) ∨
      ∃ (k : B), χ.colour k = true ∧ VIII11M.SL χ st m (-1, k) x}
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11M.SL`](VERIFY.md#def-viii11m-sl).

<a id="def-plz5-prev"></a>
**`PLZ5.Prev`** (line 42). `p` is the previous complement of `b` among the complements of `N`, and the relation is `d_p + d_b = ∑_{i ∈ S} c_i d_{e i}`, also for the vectors `l`.

```lean
def PLZ5.Prev : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → ℤ × B → ℤ × B → Finset B → (B → ℤ × B) → (B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b p : ℤ × B) (S : Finset B) (e : B → ℤ × B) (c : B → ℝ) ↦
  PERC.Nxt χ st m N p b ∧
    FUSSPL.dv χ p + FUSSPL.dv χ b = ∑ i ∈ S, c i • FUSSPL.dv χ (e i) ∧
      FUSSPL.lv χ p + FUSSPL.lv χ b = ∑ i ∈ S, c i • FUSSPL.lv χ (e i)
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`PERC.Nxt`](#def-perc-nxt).

<a id="def-plz5-gam"></a>
**`PLZ5.Gam`** (line 46). `Γ_ik = -⟨α_i, α_k⟩`.

```lean
def PLZ5.Gam : {B : Type} → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (i k : B) ↦ -((VIII11M.ip M) (F16.simpleRoot i)) (F16.simpleRoot k)
```

Uses: [`VIII11M.ip`](VERIFY.md#def-viii11m-ip), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `Library/MilnorSteps/OddLevelOfTarget.lean`

<a id="def-pluni-ky"></a>
**`PLUNI.KY`** (line 388). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def PLUNI.KY : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          {χ : F16.Bicolouring cs} →
            {m : ℕ} →
              {E : Type} →
                [inst_2 : NormedAddCommGroup E] →
                  [InnerProductSpace ℂ E] →
                    [inst_4 : DistribMulAction (Fr1G3.GD χ m) E] →
                      (f : E → ℂ) → [N3RATL.Iv (Fr1G3.GD χ m) f] → Subgroup (Fr1G3.GD χ m) → Type :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] (f : E → ℂ)
    [N3RATL.Iv (Fr1G3.GD χ m) f] (H : Subgroup (Fr1G3.GD χ m)) ↦
  N3LAT.KTw 1 (Fr1G3.ds H - 1) ↑(N3REC.Fx H (N3RATL.Lv f))
```

Uses: [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`N3REC.Nm`](#def-n3rec-nm), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`N3LAT.KTw`](VERIFY-DEFINITIONS-2.md#def-n3lat-ktw), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`Fr1G3.ds`](VERIFY-DEFINITIONS-2.md#def-fr1g3-ds), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3REC.Nq`](#def-n3rec-nq), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd).

### File `Library/MilnorSteps/OddPositiveSigma.lean`

<a id="def-plz1s-unit-persig"></a>
**`PLZ1S.UNIT_PERSIG`** (line 164). lem:per on the set of the print.

```lean
def PLZ1S.UNIT_PERSIG : Prop :=
(∀ (n : ℕ) [inst : Fact (4 ≤ n)] (m : ℕ),
    Odd m →
      ∀ (χ₀ : Fin n → Bool),
        THMRED.IsCol (fun (i j : Fin n) ↦ ↑(CartanMatrix.D n i j)) χ₀ →
          ∃ (τ : ℂ),
            τ ≠ 0 ∧
              ∀ (W : Type) [inst_1 : Group W] [inst_2 : Finite W] (M : CoxeterMatrix (Fin n)) (cs : CoxeterSystem M W),
                F16.IsIrreducible M →
                  SETCMP.IsGram M (DNPOS.dv n) →
                    ∀ (χ : F16.Bicolouring cs),
                      χ.colour = χ₀ →
                        ∀ (R : ↑(CLCHART.Reg cs) → Set ((Fin n → ℂ) → ℂ)),
                          Z3Flat.IsRl cs χ m R →
                            ∀ x ∈ Z3Flat.Sig cs χ m R,
                              (fun (k : Fin n) ↦ τ * DNPOS.toC n ((SETCMP.TC (DNPOS.dv n)) x) k) ∈ PLZ1.PiSet n m) ∧
  ∀ (r : ℕ),
    1 ≤ r →
      ∀ (m : ℕ),
        Odd m →
          ∀ (χ₀ : Fin r → Bool),
            THMRED.IsCol (fun (i j : Fin r) ↦ ↑(CartanMatrix.A r i j)) χ₀ →
              ∃ (c : ℂ),
                (c = 1 ∨ c = Complex.I) ∧
                  ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (M : CoxeterMatrix (Fin r))
                    (cs : CoxeterSystem M W),
                    F16.IsIrreducible M →
                      SETCMP.IsGram M ANPOS.aA →
                        ∀ (χ : F16.Bicolouring cs),
                          χ.colour = χ₀ →
                            ∀ (R : ↑(CLCHART.Reg cs) → Set ((Fin r → ℂ) → ℂ)),
                              Z3Flat.IsRl cs χ m R →
                                ∀ x ∈ Z3Flat.Sig cs χ m R,
                                  ∀ (δ g : ℝ → ℂ) (s t : ℝ),
                                    PLZ1.IsPath
                                        (fun (t : ℂ) ↦
                                          ∏ l : Fin (r + 1), (t - (ANPOS.cA r) ((SETCMP.TC ANPOS.aA) x) l) ^ m)
                                        ∅ δ g s t →
                                      (∃ (k : Fin (r + 1)), δ s = (ANPOS.cA r) ((SETCMP.TC ANPOS.aA) x) k) →
                                        (∃ (k : Fin (r + 1)), δ t = (ANPOS.cA r) ((SETCMP.TC ANPOS.aA) x) k) →
                                          (c⁻¹ * PLZ1.val δ g s t).im = 0
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`SETCMP.TC`](VERIFY.md#def-setcmp-tc), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`PLZ1.IsPath`](#def-plz1-ispath), [`PLZ1.val`](#def-plz1-val), [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`ANPOS.UA`](#def-anpos-ua), [`ANPOS.aA`](#def-anpos-aa), [`DNPOS.CV`](#def-dnpos-cv), [`DNPOS.toC`](#def-dnpos-toc), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`ANPOS.cA`](#def-anpos-ca), [`THMRED.IsCol`](#def-thmred-iscol), [`PLZ1.PiSet`](#def-plz1-piset), [`DNPOS.dv`](#def-dnpos-dv), [`DNPOS.ED`](#def-dnpos-ed).

### File `Library/MilnorSteps/OrdWord.lean`

<a id="def-plz1s-unit-foldsig"></a>
**`PLZ1S.UNIT_FOLDSIG`** (line 25). The clauses of prop:fold on the sets `Σ`, with the sets of def:Sig.

```lean
def PLZ1S.UNIT_FOLDSIG : Prop :=
∀ (E : Type) [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (I J : Type)
  [inst_3 : Fintype I] [inst_4 : DecidableEq I] [Nonempty I] [inst_6 : Fintype J] [inst_7 : DecidableEq J] (Φ : Set E)
  (a : I → E) (π : I → J) (d : I → ℝ) (M : J → J → ℝ),
  FOLDU.IsRootSystem Φ →
    FOLDU.IsSimpleSystem Φ a →
      FOLDU.Irred (FOLDU.reflGroup Φ) →
        Function.Surjective π →
          (∀ (i : I), 0 < d i) →
            (∀ (i k : I), i ≠ k → π i = π k → inner ℝ (a i) (a k) = 0) →
              (∀ (J' L : J),
                  J' ≠ L → ∀ (j : I), π j = J' → ∑ i : I with π i = L, -inner ℝ (a i) (a j) * d i = M L J' * d j) →
                ∀ (MI : CoxeterMatrix I) (W' : Type) [inst_8 : Group W'] [inst_9 : Finite W']
                  (cs' : CoxeterSystem MI W'),
                  F16.IsIrreducible MI →
                    SETCMP.IsGram MI a →
                      ∀ (MJ : CoxeterMatrix J) (W : Type) [inst_10 : Group W] [inst_11 : Finite W]
                        (cs : CoxeterSystem MJ W),
                        F16.IsIrreducible MJ →
                          SETCMP.IsGram MJ (FOLDU.foldSimple a π d) →
                            ∀ (χ' : F16.Bicolouring cs') (χ : F16.Bicolouring cs),
                              (∀ (i : I), χ'.colour i = χ.colour (π i)) →
                                ∀ (m : ℕ),
                                  1 ≤ m →
                                    ∀ (R' : ↑(CLCHART.Reg cs') → Set ((I → ℂ) → ℂ))
                                      (R : ↑(CLCHART.Reg cs) → Set ((J → ℂ) → ℂ)),
                                      Z3Flat.IsRl cs' χ' m R' →
                                        Z3Flat.IsRl cs χ m R →
                                          (∀ (x : J → ℂ) (y : I → ℂ),
                                              (SETCMP.TC a) y = FOLDU.incl ((SETCMP.TC (FOLDU.foldSimple a π d)) x) →
                                                x ∈ Z3Flat.Sig cs χ m R → y ∈ Z3Flat.Sig cs' χ' m R') ∧
                                            ∀ (P : E × E → ℂ),
                                              (∀ y ∈ Z3Flat.Sig cs' χ' m R', y ≠ 0 → 0 < (P ((SETCMP.TC a) y)).re) →
                                                ∀ x ∈ Z3Flat.Sig cs χ m R,
                                                  x ≠ 0 →
                                                    0 < (P (FOLDU.incl ((SETCMP.TC (FOLDU.foldSimple a π d)) x))).re
```

Uses: [`FOLDU.incl`](#def-foldu-incl), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`SETCMP.TC`](VERIFY.md#def-setcmp-tc), [`FOLDU.IsRootSystem`](VERIFY.md#def-foldu-isrootsystem), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`FOLDU.foldSpace`](#def-foldu-foldspace), [`FOLDU.Irred`](VERIFY.md#def-foldu-irred), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`FOLDU.foldSimple`](#def-foldu-foldsimple), [`FOLDU.IsSimpleSystem`](VERIFY.md#def-foldu-issimplesystem), [`FOLDU.reflGroup`](VERIFY.md#def-foldu-reflgroup).

### File `Library/MilnorSteps/OrthEm.lean`

<a id="def-plz5-st1"></a>
**`PLZ5.ST1`** (line 36). (st1): a place `x` of the window, of another label than `a = (0, i)`, is compatible with `a` if and only if `c_0 d_x` is orthogonal to `ω_i`.

```lean
def PLZ5.ST1 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (i : B) ↦
  ∀ (x : ℤ × B),
    FUSSPL.IsPl χ x →
      0 ≤ x.1 →
        x.1 ≤ VIII11M.Lp χ m - 1 →
          ¬VIII11M.SL χ st m (0, i) x →
            (VIII11M.Cp χ st m (0, i) x ↔
              ((VIII11M.ip M) (TWM.fundW M i))
                  (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FUSSPL.dv χ x)) =
                0)
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.Cp`](VERIFY.md#def-viii11m-cp), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`VIII11M.ip`](VERIFY.md#def-viii11m-ip), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`TWM.fundW`](VERIFY.md#def-twm-fundw), [`F16.Bicolouring.prod`](VERIFY.md#def-f16-bicolouring-prod).

<a id="def-plz5-dv"></a>
**`PLZ5.DV`** (line 40). (st2): `d'_{x'} = s_i d_x`.

```lean
def PLZ5.DV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → B → {r : ℕ} → (P : Fin r → Set B) → ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) ↦
  ∀ (c : Fin r) (x : ℤ × ↑(P c)),
    FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
      0 ≤ x.1 →
        x.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
          FUSSLINK.em (P c) (FUSSPL.dv (FUSSLINK.pchi χ (P c)) x) =
            ((F16.CoxeterSystem.geometricRepresentation cs) (cs.simple i)) (FUSSPL.dv χ (κ c x))
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSLINK.em`](VERIFY-DEFINITIONS-2.md#def-fusslink-em), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl).

<a id="def-plz5-blk"></a>
**`PLZ5.BLK`** (line 44). (st2): the first and the last block, and `(0, i') ↦ (0, i')`.

```lean
def PLZ5.BLK : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → {r : ℕ} → (P : Fin r → Set B) → ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) {r : ℕ} (P : Fin r → Set B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) ↦
  ∀ (c : Fin r) (x : ℤ × ↑(P c)),
    FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
      (x.1 = 0 → κ c x = (0, ↑x.2)) ∧ (x.1 = VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 → (κ c x).1 = VIII11M.Lp χ m - 1)
```

Uses: [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl).

<a id="def-plz5-bkx"></a>
**`PLZ5.BKX`** (line 47). (st3): the brackets of labels of different components are 0.

```lean
def PLZ5.BKX : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → {r : ℕ} → (P : Fin r → Set B) → ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) {r : ℕ} (P : Fin r → Set B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) ↦
  ∀ (c d : Fin r) (x : ℤ × ↑(P c)) (z : ℤ × ↑(P d)),
    c ≠ d →
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P d)) z →
          0 ≤ x.1 →
            x.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
              0 ≤ z.1 → z.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P d)) m - 1 → VIII11M.bk χ (κ c x) (κ d z) = 0
```

Uses: [`VIII11M.bk`](VERIFY.md#def-viii11m-bk), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl).

<a id="def-plz5-next"></a>
**`PLZ5.NEXT`** (line 50). (st4) for clusters: next complement to next complement, the same coefficients, and 0 at the other components.

```lean
def PLZ5.NEXT : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) → ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) ↦
  ∀ (C' : (c : Fin r) → Set (ℤ × ↑(P c))),
    (∀ (c : Fin r), VIII11M.IsCl (FUSSLINK.pchi χ (P c)) (s' c) m (C' c)) →
      ∀ (c : Fin r) (D : Set (ℤ × ↑(P c))) (b₁ b₂ : ℤ × ↑(P c)) (c₀ : ℤ × ↑(P c) → ℝ),
        TUBE.WallC (FUSSLINK.pchi χ (P c)) (s' c) m (C' c) D b₁ b₂ c₀ →
          ∃ (c₂ : ℤ × B → ℝ),
            TUBE.WallC χ st m (LINKM.CStar χ st m i κ C') (LINKM.CStar χ st m i κ (Function.update C' c D)) (κ c b₁)
                (κ c b₂) c₂ ∧
              (∀ x ∈ FIVEFLIPS.Rem (FUSSLINK.pchi χ (P c)) (s' c) m (C' c) b₁, c₂ (κ c x) = c₀ x) ∧
                ∀ (d : Fin r), d ≠ c → ∀ x ∈ C' d, c₂ (κ d x) = 0
```

Uses: [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LINKM.CStar`](VERIFY-DEFINITIONS-2.md#def-linkm-cstar), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`TUBE.WallC`](#def-tube-wallc).

### File `Library/MilnorSteps/OrthZero.lean`

<a id="def-plz5-isroot"></a>
**`PLZ5.IsRoot`** (line 35). `b` is a root of `W`: `b = u α_i`.

```lean
def PLZ5.IsRoot : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (b : B →₀ ℝ) ↦
  ∃ (u : W) (i : B), b = ((F16.CoxeterSystem.geometricRepresentation cs) u) (F16.simpleRoot i)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-plz5-wallvec"></a>
**`PLZ5.WallVec`** (line 38). `b` is orthogonal to the vectors of all vertices of `A` other than `v`, and not orthogonal to the vector of `v`.

```lean
def PLZ5.WallVec : {B : Type} →
  CoxeterMatrix B → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → (B →₀ ℝ) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (v : Set ((ℤ × B) × (B →₀ ℝ)))
    (b : B →₀ ℝ) ↦
  (∀ e ∈ A, e ≠ v → ∀ q ∈ e, ((VIII11M.ip M) b) q.2 = 0) ∧ ∀ q ∈ v, ((VIII11M.ip M) b) q.2 ≠ 0
```

Uses: [`VIII11M.ip`](VERIFY.md#def-viii11m-ip).

<a id="def-plz5-onm"></a>
**`PLZ5.OnM`** (line 42). The point `z = p + i q` is on the mirror of `b`.

```lean
def PLZ5.OnM : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B : Type} (M : CoxeterMatrix B) (b : B →₀ ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ((VIII11M.ip M) b) z.1 = 0 ∧ ((VIII11M.ip M) b) z.2 = 0
```

Uses: [`VIII11M.ip`](VERIFY.md#def-viii11m-ip).

### File `Library/MilnorSteps/PLIntegralsLoop.lean`

<a id="def-plz1i-sg"></a>
**`PLZ1I.sg`** (line 28). The sign.

```lean
def PLZ1I.sg : Bool → ℂ :=
fun (b : Bool) ↦ if b = true then 1 else -1
```

### File `Library/MilnorSteps/ParkingSystem.lean`

<a id="def-qlink-parkof"></a>
**`QLINK.ParkOf`** (line 83). What the first paper gives for one system `T` of degree `k h + 1`, `k = j + 1`: a surjective equivariant map from `Park_c(k)` to the fixed points with `mult(v)` elements over `v`; a bijection exactly when all fixed points are simple; and this holds if `n = 1`, or `n = 2` and `k = 1`, or `n = 2`, `k = 2` and `h` is odd.

```lean
def QLINK.ParkOf : {n : ℕ} →
  {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} →
    ↥W → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → Prop :=
fun {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (c : ↥W) (j : ℕ)
    (T : Fin n → MvPolynomial (Fin n) ℂ) ↦
  (∃ (Φ : Set ↥W × (Fin (j + 2) → ↥W) → Fin n → ℂ),
      Set.MapsTo Φ (C86.RPark W c (j + 1)) (ComplexParking.VT T) ∧
        Set.SurjOn Φ (C86.RPark W c (j + 1)) (ComplexParking.VT T) ∧
          (∀ (w : ↥W), ∀ a ∈ C86.RPark W c (j + 1), Φ ((PaperP.lact w) a) = (C86.cM W w).mulVec (Φ a)) ∧
            (∀ a ∈ C86.RPark W c (j + 1), Φ ((PaperP.rot c) a) = PaperP.omR c j • Φ a) ∧
              ∀ v ∈ ComplexParking.VT T,
                {a : Set ↥W × (Fin (j + 1 + 1) → ↥W) | a ∈ C86.RPark W c (j + 1) ∧ Φ a = v}.ncard =
                  PARKDEGEN.mult T v) ∧
    (PaperP.IsoR c j T ↔ PaperP.Reduced T) ∧
      (n = 1 ∨ n = 2 ∧ j + 1 = 1 ∨ n = 2 ∧ j + 1 = 2 ∧ Odd (orderOf c) → PaperP.IsoR c j T)
```

Uses: [`C86.RPark`](VERIFY.md#def-c86-rpark), [`PaperP.rot`](VERIFY.md#def-paperp-rot), [`PaperP.Reduced`](VERIFY.md#def-paperp-reduced), [`PaperP.lact`](VERIFY.md#def-paperp-lact), [`ComplexParking.VT`](VERIFY.md#def-complexparking-vt), [`C86.cM`](VERIFY.md#def-c86-cm), [`PARKDEGEN.mult`](#def-parkdegen-mult), [`PaperP.omR`](VERIFY.md#def-paperp-omr), [`PaperP.IsoR`](VERIFY.md#def-paperp-isor).

<a id="def-qlink-unit-qlink"></a>
**`QLINK.UNIT_QLINK`** (line 102). **QLINK**: the flat map `q` of the even level `m = 2 k` (`k = j + 1`) is a system of degree `k h + 1` of the parking paper, and the points of `{⟨q, q⟩ = 1}` with `q` real are a strong deformation retract of `{⟨q, q⟩ = 1}`.

```lean
def QLINK.UNIT_QLINK : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (j : ℕ),
      (∃ (q : B → MvPolynomial B ℂ),
          (∀ (i : B), (q i).IsHomogeneous ((j + 1) * χ.order + 1)) ∧
            EVEN.IsQ cs χ (j + 1 + (j + 1)) fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
        ∀ (q : B → MvPolynomial B ℂ),
          (∀ (i : B), (q i).IsHomogeneous ((j + 1) * χ.order + 1)) →
            (EVEN.IsQ cs χ (j + 1 + (j + 1)) fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) →
              (Nonempty (C86.Rlz cs (Fintype.card B)) ∧
                  ∀ (R : C86.Rlz cs (Fintype.card B)),
                    NCCount.IsFinIrrRefl R.G ∧
                      (∃ (c : ↥R.G), NCCount.IsCoxeterElt R.G c) ∧
                        ∃ (f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ),
                          (∀ (z : B → ℂ),
                              (EVMIL.T R fun (i : B) ↦ (MvPolynomial.eval z) (q i)) = fun (i : Fin (Fintype.card B)) ↦
                                (MvPolynomial.eval (EVMIL.T R z)) (f i)) ∧
                            ∀ (c : ↥R.G),
                              NCCount.IsCoxeterElt R.G c →
                                orderOf c = χ.order ∧
                                  PaperP.IsSys R.G ((j + 1) * orderOf c + 1) f ∧ QLINK.ParkOf c j f) ∧
                ∃ (hP : MILROT.IsGood cs ((j + 1 + (j + 1)) * χ.order + 2) (EVMIL.sqQ M q)) (H :
                  C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                  (∀ (x : ↥hP.Lev), H (0, x) = x) ∧
                    (∀ (x : ↥hP.Lev) (i : B), ((MvPolynomial.eval ↑(H (1, x))) (q i)).im = 0) ∧
                      (∀ (t : ↑unitInterval) (x : ↥hP.Lev),
                          (∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) → H (t, x) = x) ∧
                        ∀ (g : MILROT.GG cs ((j + 1 + (j + 1)) * χ.order + 2)) (t : ↑unitInterval) (x : ↥hP.Lev),
                          H (t, g • x) = g • H (t, x)
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`C86.Rlz.G`](VERIFY.md#def-c86-rlz-g), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`C86.EV`](VERIFY.md#def-c86-ev), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`C86.Rlz`](VERIFY.md#def-c86-rlz), [`PaperP.IsSys`](VERIFY.md#def-paperp-issys), [`NCCount.IsFinIrrRefl`](VERIFY.md#def-nccount-isfinirrrefl), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`QLINK.ParkOf`](#def-qlink-parkof), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`EVMIL.T`](VERIFY.md#def-evmil-t), [`NCCount.IsCoxeterElt`](VERIFY.md#def-nccount-iscoxeterelt), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorSteps/PeriodBounds.lean`

<a id="def-plz1-unit-per"></a>
**`PLZ1.UNIT_PER`** (line 163). The proposition that `PLZ1.per` proves.

```lean
def PLZ1.UNIT_PER : Prop :=
(∀ (n : ℕ) [inst : Fact (4 ≤ n)] (m : ℕ),
    Odd m →
      ∀ (χ : Fin n → Bool),
        THMRED.IsCol (fun (i j : Fin n) ↦ ↑(CartanMatrix.D n i j)) χ →
          ∃ (τ : ℂ),
            τ ≠ 0 ∧
              ∀ z ∈ REDS.SIG1S (DNPOS.Phi n) (DNPOS.dv n) χ m (2 * n - 2),
                (fun (k : Fin n) ↦ τ * DNPOS.toC n z k) ∈ PLZ1.PiSet n m) ∧
  ∀ (r : ℕ),
    1 ≤ r →
      ∀ (m : ℕ),
        Odd m →
          ∀ (χ : Fin r → Bool),
            THMRED.IsCol (fun (i j : Fin r) ↦ ↑(CartanMatrix.A r i j)) χ →
              ∃ (c : ℂ),
                (c = 1 ∨ c = Complex.I) ∧
                  ∀ z ∈ REDS.SIG1S (ANPOS.PhA r) ANPOS.aA χ m (r + 1),
                    ∀ (δ g : ℝ → ℂ) (s t : ℝ),
                      PLZ1.IsPath (fun (t : ℂ) ↦ ∏ l : Fin (r + 1), (t - (ANPOS.cA r) z l) ^ m) ∅ δ g s t →
                        (∃ (k : Fin (r + 1)), δ s = (ANPOS.cA r) z k) →
                          (∃ (k : Fin (r + 1)), δ t = (ANPOS.cA r) z k) → (c⁻¹ * PLZ1.val δ g s t).im = 0
```

Uses: [`REDS.SIG1S`](#def-reds-sig1s), [`ANPOS.PhA`](#def-anpos-pha), [`DNPOS.Phi`](#def-dnpos-phi), [`PLZ1.IsPath`](#def-plz1-ispath), [`PLZ1.val`](#def-plz1-val), [`ANPOS.UA`](#def-anpos-ua), [`ANPOS.aA`](#def-anpos-aa), [`DNPOS.CV`](#def-dnpos-cv), [`DNPOS.toC`](#def-dnpos-toc), [`ANPOS.cA`](#def-anpos-ca), [`THMRED.IsCol`](#def-thmred-iscol), [`PLZ1.PiSet`](#def-plz1-piset), [`DNPOS.dv`](#def-dnpos-dv), [`DNPOS.ED`](#def-dnpos-ed).

### File `Library/MilnorSteps/PositiveCore.lean`

<a id="def-plz1-unit-core"></a>
**`PLZ1.UNIT_CORE`** (line 86). The proposition that `PLZ1.core` proves.

```lean
def PLZ1.UNIT_CORE : Prop :=
∀ (n m : ℕ),
  2 ≤ n →
    1 ≤ m →
      ∃ (P : MvPolynomial (Fin n) ℂ),
        P.IsHomogeneous (2 * m * (n - 1) + 2) ∧
          (∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ),
              (∀ (k : Fin n), s k = 1 ∨ s k = -1) →
                ∀ (x : Fin n → ℂ), (MvPolynomial.eval fun (k : Fin n) ↦ s k * x (τ k)) P = (MvPolynomial.eval x) P) ∧
            (∀ x ∈ PLZ1.PiSet n m, x ≠ 0 → 0 < ((MvPolynomial.eval x) P).re) ∧
              ∃ (T : MvPolynomial (Fin n) ℂ),
                T.IsSymmetric ∧
                  ∀ (x : Fin n → ℂ), (MvPolynomial.eval x) P = (MvPolynomial.eval fun (k : Fin n) ↦ x k ^ 2) T
```

Uses: [`PLZ1.PiSet`](#def-plz1-piset).

### File `Library/MilnorSteps/PowEqZeroIffOfPos.lean`

<a id="def-plz1-ispath"></a>
**`PLZ1.IsPath`** (line 38). `δ` on `[s,t]` is a piecewise `C¹` path that avoids `Pole`, has no zero of `φ` in its interior, and `g` is a continuous branch of `φ^(1/2)` along it.

```lean
structure PLZ1.IsPath (φ : ℂ → ℂ) (Pole : Set ℂ) (δ g : ℝ → ℂ) (s t : ℝ) : Prop
number of parameters: 6
fields:
  PLZ1.IsPath.le : s ≤ t
  PLZ1.IsPath.cont : ContinuousOn δ (Set.Icc s t)
  PLZ1.IsPath.pw : ∃ (F : Finset ℝ) (C : ℝ), ∀ τ ∈ Set.Ioo s t, τ ∉ F → ContDiffAt ℝ 1 δ τ ∧ ‖deriv δ τ‖ ≤ C
  PLZ1.IsPath.gcont : ContinuousOn g (Set.Icc s t)
  PLZ1.IsPath.root : ∀ τ ∈ Set.Icc s t, g τ ^ 2 = φ (δ τ)
  PLZ1.IsPath.pole : ∀ τ ∈ Set.Icc s t, δ τ ∉ Pole
  PLZ1.IsPath.free : ∀ τ ∈ Set.Ioo s t, φ (δ τ) ≠ 0
constructor:
  PLZ1.IsPath.mk {φ : ℂ → ℂ} {Pole : Set ℂ} {δ g : ℝ → ℂ} {s t : ℝ} (le : s ≤ t) (cont : ContinuousOn δ (Set.Icc s t))
    (pw : ∃ (F : Finset ℝ) (C : ℝ), ∀ τ ∈ Set.Ioo s t, τ ∉ F → ContDiffAt ℝ 1 δ τ ∧ ‖deriv δ τ‖ ≤ C)
    (gcont : ContinuousOn g (Set.Icc s t)) (root : ∀ τ ∈ Set.Icc s t, g τ ^ 2 = φ (δ τ))
    (pole : ∀ τ ∈ Set.Icc s t, δ τ ∉ Pole) (free : ∀ τ ∈ Set.Ioo s t, φ (δ τ) ≠ 0) : PLZ1.IsPath φ Pole δ g s t
```

<a id="def-plz1-val"></a>
**`PLZ1.val`** (line 49). The integral of the branch `g` along the path.

```lean
def PLZ1.val : (ℝ → ℂ) → (ℝ → ℂ) → ℝ → ℝ → ℂ :=
fun (δ g : ℝ → ℂ) (s t : ℝ) ↦ ∫ (τ : ℝ) in s..t, g τ * deriv δ τ
```

<a id="def-plz1-zc"></a>
**`PLZ1.zc`** (line 227). The number of the zero coordinates, `a(x)` in the paper.

```lean
def PLZ1.zc : {n : ℕ} → (Fin n → ℂ) → ℕ :=
fun {n : ℕ} (x : Fin n → ℂ) ↦ {k : Fin n | x k = 0}.card
```

<a id="def-plz1-phi"></a>
**`PLZ1.phi`** (line 230). `φ_x(p) = p^(-2m) ∏ (p² - x_k²)^m`, with its value at `p = 0` when `0` is not a pole.

```lean
def PLZ1.phi : {n : ℕ} → ℕ → (Fin n → ℂ) → ℂ → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (p : ℂ) ↦
  p ^ (2 * ↑m * (↑(PLZ1.zc x) - 1)) * ∏ k : Fin n with x k ≠ 0, (p ^ 2 - x k ^ 2) ^ m
```

Uses: [`PLZ1.zc`](#def-plz1-zc).

<a id="def-plz1-pole"></a>
**`PLZ1.pole`** (line 234). The pole `0`, if there is one.

```lean
def PLZ1.pole : {n : ℕ} → (Fin n → ℂ) → Set ℂ :=
fun {n : ℕ} (x : Fin n → ℂ) ↦ {p : ℂ | p = 0 ∧ PLZ1.zc x = 0}
```

Uses: [`PLZ1.zc`](#def-plz1-zc).

<a id="def-plz1-piset"></a>
**`PLZ1.PiSet`** (line 372). The set `Π_{n,m}` of the paper.

```lean
def PLZ1.PiSet : (n : ℕ) → ℕ → Set (Fin n → ℂ) :=
fun (n m : ℕ) ↦
  {x : Fin n → ℂ |
    ∀ (δ g : ℝ → ℂ) (s t : ℝ),
      PLZ1.IsPath (PLZ1.phi m x) (PLZ1.pole x) δ g s t →
        PLZ1.phi m x (δ s) = 0 → PLZ1.phi m x (δ t) = 0 → (PLZ1.val δ g s t).im = 0}
```

Uses: [`PLZ1.phi`](#def-plz1-phi), [`PLZ1.IsPath`](#def-plz1-ispath), [`PLZ1.val`](#def-plz1-val), [`PLZ1.pole`](#def-plz1-pole).

### File `Library/MilnorSteps/PrHasDerivAt.lean`

<a id="def-plz1-de"></a>
**`PLZ1.De`** (line 149). The source file has no comment on this definition; its meaning is the text below.

```lean
def PLZ1.De : ℤ → (ℤ → ℂ) → ℂ → ℂ :=
fun (M : ℤ) (a : ℤ → ℂ) (p : ℂ) ↦ ∑ i ∈ Finset.Icc (-M) M, a (i - 1) * p ^ (i - 1)
```

### File `Library/MilnorSteps/QuoHty.lean`

<a id="def-plz5-chp"></a>
**`PLZ5.chP`** (line 356). The point `∑ x_l ω_l` of the chamber `C`.

```lean
def PLZ5.chP : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (x : B → ℝ) ↦ (∑ l : B, x l • TWM.fundW M l, 0)
```

Uses: [`TWM.fundW`](VERIFY.md#def-twm-fundw).

<a id="def-plz5-chz"></a>
**`PLZ5.chZ`** (line 359). The point `ζ^(-m) ∑ x_l ω_l` of `ζ^(-m) C`; `ζ` is the multiplication by `e^(iπ/(mh+2))`.

```lean
def PLZ5.chZ : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B → ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (x : B → ℝ) ↦
  (ROTCM.rotL B (-(Real.pi * ↑m / (↑m * ↑χ.order + 2)))) (PLZ5.chP M x)
```

Uses: [`ROTCM.rotL`](VERIFY.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.chP`](#def-plz5-chp), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-qcc"></a>
**`PLZ5.QCc`** (line 415). The factor of the branch `(eq:QC)` of `Q_l` on `C` (`σ = false`): `1` for `l ∈ I_0`, `i^m` for `l ∈ I_1`; and on `ζ^(-m) C` (`σ = true`): `i^(-m)` for `l ∈ I_0`, `1` for `l ∈ I_1`.

```lean
def PLZ5.QCc : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → B → ℂ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (σ : Bool)
    (l : B) ↦
  if χ.colour l = σ then 1 else if σ = true then (Complex.I ^ m)⁻¹ else Complex.I ^ m
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-qc"></a>
**`PLZ5.QC`** (line 418). The branch `(eq:QC)` of `Q_l` on `C` (`σ = false`) or on `ζ^(-m) C` (`σ = true`), as a function of the point: the factor times the coordinate `x_l = ⟨α_l, ·⟩` of the point of `C`.

```lean
def PLZ5.QC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (σ : Bool) (z : (B →₀ ℝ) × (B →₀ ℝ)) (l : B) ↦
  PLZ5.QCc χ m σ l *
    ↑(((VIII11M.ip M) (F16.simpleRoot l))
        (if σ = true then (ROTCM.rotL B (Real.pi * ↑m / (↑m * ↑χ.order + 2))) z else z).1)
```

Uses: [`ROTCM.rotL`](VERIFY.md#def-rotcm-rotl), [`VIII11M.ip`](VERIFY.md#def-viii11m-ip), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.QCc`](#def-plz5-qcc), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-sto"></a>
**`PLZ5.StO`** (line 444). `St(v)°`: the points of `St(v)` that are on no mirror; `v` is any vertex.

```lean
@[reducible] def PLZ5.StO : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → TUBE.Vx B → Type :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (v : TUBE.Vx B) ↦
  { z : (B →₀ ℝ) × (B →₀ ℝ) // 0 < FLATCHARTS.psiV χ st m z v ∧ ¬FLATCHARTS.OnMir cs z }
```

Uses: [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](#def-tube-vx), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir).

<a id="def-plz5-mpo"></a>
**`PLZ5.MpO`** (line 447). `(𝓜')°`: the points of the product of the spaces of the components that are on no mirror of `W'`.

```lean
@[reducible] def PLZ5.MpO : {B W : Type} →
  [inst : Group W] → [Finite W] → {M : CoxeterMatrix B} → {r : ℕ} → CoxeterSystem M W → (Fin r → Set B) → Type :=
fun {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} (cs : CoxeterSystem M W) (P : Fin r → Set B) ↦
  { q : (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) // ∀ (c : Fin r), ¬FLATCHARTS.OnMir (FUSSLINK.pcs cs (P c)) (q c) }
```

Uses: [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir).

<a id="def-plz5-rst"></a>
**`PLZ5.rSt`** (line 450). One orbit of `W' = W_(I - i)` in `St(v)°`.

```lean
def PLZ5.rSt : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) →
          (χ : F16.Bicolouring cs) →
            (st : B → B) → (m : ℕ) → (v : TUBE.Vx B) → B → PLZ5.StO cs χ st m v → PLZ5.StO cs χ st m v → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (v : TUBE.Vx B) (i : B) (z z' : PLZ5.StO cs χ st m v) ↦
  ∃ w ∈ F16.parabolic cs {j : B | j ≠ i}, ↑z' = (FUSSRAY.wL cs w) ↑z
```

Uses: [`F16.parabolic`](#def-f16-parabolic), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.StO`](#def-plz5-sto), [`TUBE.Vx`](#def-tube-vx), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir).

<a id="def-plz5-rmp"></a>
**`PLZ5.rMp`** (line 453). One orbit of `W' = ∏ W_c` in `(𝓜')°`.

```lean
def PLZ5.rMp : {B W : Type} →
  [inst : Group W] →
    [inst_1 : Finite W] →
      {M : CoxeterMatrix B} →
        {r : ℕ} → (cs : CoxeterSystem M W) → (P : Fin r → Set B) → PLZ5.MpO cs P → PLZ5.MpO cs P → Prop :=
fun {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} (cs : CoxeterSystem M W) (P : Fin r → Set B)
    (q q' : PLZ5.MpO cs P) ↦
  ∃ (u : (c : Fin r) → ↥(F13.parabolic cs (P c))),
    ∀ (c : Fin r), ↑q' c = (FUSSRAY.wL (FUSSLINK.pcs cs (P c)) (u c)) (↑q c)
```

Uses: [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`PLZ5.MpO`](#def-plz5-mpo).

<a id="def-plz5-chs"></a>
**`PLZ5.chS`** (line 541). The point with the coordinates `x` of `C` (`σ = false`) or of `ζ^(-m) C` (`σ = true`).

```lean
def PLZ5.chS : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      [inst : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → (B → ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (σ : Bool) (x : B → ℝ) ↦
  if σ = true then PLZ5.chZ χ m x else PLZ5.chP M x
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.chP`](#def-plz5-chp), [`PLZ5.chZ`](#def-plz5-chz).

<a id="def-plz5-projst"></a>
**`PLZ5.ProjSt`** (line 571). The statements of `lem:proj` other than the sentence on the loops: `e c x` is the vertex of `W` that belongs to the vertex `x` of the component `c`, `Lk c A` is the image `(A ∖ v)'` in the component `c`, `Pv` is `P_v`.

```lean
def PLZ5.ProjSt : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [inst_3 : Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  (m : ℕ) →
                    2 ≤ m →
                      (st : B → B) →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          (i : B) →
                            (r : ℕ) →
                              (P : Fin r → Set B) →
                                FUSSLINK.Comps M {i} P →
                                  (s' : (c : Fin r) → ↑(P c) → ↑(P c)) →
                                    (∀ (c : Fin r) (j : ↑(P c)),
                                        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
                                              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
                                            (F16.simpleRoot j) =
                                          -F16.simpleRoot (s' c j)) →
                                      ((c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) →
                                        ((c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c))) →
                                          ((B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    (i : B) (r : ℕ) (P : Fin r → Set B) (hP : FUSSLINK.Comps M {i} P) (s' : (c : Fin r) → ↑(P c) → ↑(P c))
    (hs :
      ∀ (c : Fin r) (j : ↑(P c)),
        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
            (F16.simpleRoot j) =
          -F16.simpleRoot (s' c j))
    (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) ↦
  have v := LINKM.vt χ st m i 1;
  have F := FLATCHARTS.MP hM χ hm2 hst;
  have F' := fun (c : Fin r) ↦ FLATCHARTS.MP (PLZ5.ProjSt._proof_2 i r P hP c) (FUSSLINK.pchi χ (P c)) hm2 (hs c);
  (∀ A ∈ F.F,
      v ∈ A →
        (∀ (c : Fin r), Lk c A ∈ (F' c).F) ∧
          ∀ (a : Set ((ℤ × B) × (B →₀ ℝ))), a ∈ A ↔ a = v ∨ ∃ (c : Fin r), ∃ x ∈ Lk c A, e c x = a) ∧
    (∀ (A' : (c : Fin r) → Finset (TUBE.Vx ↑(P c))),
        (∀ (c : Fin r), A' c ∈ (F' c).F) →
          ∃! A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), A ∈ F.F ∧ v ∈ A ∧ ∀ (c : Fin r), Lk c A = A' c) ∧
      (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
          0 < F.psi z v →
            ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              z ∈ F.St A →
                v ∈ A ∧
                  ∀ (c : Fin r),
                    Pv z c ∈ (F' c).St (Lk c A) ∧
                      (∀ x ∈ Lk c A, (F' c).QA (Lk c A) (Pv z c) x = F.QA A z (e c x)) ∧
                        ∀ p ∈ (F' c).St (Lk c A),
                          (∀ x ∈ Lk c A, (F' c).QA (Lk c A) p x = F.QA A z (e c x)) → p = Pv z c) ∧
        ContinuousOn Pv {z : (B →₀ ℝ) × (B →₀ ℝ) | 0 < F.psi z v} ∧
          (∀ w ∈ F16.parabolic cs {j : B | j ≠ i},
              (∃ (u : (c : Fin r) → ↥(F13.parabolic cs (P c))), LINKM.Pts cs w u) ∧
                ∀ (u : (c : Fin r) → ↥(F13.parabolic cs (P c))),
                  LINKM.Pts cs w u →
                    ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                      0 < F.psi z v →
                        0 < F.psi ((FUSSRAY.wL cs w) z) v ∧
                          ∀ (c : Fin r),
                            Pv ((FUSSRAY.wL cs w) z) c = (FUSSRAY.wL (FUSSLINK.pcs cs (P c)) (u c)) (Pv z c)) ∧
            (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                0 < F.psi z v → ∀ A ∈ F.F, v ∈ A → (∀ (c : Fin r), Pv z c ∈ (F' c).St (Lk c A)) → z ∈ F.St A) ∧
              (∀ A ∈ F.F,
                  v ∈ A →
                    ∀ (p : (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                      (∀ (c : Fin r), p c ∈ (F' c).St (Lk c A)) →
                        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                            0 < F.psi z v ∧ Pv z = p ↔
                              z ∈ F.St A ∧
                                (∀ (c : Fin r), ∀ x ∈ Lk c A, F.QA A z (e c x) = (F' c).QA (Lk c A) (p c) x) ∧
                                  0 < (F.QA A z v).re) ∧
                          ∀ (q : ℂ),
                            0 < q.re → ∃! z : (B →₀ ℝ) × (B →₀ ℝ), (0 < F.psi z v ∧ Pv z = p) ∧ F.QA A z v = q) ∧
                (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                    0 < F.psi z v →
                      (FLATCHARTS.OnMir cs z ↔ ∃ (c : Fin r), FLATCHARTS.OnMir (FUSSLINK.pcs cs (P c)) (Pv z c))) ∧
                  (∃ (hp :
                      ∀ (z : PLZ5.StO cs χ st m v) (c : Fin r), ¬FLATCHARTS.OnMir (FUSSLINK.pcs cs (P c)) (Pv (↑z) c))
                      (E : ContinuousMap.HomotopyEquiv (Quot (PLZ5.rSt cs χ st m v i)) (Quot (PLZ5.rMp cs P))),
                      ∀ (z : PLZ5.StO cs χ st m v),
                        E.toFun (Quot.mk (PLZ5.rSt cs χ st m v i) z) = Quot.mk (PLZ5.rMp cs P) ⟨Pv ↑z, hp z⟩) ∧
                    ∀ (x : B → ℝ),
                      (∀ (l : B), 0 < x l) →
                        0 < F.psi (PLZ5.chS χ m (χ.colour i) x) v ∧
                          (∀ (c : Fin r),
                              Pv (PLZ5.chS χ m (χ.colour i) x) c =
                                PLZ5.chS (FUSSLINK.pchi χ (P c)) m (χ.colour i) fun (l : ↑(P c)) ↦ x ↑l) ∧
                            ∀ (c : Fin r) (l : ↑(P c)),
                              PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) x) ↑l =
                                PLZ5.QC (FUSSLINK.pchi χ (P c)) m (χ.colour i) (Pv (PLZ5.chS χ m (χ.colour i) x) c) l
```

Uses: [`FLATCHARTS.MP`](#def-flatcharts-mp), [`PLZ5.QC`](#def-plz5-qc), [`F16.parabolic`](#def-f16-parabolic), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FLATCHARTS.PM.QA`](#def-flatcharts-pm-qa), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`PLZ5.rSt`](#def-plz5-rst), [`FLATCHARTS.PM`](#def-flatcharts-pm), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`PLZ5.StO`](#def-plz5-sto), [`PLZ5.rMp`](#def-plz5-rmp), [`TUBE.Vx`](#def-tube-vx), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`LINKM.vt`](VERIFY-DEFINITIONS-2.md#def-linkm-vt), [`PLZ5.chS`](#def-plz5-chs), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`FLATCHARTS.PM.St`](#def-flatcharts-pm-st), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`PLZ5.MpO`](#def-plz5-mpo), [`LINKM.Pts`](VERIFY-DEFINITIONS-2.md#def-linkm-pts), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorSteps/QuotientSections.lean`

<a id="def-plz5-holsub"></a>
**`PLZ5.HolSub`** (line 38). `f` is holomorphic on the part `U` of the submanifold `X_𝓜`: near each point of `U` it is the restriction of a holomorphic function of the coordinates of a chart of the atlas `𝒜` of `𝓜 ∖ {0}`.

```lean
def PLZ5.HolSub : {B : Type} →
  {M : CoxeterMatrix B} →
    Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) →
      (S : Set (B →₀ ℝ)) → Set (PLZ5.XMo M S) → (PLZ5.XMo M S → ℂ) → Prop :=
fun {B : Type} {M : CoxeterMatrix B} (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (S : Set (B →₀ ℝ))
    (U : Set (PLZ5.XMo M S)) (f : PLZ5.XMo M S → ℂ) ↦
  ∀ z ∈ U,
    ∃ c ∈ 𝒜,
      ↑z ∈ c.source ∧
        ∃ (N : Set (B → ℂ)) (F : (B → ℂ) → ℂ),
          IsOpen N ∧ ↑c ↑z ∈ N ∧ DifferentiableOn ℂ F N ∧ ∀ z' ∈ U, ↑z' ∈ c.source → ↑c ↑z' ∈ N → f z' = F (↑c ↑z')
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.OnM`](#def-plz5-onm), [`PLZ5.XMo`](#def-plz5-xmo).

<a id="def-plz5-secb"></a>
**`PLZ5.SecB`** (line 42). `f` is a section of `𝒪(l)` over the part `U` of `𝓑(X) = X_𝓜 / ℂ^*`: holomorphic on the inverse image of `U`, with `f(e^t * z) = e^(lt) f(z)`.

```lean
def PLZ5.SecB : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) →
            (S : Set (B →₀ ℝ)) →
              (χ : F16.Bicolouring cs) →
                (m : ℕ) →
                  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) →
                    ℤ → Set (Quot (PLZ5.OrbR S χ m ro)) → (PLZ5.XMo M S → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (S : Set (B →₀ ℝ)) (χ : F16.Bicolouring cs) (m : ℕ)
    (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (l : ℤ) (U : Set (Quot (PLZ5.OrbR S χ m ro)))
    (f : PLZ5.XMo M S → ℂ) ↦
  PLZ5.HolSub 𝒜 S {z : PLZ5.XMo M S | Quot.mk (PLZ5.OrbR S χ m ro) z ∈ U} f ∧
    ∀ (t : ℂ) (z z' : PLZ5.XMo M S),
      Quot.mk (PLZ5.OrbR S χ m ro) z ∈ U → ↑z' = PLZ5.stA χ m ro t ↑z → f z' = Complex.exp (↑l * t) * f z
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`PLZ5.OnM`](#def-plz5-onm), [`PLZ5.stA`](#def-plz5-sta), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.HolSub`](#def-plz5-holsub), [`PLZ5.OrbR`](#def-plz5-orbr), [`PLZ5.XMo`](#def-plz5-xmo).

<a id="def-plz5-cone"></a>
**`PLZ5.Cone`** (line 47). The cone without 0 over a part `U` of a projective space.

```lean
def PLZ5.Cone : {E : Type} →
  [inst : AddCommGroup E] → [inst_1 : _root_.Module ℂ E] → Set (Projectivization ℂ E) → Set E :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℂ E] (U : Set (Projectivization ℂ E)) ↦
  {x : E | ∃ (h : x ≠ 0), Projectivization.mk ℂ x h ∈ U}
```

<a id="def-plz5-secp"></a>
**`PLZ5.SecP`** (line 50). `F` is a section over `U` of the bundle `𝒪(l)` of a projective space, `𝒪(1)` the hyperplane bundle: holomorphic on the cone over `U` without 0 and homogeneous of degree `l`.

```lean
def PLZ5.SecP : {E : Type} →
  [inst : NormedAddCommGroup E] → [inst_1 : NormedSpace ℂ E] → ℤ → Set (Projectivization ℂ E) → (E → ℂ) → Prop :=
fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (l : ℤ) (U : Set (Projectivization ℂ E)) (F : E → ℂ) ↦
  DifferentiableOn ℂ F (PLZ5.Cone U) ∧ ∀ (c : ℂ) (x : E), c ≠ 0 → x ∈ PLZ5.Cone U → F (c • x) = c ^ l * F x
```

Uses: [`PLZ5.Cone`](#def-plz5-cone).

### File `Library/MilnorSteps/RegAOpen.lean`

<a id="def-plz1i-isflatfn"></a>
**`PLZ1I.IsFlatFn`** (line 93). `F` is a flat function on `U` of the system `dw = Ω w` with the degree `k`: `dF = ⟨w, dx⟩` and `F = ⟨x, w⟩ / k` for a solution `w`.

```lean
def PLZ1I.IsFlatFn : {n : ℕ} →
  (((Fin n → ℂ) → Fin n → ℂ) → Set (Fin n → ℂ) → Prop) → ℂ → ((Fin n → ℂ) → ℂ) → Set (Fin n → ℂ) → Prop :=
fun {n : ℕ} (Sys : ((Fin n → ℂ) → Fin n → ℂ) → Set (Fin n → ℂ) → Prop) (k : ℂ) (F : (Fin n → ℂ) → ℂ)
    (U : Set (Fin n → ℂ)) ↦
  ∃ (w : (Fin n → ℂ) → Fin n → ℂ),
    Sys w U ∧
      (∀ x ∈ U, ∃ (L : (Fin n → ℂ) →L[ℂ] ℂ), HasFDerivAt F L x ∧ ∀ (ξ : Fin n → ℂ), L ξ = ∑ k : Fin n, w x k * ξ k) ∧
        ∀ x ∈ U, F x = (∑ k : Fin n, x k * w x k) / k
```

<a id="def-plz1i-pa"></a>
**`PLZ1I.PA`** (line 102). `P_x(t)^m`.

```lean
def PLZ1I.PA : (N : ℕ) → ℕ → (Fin N → ℂ) → ℂ → ℂ :=
fun (N m : ℕ) (x : Fin N → ℂ) (t : ℂ) ↦ (∏ k : Fin N, (t - x k)) ^ m
```

### File `Library/MilnorSteps/RegRg.lean`

<a id="def-plz5-to"></a>
**`PLZ5.TO`** (line 45). The form after `p` flips of the ring round `O ∖ v_j`.

```lean
def PLZ5.TO : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → B → (B → ℝ) → ℕ → B → ℝ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (j : B) (T : B → ℝ) (p : ℕ) (l : B) ↦
  if l = j then
    (-1) ^ p * T j +
      if p ≤ PLZ5.p0 χ m j then 0 else (-1) ^ (p + PLZ5.p0 χ m j + 1) * ∑ e ∈ Finset.univ.erase j, T e * PLZ5.Gam M e j
  else T l
```

Uses: [`PLZ5.Gam`](#def-plz5-gam), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.p0`](#def-plz5-p0).

### File `Library/MilnorSteps/RelNear.lean`

<a id="def-z2pencil-fn"></a>
**`Z2PENCIL.fn`** (line 390). The function of a polynomial on the Euclidean space `ℂ^N`.

```lean
def Z2PENCIL.fn : {N : ℕ} → MvPolynomial (Fin N) ℂ → EuclideanSpace ℂ (Fin N) → ℂ :=
fun {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) ↦ (MvPolynomial.eval x.ofLp) P
```

<a id="def-z2pencil-onlycrit"></a>
**`Z2PENCIL.OnlyCrit`** (line 393). `0` is the only critical point.

```lean
def Z2PENCIL.OnlyCrit : {N : ℕ} → MvPolynomial (Fin N) ℂ → Prop :=
fun {N : ℕ} (P : MvPolynomial (Fin N) ℂ) ↦ ∀ (x : EuclideanSpace ℂ (Fin N)), fderiv ℂ (Z2PENCIL.fn P) x = 0 ↔ x = 0
```

Uses: [`Z2PENCIL.fn`](#def-z2pencil-fn).

### File `Library/MilnorSteps/ResSingle.lean`

<a id="def-plz1-bb"></a>
**`PLZ1.bb`** (line 36). `b_k`: the coefficient of `p^k` in `g_∞ = p^N ∏ (1 - x_k²/p²)^(m/2)`, `N = m (n - 1)`; it is `0` for `k > N`.

```lean
def PLZ1.bb : {n : ℕ} → ℕ → (Fin n → ℂ) → ℤ → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (k : ℤ) ↦
  if k ≤ ↑(m * (n - 1)) then (PowerSeries.coeff (↑(m * (n - 1)) - k).toNat) (DNPOS.useries m x) else 0
```

Uses: [`DNPOS.useries`](#def-dnpos-useries).

<a id="def-plz1-aa"></a>
**`PLZ1.aa`** (line 40). `a_k`: the coefficient of `p^k` in `g_0 = i^(nm) p^(-m) ∏ x_k^m (1 - p²/x_k²)^(m/2)` if no `x_k` is `0`; it is `0` for `k < -m`.

```lean
def PLZ1.aa : {n : ℕ} → ℕ → (Fin n → ℂ) → ℤ → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (k : ℤ) ↦
  if -↑m ≤ k ∧ PLZ1.zc x = 0 then Complex.I ^ (n * m) * (PowerSeries.coeff (k + ↑m).toNat) (DNPOS.vseries m x) else 0
```

Uses: [`DNPOS.vseries`](#def-dnpos-vseries), [`PLZ1.zc`](#def-plz1-zc).

<a id="def-plz1-a0"></a>
**`PLZ1.A0`** (line 45). `A_0`, the formula (eq:Psi).

```lean
def PLZ1.A0 : {n : ℕ} → ℕ → (Fin n → ℂ) → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦
  -∑ k ∈ Finset.range (m * (n - 1) + 1), PLZ1.bb m x ↑k * PLZ1.bb m x (-↑k - 2) / (↑k + 1) -
      ∑ l ∈ Finset.Icc 1 (m - 1), PLZ1.aa m x (-↑l - 1) * PLZ1.aa m x (↑l - 1) / ↑l +
    2 * ∑ k ∈ Finset.range (m * (n - 1) + 1), PLZ1.bb m x ↑k * PLZ1.aa m x (-↑k - 2) / (↑k + 1)
```

Uses: [`PLZ1.bb`](#def-plz1-bb), [`PLZ1.aa`](#def-plz1-aa).

<a id="def-plz1-bl"></a>
**`PLZ1.BL`** (line 51). The coefficients of `B = ∑_{k ≥ 0} b_k p^(k+1)/(k+1) + ∑_{k ≤ -2} a_k p^(k+1)/(k+1)`.

```lean
def PLZ1.BL : {n : ℕ} → ℕ → (Fin n → ℂ) → ℤ →₀ ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦
  (∑ k ∈ Finset.range (m * (n - 1) + 1), fun₀ | ↑k + 1 => PLZ1.bb m x ↑k / (↑k + 1)) +
    ∑ l ∈ Finset.Icc 1 (m - 1), fun₀ | -↑l => PLZ1.aa m x (-↑l - 1) / -↑l
```

Uses: [`PLZ1.bb`](#def-plz1-bb), [`PLZ1.aa`](#def-plz1-aa).

<a id="def-plz1-res"></a>
**`PLZ1.Res`** (line 56). The coefficient of `p^(-1)` in the product of a Laurent polynomial `B` and a series with the coefficients `c`.

```lean
def PLZ1.Res : (ℤ →₀ ℂ) → (ℤ → ℂ) → ℂ :=
fun (B : ℤ →₀ ℂ) (c : ℤ → ℂ) ↦ B.sum fun (j : ℤ) (β : ℂ) ↦ β * c (-1 - j)
```

<a id="def-plz1-unit-a0"></a>
**`PLZ1.UNIT_A0`** (line 185). The proposition that `PLZ1.lemA0` proves.

```lean
def PLZ1.UNIT_A0 : Prop :=
∀ (n m : ℕ),
  2 ≤ n →
    1 ≤ m →
      (∃ (P : MvPolynomial (Fin n) ℂ),
          P.IsHomogeneous (2 * (m * (n - 1)) + 2) ∧ ∀ (x : Fin n → ℂ), PLZ1.A0 m x = (MvPolynomial.eval x) P) ∧
        (∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ),
            (∀ (k : Fin n), s k = 1 ∨ s k = -1) →
              ∏ k : Fin n, s k = 1 → ∀ (x : Fin n → ℂ), (PLZ1.A0 m fun (k : Fin n) ↦ s k * x (τ k)) = PLZ1.A0 m x) ∧
          (∀ (x : Fin n → ℂ),
              (∀ (k : Fin n), x k ≠ 0) →
                PLZ1.A0 m x = PLZ1.Res (PLZ1.BL m x) (PLZ1.aa m x) - PLZ1.Res (PLZ1.BL m x) (PLZ1.bb m x)) ∧
            (∀ (x : Fin n → ℂ), (∃ (k : Fin n), x k = 0) → PLZ1.A0 m x = -PLZ1.Res (PLZ1.BL m x) (PLZ1.bb m x)) ∧
              (m = 1 →
                ∃ (T : MvPolynomial (Fin n) ℂ),
                  T.IsSymmetric ∧ ∀ (x : Fin n → ℂ), PLZ1.A0 m x = (MvPolynomial.eval fun (k : Fin n) ↦ x k ^ 2) T)
```

Uses: [`PLZ1.bb`](#def-plz1-bb), [`PLZ1.Res`](#def-plz1-res), [`PLZ1.A0`](#def-plz1-a0), [`PLZ1.BL`](#def-plz1-bl), [`PLZ1.aa`](#def-plz1-aa).

### File `Library/MilnorSteps/RpCont.lean`

<a id="def-plz5-rp"></a>
**`PLZ5.rp`** (line 53). `e^(iθ) y` in `V_ℂ = V × V`, `y ∈ V`.

```lean
def PLZ5.rp : {B : Type} → ℝ → (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (θ : ℝ) (y : B →₀ ℝ) ↦ (Real.cos θ • y, Real.sin θ • y)
```

<a id="def-plz5-pc"></a>
**`PLZ5.pC`** (line 56). The point `∑ x_l e^(iθ_l) ω_l`.

```lean
def PLZ5.pC : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → ℝ) → (B → ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (x θ : B → ℝ) ↦ ∑ l : B, x l • PLZ5.rp (θ l) (TWM.fundW M l)
```

Uses: [`PLZ5.rp`](#def-plz5-rp), [`TWM.fundW`](VERIFY.md#def-twm-fundw).

<a id="def-plz5-al"></a>
**`PLZ5.al`** (line 59). The angle `π / D`, `D = mh + 2`.

```lean
def PLZ5.al : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Real.pi / (↑m * ↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-cc"></a>
**`PLZ5.CC`** (line 62). **the set `𝒞`** of the paper: `∑ x_l e^(iθ_l) ω_l`, `x_l > 0`, `-πm/D ≤ θ_l ≤ 0`.

```lean
def PLZ5.CC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (x : B → ℝ) (θ : B → ℝ),
      (∀ (l : B), 0 < x l) ∧ (∀ (l : B), -(Real.pi * ↑m / (↑m * ↑χ.order + 2)) ≤ θ l ∧ θ l ≤ 0) ∧ z = PLZ5.pC M x θ}
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.pC`](#def-plz5-pc), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-plz5-aq"></a>
**`PLZ5.aQ`** (line 298). The number `θ_l D / π` at the time `s`.

```lean
def PLZ5.aQ : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → ℝ → B → ℝ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (σ : Bool)
    (s : ℝ) (l : B) ↦
  if σ = true then if χ.colour l = true then -↑m else -s else if χ.colour l = true then -↑m + s else 0
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-zq"></a>
**`PLZ5.ZQ`** (line 301). **the two paths**: `θ_l` goes from its value at `O` to `0` (`σ = false`, `I_1` moves), or to `-πm/D` (`σ = true`, `I_0` moves).

```lean
def PLZ5.ZQ : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → (B → ℝ) → ℝ → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (σ : Bool) (x : B → ℝ) (s : ℝ) ↦
  PLZ5.pC M x fun (l : B) ↦ PLZ5.al χ m * PLZ5.aQ χ m σ s l
```

Uses: [`PLZ5.al`](#def-plz5-al), [`PLZ5.aQ`](#def-plz5-aq), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.pC`](#def-plz5-pc).

### File `Library/MilnorSteps/StDerivBdd.lean`

<a id="def-plz1-gp"></a>
**`PLZ1.gp`** (line 39). The branch `g₊` of `φ^(1/2)` with `dF = g₊ dp` and `Im F = u`.

```lean
def PLZ1.gp : (ℂ → ℝ) → ℂ → ℂ :=
fun (u : ℂ → ℝ) (p : ℂ) ↦ ↑((fderiv ℝ u p) Complex.I) + Complex.I * ↑((fderiv ℝ u p) 1)
```

<a id="def-plz1-up"></a>
**`PLZ1.Up`** (line 49). The open set `{u > 0}`.

```lean
def PLZ1.Up : Set ℂ → (ℂ → ℝ) → Set ℂ :=
fun (Pole : Set ℂ) (u : ℂ → ℝ) ↦ {p : ℂ | p ∉ Pole ∧ 0 < u p}
```

### File `Library/MilnorSteps/StageLemma.lean`

<a id="def-z3stage-gen"></a>
**`Z3Stage.Gen`** (line 468). The closed subgroup `J` is generated, up to closure, by `H` and elements of `N_G(H)`: it contains a group `J₀` between `H` and `N_G(H)` with the same fixed space.

```lean
def Z3Stage.Gen : {G : Type} →
  [inst : Group G] →
    (E : Type) →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : InnerProductSpace ℂ E] →
          [inst_3 : DistribMulAction G E] → [N3RATL.UA G E] → Subgroup G → Subgroup G → Prop :=
fun {G : Type} [Group G] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]
    [N3RATL.UA G E] (H J : Subgroup G) ↦
  ∃ (J0 : Subgroup G), H ≤ J0 ∧ J0 ≤ Subgroup.normalizer ↑H ∧ J0 ≤ J ∧ N3RATL.EH E J = N3RATL.EH E J0
```

Uses: [`N3RATL.EH`](#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua).

<a id="def-z3stage-stp"></a>
**`Z3Stage.StP`** (line 471). **The condition of lem:stages at `H`**: each `N_G(H)/H`-map on the points of `X^H` with a nontrivial stabilizer in `N_G(H)/H`, which is a homotopy equivalence `X^J → Y^J` for each closed `J > H` that is generated up to closure by `H` and elements of `N_G(H)`, extends to an `N_G(H)/H`-map `X^H → Y^H` that is a homotopy equivalence.

```lean
def Z3Stage.StP : {G : Type} →
  [inst : Group G] →
    (E : Type) →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : InnerProductSpace ℂ E] →
          [inst_3 : DistribMulAction G E] →
            [N3RATL.UA G E] →
              (X Y : Type) →
                [TopologicalSpace X] → [MulAction G X] → [TopologicalSpace Y] → [MulAction G Y] → Subgroup G → Prop :=
fun {G : Type} [Group G] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]
    [N3RATL.UA G E] (X Y : Type) [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y] [MulAction G Y]
    (H : Subgroup G) ↦
  ∀ (g : ↑(N3REC.Fx H X) → ↑(N3REC.Fx H Y)),
    ContinuousOn g {x : ↑(N3REC.Fx H X) | Fr1Q.Mk x} →
      (∀ (n : N3REC.Nq H) (x : ↑(N3REC.Fx H X)), Fr1Q.Mk x → g (n • x) = n • g x) →
        (∀ (J : Subgroup G),
            H < J →
              Fr1G3.Closed E J →
                Z3Stage.Gen E H J →
                  N3REC.HE g {x : ↑(N3REC.Fx H X) | ↑x ∈ N3REC.Fx J X} {y : ↑(N3REC.Fx H Y) | ↑y ∈ N3REC.Fx J Y}) →
          ∃ (F : C(↑(N3REC.Fx H X), ↑(N3REC.Fx H Y))),
            N3REC.Eqv (N3REC.Nq H) F ∧
              (∀ (x : ↑(N3REC.Fx H X)), Fr1Q.Mk x → F x = g x) ∧
                ∃ (e : ContinuousMap.HomotopyEquiv ↑(N3REC.Fx H X) ↑(N3REC.Fx H Y)), e.toFun = F
```

Uses: [`Z3Stage.Gen`](#def-z3stage-gen), [`N3REC.instMulActionNqElemFx`](#def-n3rec-instmulactionnqelemfx), [`N3REC.Eqv`](VERIFY.md#def-n3rec-eqv), [`N3REC.Nm`](#def-n3rec-nm), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`N3REC.HE`](#def-n3rec-he), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3REC.Nq`](#def-n3rec-nq), [`Fr1Q.Mk`](VERIFY-DEFINITIONS-2.md#def-fr1q-mk).

### File `Library/MilnorSteps/Tilt.lean`

<a id="def-plz5-flatof"></a>
**`PLZ5.FlatOf`** (line 118). The smallest flat of the arrangement that contains `z`: the vectors orthogonal to each root whose mirror contains `z`.

```lean
def PLZ5.FlatOf : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → (B →₀ ℝ) × (B →₀ ℝ) → Submodule ℝ (B →₀ ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [inst : Group W] (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  { carrier := {v : B →₀ ℝ | ∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → PLZ5.OnM M b z → ((VIII11M.ip M) b) v = 0},
    add_mem' := @PLZ5.FlatOf._proof_2 B W M inst cs z, zero_mem' := PLZ5.FlatOf._proof_3 cs z,
    smul_mem' := PLZ5.FlatOf._proof_4 cs z }
```

Uses: [`PLZ5.IsRoot`](#def-plz5-isroot), [`PLZ5.OnM`](#def-plz5-onm), [`VIII11M.ip`](VERIFY.md#def-viii11m-ip).

<a id="def-plz5-spany"></a>
**`PLZ5.SpanY`** (line 125). The span of the vectors `y_v`, `v ∈ E` (a vertex `v` is a class of labelled vectors, all equal to `± y_v`).

```lean
def PLZ5.SpanY : {B : Type} → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Submodule ℝ (B →₀ ℝ) :=
fun {B : Type} (E : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦ Submodule.span ℝ {y : B →₀ ℝ | ∃ v ∈ E, ∃ q ∈ v, y = q.2}
```

### File `Library/MilnorSteps/TurnCongr.lean`

<a id="def-z3wall-gam"></a>
**`Z3Wall.Gam`** (line 70). `Γ_jk = -(α_j, α_k)`, for the roots with square 2.

```lean
def Z3Wall.Gam : {B : Type} → CoxeterMatrix B → B → B → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (j k : B) ↦ 2 * Real.cos (Real.pi / ↑(M.M j k))
```

<a id="def-z3wall-tq"></a>
**`Z3Wall.Tq`** (line 84). The half turn of `q_k` through the wall of `α_j`, in the form of the lemma.

```lean
def Z3Wall.Tq : {B W : Type} →
  [DecidableEq B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B → (B → ℂ) → ℂ) → B → B → (B → ℂ) → ℂ :=
fun {B W : Type} [DecidableEq B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (m : ℕ) (q : B → (B → ℂ) → ℂ) (j k : B) (z : B → ℂ) ↦
  if k = j then (-1) ^ (m + 1) * q j z
  else q k z + (if χ.colour j = true then 1 else (-1) ^ m) * ↑(Z3Wall.Gam M j k) * q j z
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Z3Wall.Gam`](#def-z3wall-gam).

### File `Library/MilnorSteps/TurnHtpy.lean`

<a id="def-plz5-hf"></a>
**`PLZ5.hf`** (line 49). **the half turn of `lem:wall`** from `y` to `s_j y`: `α_j` turns counterclockwise by `π`, the component in the mirror is constant.

```lean
def PLZ5.hf : {B : Type} → [Fintype B] → CoxeterMatrix B → B → (B → ℂ) → ℝ → B → ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (j : B) (y : B → ℂ) (t : ℝ) ↦
  y +
    ((Complex.exp (↑Real.pi * ↑t * Complex.I) - 1) * (CLFOLDOPP.pr M (F16.simpleRoot j)) y) •
      CLFOLDOPP.cv (F16.simpleRoot j)
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `Library/MilnorSteps/TurnSmul.lean`

<a id="def-plz5-pnorm"></a>
**`PLZ5.PNorm`** (line 64). The functions `p_l` of `lem:wall` with the common scale of the fan: `x_l = p_l ∘ Ψ` on `C`.

```lean
structure PLZ5.PNorm {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (u : (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ) (p : B → (B → ℂ) → ℂ) :
  Prop
number of parameters: 12
fields:
  PLZ5.PNorm.bv : ∀ (l : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p l)
  PLZ5.PNorm.pos : ∀ (l : B), ∀ y ∈ OBEDGE.oCh M, (p l (OBEDGE.re2c y)).im = 0 ∧ 0 < (p l (OBEDGE.re2c y)).re
  PLZ5.PNorm.zero : ∀ (l : B), ∀ z ∈ closure (OBEDGE.tube M), (CLFOLDOPP.pr M (F16.simpleRoot l)) z = 0 → p l z = 0
  PLZ5.PNorm.loc : ∀ (j : B),
      ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ),
        IsOpen N ∧
          (∀ (x : B → ℝ),
              (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                (∀ (k : B), k ≠ j → 0 < (OBEDGE.prR M (F16.simpleRoot k)) x) → OBEDGE.re2c x ∈ N) ∧
            AnalyticOnNhd ℂ e N ∧
              (∀ z ∈ N, e z ≠ 0) ∧
                ∀ z ∈ N ∩ OBEDGE.tube M, p j z = (CLFOLDOPP.pr M (F16.simpleRoot j)) z ^ (m + 1) * e z
  PLZ5.PNorm.turn : ∀ (j k : B),
      HREALM.IsTurnm cs χ m 1 j (fun (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z)
        (Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k)
  PLZ5.PNorm.val : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.Cham M z → ∀ (l : B), ↑(PLZ5.Xc M l z) = p l (u z)
constructor:
  PLZ5.PNorm.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {u : (B →₀ ℝ) × (B →₀ ℝ) → B → ℂ} {p : B → (B → ℂ) → ℂ}
    (bv : ∀ (l : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p l))
    (pos : ∀ (l : B), ∀ y ∈ OBEDGE.oCh M, (p l (OBEDGE.re2c y)).im = 0 ∧ 0 < (p l (OBEDGE.re2c y)).re)
    (zero : ∀ (l : B), ∀ z ∈ closure (OBEDGE.tube M), (CLFOLDOPP.pr M (F16.simpleRoot l)) z = 0 → p l z = 0)
    (loc :
      ∀ (j : B),
        ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ),
          IsOpen N ∧
            (∀ (x : B → ℝ),
                (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                  (∀ (k : B), k ≠ j → 0 < (OBEDGE.prR M (F16.simpleRoot k)) x) → OBEDGE.re2c x ∈ N) ∧
              AnalyticOnNhd ℂ e N ∧
                (∀ z ∈ N, e z ≠ 0) ∧
                  ∀ z ∈ N ∩ OBEDGE.tube M, p j z = (CLFOLDOPP.pr M (F16.simpleRoot j)) z ^ (m + 1) * e z)
    (turn :
      ∀ (j k : B),
        HREALM.IsTurnm cs χ m 1 j (fun (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z)
          (Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k))
    (val : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.Cham M z → ∀ (l : B), ↑(PLZ5.Xc M l z) = p l (u z)) : PLZ5.PNorm cs χ m u p
```

Uses: [`PLZ5.Cham`](#def-plz5-cham), [`BOUNDM.BVm`](VERIFY.md#def-boundm-bvm), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`OBEDGE.prR`](VERIFY-DEFINITIONS-2.md#def-obedge-prr), [`OBEDGE.oCh`](VERIFY-DEFINITIONS-2.md#def-obedge-och), [`PLZ5.Xc`](#def-plz5-xc), [`Z3Wall.Tq`](#def-z3wall-tq), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`OBEDGE.re2c`](VERIFY-DEFINITIONS-2.md#def-obedge-re2c), [`ODDPLAN.uS`](VERIFY.md#def-oddplan-us), [`HREALM.IsTurnm`](VERIFY-DEFINITIONS-2.md#def-hrealm-isturnm), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`OBEDGE.tube`](VERIFY.md#def-obedge-tube).

### File `Library/MilnorSteps/TwoFreeSummands.lean`

<a id="def-plz4-isshear"></a>
**`PLZ4.IsShear`** (line 49). A SHEAR of `N ⊕ R^r`: an automorphism that adds the image of one summand under an `R`-map to another summand; the summands are `N` and the `r` copies of `R`.

```lean
def PLZ4.IsShear : {R N : Type} →
  [inst : Ring R] →
    [inst_1 : AddCommGroup N] →
      [inst_2 : _root_.Module R N] → {r : ℕ} → ((N × (Fin r → R)) ≃ₗ[R] N × (Fin r → R)) → Prop :=
fun {R N : Type} [Ring R] [AddCommGroup N] [_root_.Module R N] {r : ℕ} (T : (N × (Fin r → R)) ≃ₗ[R] N × (Fin r → R)) ↦
  (∃ (i : Fin r) (g : N →ₗ[R] R), ∀ (x : N) (a : Fin r → R), T (x, a) = (x, a + Pi.single i (g x))) ∨
    (∃ (i : Fin r) (g : R →ₗ[R] N), ∀ (x : N) (a : Fin r → R), T (x, a) = (x + g (a i), a)) ∨
      ∃ (i : Fin r) (j : Fin r) (g : R →ₗ[R] R),
        i ≠ j ∧ ∀ (x : N) (a : Fin r → R), T (x, a) = (x, a + Pi.single j (g (a i)))
```

<a id="def-plz4-isshearprod"></a>
**`PLZ4.IsShearProd`** (line 56). A PRODUCT OF SHEARS: an element of the submonoid that the shears generate in the group of automorphisms (so a finite product of shears).

```lean
def PLZ4.IsShearProd : {R N : Type} →
  [inst : Ring R] →
    [inst_1 : AddCommGroup N] →
      [inst_2 : _root_.Module R N] → {r : ℕ} → ((N × (Fin r → R)) ≃ₗ[R] N × (Fin r → R)) → Prop :=
fun {R N : Type} [Ring R] [AddCommGroup N] [_root_.Module R N] {r : ℕ} (T : (N × (Fin r → R)) ≃ₗ[R] N × (Fin r → R)) ↦
  T ∈ Submonoid.closure {S : (N × (Fin r → R)) ≃ₗ[R] N × (Fin r → R) | PLZ4.IsShear S}
```

Uses: [`PLZ4.IsShear`](#def-plz4-isshear).

<a id="def-plz4-twofree"></a>
**`PLZ4.TwoFree`** (line 187). `K` HAS A DIRECT SUMMAND ISOMORPHIC TO `R²`: `K` is the inner direct sum of two submodules `P`, `Q`, and `P` is isomorphic to `R²`.

```lean
def PLZ4.TwoFree : (R K : Type) → [inst : Ring R] → [inst_1 : AddCommGroup K] → [_root_.Module R K] → Prop :=
fun (R K : Type) [Ring R] [AddCommGroup K] [_root_.Module R K] ↦
  ∃ (P : Submodule R K) (Q : Submodule R K), IsCompl P Q ∧ Nonempty (↥P ≃ₗ[R] Fin 2 → R)
```

### File `Library/MilnorSteps/UpComplNull.lean`

<a id="def-plz1-comps"></a>
**`PLZ1.Comps`** (line 109). The set of the components `Ω_j` of an open set.

```lean
def PLZ1.Comps : Set ℂ → Set (Set ℂ) :=
fun (U : Set ℂ) ↦ {Ω : Set ℂ | ∃ p ∈ U, Ω = connectedComponentIn U p}
```

### File `Library/MilnorSteps/WOCont.lean`

<a id="def-plz5-p0"></a>
**`PLZ5.p0`** (line 55). The wall of the ring round `O ∖ v_j` with the numbers `Γ`.

```lean
def PLZ5.p0 : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → B → ℕ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (j : B) ↦
  if χ.colour j = true then m else 0
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-plz5-ff"></a>
**`PLZ5.ff`** (line 94). The angle, stopped at `(m+1)π`.

```lean
def PLZ5.ff : ℕ → ℝ → ℝ :=
fun (m : ℕ) (φ : ℝ) ↦ min φ ((↑m + 1) * Real.pi)
```

### File `Library/MilnorSteps/WallVal.lean`

<a id="def-plz5-atc"></a>
**`PLZ5.AtC`** (line 54). `z` is in `St(A)` and has the coordinates `w` in the list `a` of the vertices.

```lean
def PLZ5.AtC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ →
                Finset (Set ((ℤ × B) × (B →₀ ℝ))) →
                  (B → Set ((ℤ × B) × (B →₀ ℝ))) → (B →₀ ℝ) × (B →₀ ℝ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (a : B → Set ((ℤ × B) × (B →₀ ℝ)))
    (z : (B →₀ ℝ) × (B →₀ ℝ)) (w : B → ℂ) ↦
  z ∈ FLATCHARTS.Stc χ st m A ∧ ∀ (l : B), FLATCHARTS.QU χ st m A z (a l) = w l
```

Uses: [`FLATCHARTS.QU`](#def-flatcharts-qu), [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/AngOfPos.lean`

<a id="def-fr1m-co"></a>
**`Fr1M.co`** (line 157). The coordinates of a point of `E` in the basis of the simple roots, through `L : V_ℂ → E`.

```lean
def Fr1M.co : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {E : Type} →
              [inst_2 : NormedAddCommGroup E] →
                [inst_3 : InnerProductSpace ℂ E] → CoxeterSystem M W → (ROTHOM.VC B ≃ₗ[ℂ] E) → E ≃ₗ[ℝ] B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (cs : CoxeterSystem M W) (L : ROTHOM.VC B ≃ₗ[ℂ] E) ↦
  LinearEquiv.restrictScalars ℝ L.symm ≪≫ₗ (N3Mixed.thE B ≪≫ₗ MILROT.kap cs)
```

Uses: [`N3Mixed.thE`](#def-n3mixed-the), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`MILROT.kap`](#def-milrot-kap).

<a id="def-fr1m-ke"></a>
**`Fr1M.KE`** (line 213). The period cone without `0` in `E`.

```lean
def Fr1M.KE : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {χ : F16.Bicolouring cs} →
                {m : ℕ} →
                  {E : Type} →
                    [inst_4 : NormedAddCommGroup E] →
                      [inst_5 : InnerProductSpace ℂ E] →
                        [FiniteDimensional ℂ E] →
                          [inst_7 : DistribMulAction (Fr1G3.GD χ m) E] →
                            [N3RATL.UA (Fr1G3.GD χ m) E] →
                              {L : ROTHOM.VC B ≃ₗ[ℂ] E} →
                                Fr1G3.IsVC L →
                                  F16.IsIrreducible M →
                                    2 ≤ m →
                                      {st : B → B} →
                                        (∀ (i : B),
                                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order))
                                                (F16.simpleRoot i) =
                                              -F16.simpleRoot (st i)) →
                                          {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} →
                                            EXTENDM.IsHolForm cs χ st m Φ' → SubMulAction (Fr1G3.GD χ m) E :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : Fr1G3.IsVC L)
    (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') ↦
  { carrier := {x : E | (Fr1M.co cs L) x ∈ MILROT.KK hM χ hm2 hst hH}, smul_mem' := Fr1M.KE._proof_1 hL hM hm2 hst hH }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.KK`](VERIFY.md#def-milrot-kk), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`Fr1M.co`](#def-fr1m-co), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/BiUnionMapAtomEmb.lean`

<a id="def-fussred-lft"></a>
**`FUSSRED.lft`** (line 44). The vertex map that acts by `T r` on the copy `r`.

```lean
def FUSSRED.lft : {κ V : Type} → (κ → V → V) → FUSSRED.Cop κ V → FUSSRED.Cop κ V :=
fun {κ V : Type} (T : κ → V → V) (a : FUSSRED.Cop κ V) ↦ { cp := a.cp, vx := T a.cp a.vx }
```

Uses: [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop).

<a id="def-fussred-isfussfan"></a>
**`FUSSRED.IsFussFan`** (line 55). `Φ` is an invariant FUSS FAN: a complete simplicial fan in `V ⊗ ℂ` on the rays `ρ₁(v), ρ₂(v)` of two copies of the vertex set of `CPF^(m)(W)` (`FUSSRAY.ray`), such that the faces of `Φ` in each copy are the faces of `CPF^(m)(W)`, and such that the maps `w ∈ W` and `R` (on both copies) map faces to faces.

```lean
def FUSSRED.IsFussFan : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ ∧
    (∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) s ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m) ∧
      (∀ (w : W), ∀ c ∈ Φ, Finset.image (FUSSRED.lft fun (x : Bool) ↦ R3EVEN.fuAct cs w) c ∈ Φ) ∧
        ∀ c ∈ Φ, Finset.image (FUSSRED.lft fun (x : Bool) ↦ R3EVEN.fuR χ m) c ∈ Φ
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY.md#def-fussred-cop-linearorder), [`FUSSRED.lft`](#def-fussred-lft), [`P1OF.cpfL`](VERIFY.md#def-p1of-cpfl), [`F74.IsCompleteFan`](VERIFY.md#def-f74-iscompletefan), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`R3EVEN.fuR`](VERIFY.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`R3EVEN.fuAct`](VERIFY.md#def-r3even-fuact), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY.md#def-fussray-ray).

### File `Library/MilnorTools/CharacteristicEqSignedFixedSpaces.lean`

<a id="def-paperii-isinvariant"></a>
**`PaperII.IsInvariant`** (line 80). Invariance under the action on the real reflection representation.

```lean
def PaperII.IsInvariant : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → MvPolynomial B ℝ → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (p : MvPolynomial B ℝ) ↦
  ∀ (w : W) (v : B →₀ ℝ),
    (MvPolynomial.eval fun (i : B) ↦ (((F16.CoxeterSystem.geometricRepresentation cs) w) v) i) p =
      (MvPolynomial.eval fun (i : B) ↦ v i) p
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-paperii-basicinvariants"></a>
**`PaperII.BasicInvariants`** (line 86). Homogeneous, algebraically independent generators of the invariant ring.

```lean
structure PaperII.BasicInvariants {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
  Type
number of parameters: 6
fields:
  PaperII.BasicInvariants.generators : Fin (Fintype.card B) → MvPolynomial B ℝ
  PaperII.BasicInvariants.homogeneous : ∀ (i : Fin (Fintype.card B)),
      (self.generators i).IsHomogeneous (self.generators i).totalDegree
  PaperII.BasicInvariants.independent : Function.Injective ⇑(MvPolynomial.aeval self.generators)
  PaperII.BasicInvariants.generates : ∀ (p : MvPolynomial B ℝ),
      p ∈ Algebra.adjoin ℝ (Set.range self.generators) ↔ PaperII.IsInvariant cs p
constructor:
  PaperII.BasicInvariants.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (generators : Fin (Fintype.card B) → MvPolynomial B ℝ)
    (homogeneous : ∀ (i : Fin (Fintype.card B)), (generators i).IsHomogeneous (generators i).totalDegree)
    (independent : Function.Injective ⇑(MvPolynomial.aeval generators))
    (generates : ∀ (p : MvPolynomial B ℝ), p ∈ Algebra.adjoin ℝ (Set.range generators) ↔ PaperII.IsInvariant cs p) :
    PaperII.BasicInvariants cs
```

Uses: [`PaperII.IsInvariant`](#def-paperii-isinvariant).

<a id="def-paperii-basicinvariants-degree"></a>
**`PaperII.BasicInvariants.degree`** (line 94). The source file has no comment on this definition; its meaning is the text below.

```lean
def PaperII.BasicInvariants.degree : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → PaperII.BasicInvariants cs → Fin (Fintype.card B) → ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (f : PaperII.BasicInvariants cs)
    (i : Fin (Fintype.card B)) ↦
  (f.generators i).totalDegree
```

Uses: [`PaperII.BasicInvariants`](#def-paperii-basicinvariants).

### File `Library/MilnorTools/ConeClosed.lean`

<a id="def-flatcharts-bsg"></a>
**`FLATCHARTS.bsg`** (line 142). `1` for `true`, `-1` for `false`.

```lean
def FLATCHARTS.bsg : Bool → ℝ :=
fun (s : Bool) ↦ if s = true then 1 else -1
```

<a id="def-flatcharts-pm"></a>
**`FLATCHARTS.PM`** (line 145). The linked pairs of facets as an abstract model: vertices `X`, space `E`.

```lean
structure FLATCHARTS.PM (X E : Type) [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] : Type
number of parameters: 5
fields:
  FLATCHARTS.PM.F : Finset (Finset X)
  FLATCHARTS.PM.n : ℕ
  FLATCHARTS.PM.lk : Finset X → Finset X → Prop
  FLATCHARTS.PM.r1 : X → E
  FLATCHARTS.PM.r2 : X → E
  FLATCHARTS.PM.g : Finset X → X → X → ℝ
  FLATCHARTS.PM.h : Finset X → X → X → ℝ
  FLATCHARTS.PM.psi : E → X → ℝ
  FLATCHARTS.PM.phi : E → X → ℝ
  FLATCHARTS.PM.lkF : ∀ {A B : Finset X}, self.lk A B → A ∈ self.F ∧ B ∈ self.F
  FLATCHARTS.PM.cd : ∀ {A : Finset X}, A ∈ self.F → A.card = self.n
  FLATCHARTS.PM.self : ∀ {A : Finset X}, A ∈ self.F → self.lk A A
  FLATCHARTS.PM.gs : ∀ {A : Finset X}, A ∈ self.F → ∀ a ∈ A, ∀ b ∈ A, self.g A a b = if a = b then 1 else 0
  FLATCHARTS.PM.hs : ∀ {A : Finset X}, A ∈ self.F → ∀ a ∈ A, ∀ b ∈ A, self.h A a b = if a = b then 1 else 0
  FLATCHARTS.PM.GH : ∀ {A B : Finset X},
      self.lk A B → ∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ B, self.g A a b * self.h B b a' = if a = a' then 1 else 0
  FLATCHARTS.PM.HG : ∀ {A B : Finset X},
      self.lk A B → ∀ b ∈ B, ∀ b' ∈ B, ∑ a ∈ A, self.h B b a * self.g A a b' = if b = b' then 1 else 0
  FLATCHARTS.PM.rg : ∀ {A B : Finset X}, self.lk A B → ∀ a ∈ A, (∀ b ∈ B, 0 ≤ self.g A a b) ∨ ∀ b ∈ B, self.g A a b ≤ 0
  FLATCHARTS.PM.rh : ∀ {A B : Finset X}, self.lk A B → ∀ b ∈ B, (∀ a ∈ A, 0 ≤ self.h B b a) ∨ ∀ a ∈ A, self.h B b a ≤ 0
  FLATCHARTS.PM.mono : ∀ {A B : Finset X},
      self.lk A B → (∀ a ∈ A, ∀ b ∈ B, 0 ≤ self.g A a b) → (∀ b ∈ B, ∀ a ∈ A, 0 ≤ self.h B b a) → A = B
  FLATCHARTS.PM.flA : ∀ {A : Finset X},
      A ∈ self.F →
        ∀ a ∈ A,
          ∀ (s : Bool),
            ∃ (q : X) (c : X → ℝ),
              ∀ (B : Finset X),
                self.lk A B →
                  (∀ b ∈ B, 0 ≤ FLATCHARTS.bsg s * self.g A a b) →
                    q ∉ A ∧
                      self.lk (insert q (A.erase a)) B ∧
                        (∀ b ∈ B, self.h B b q = -self.h B b a + ∑ e ∈ A.erase a, c e * self.h B b e) ∧
                          ∀ (A' : Finset X), self.lk A' B → A' ≠ A → A.erase a ⊆ A' → A' = insert q (A.erase a)
  FLATCHARTS.PM.flB : ∀ {B : Finset X},
      B ∈ self.F →
        ∀ b ∈ B,
          ∀ (s : Bool),
            ∃ (q : X) (c : X → ℝ),
              ∀ (A : Finset X),
                self.lk A B →
                  (∀ a ∈ A, 0 ≤ FLATCHARTS.bsg s * self.h B b a) →
                    q ∉ B ∧
                      self.lk A (insert q (B.erase b)) ∧
                        (∀ a ∈ A, self.g A a q = -self.g A a b + ∑ e ∈ B.erase b, c e * self.g A a e) ∧
                          ∀ (B' : Finset X), self.lk A B' → B' ≠ B → B.erase b ⊆ B' → B' = insert q (B.erase b)
  FLATCHARTS.PM.cov : ∀ (z : E),
      ∃ (A : Finset X) (B : Finset X),
        self.lk A B ∧
          (∀ (i : X), 0 ≤ self.psi z i) ∧
            (∀ (i : X), 0 ≤ self.phi z i) ∧
              (∀ i ∉ A, self.psi z i = 0) ∧
                (∀ i ∉ B, self.phi z i = 0) ∧ z = ∑ a ∈ A, self.psi z a • self.r1 a + ∑ b ∈ B, self.phi z b • self.r2 b
  FLATCHARTS.PM.uni : ∀ {A B : Finset X},
      self.lk A B →
        ∀ (p q : X → ℝ),
          (∀ (i : X), 0 ≤ p i) →
            (∀ (i : X), 0 ≤ q i) →
              (∀ i ∉ A, p i = 0) →
                (∀ i ∉ B, q i = 0) →
                  ∀ (z : E), z = ∑ a ∈ A, p a • self.r1 a + ∑ b ∈ B, q b • self.r2 b → self.psi z = p ∧ self.phi z = q
  FLATCHARTS.PM.gal : ∀ (z : E) {A B A' B' : Finset X},
      self.lk A B →
        (∀ i ∉ A, self.psi z i = 0) →
          (∀ i ∉ B, self.phi z i = 0) →
            self.lk A' B' →
              (∀ i ∉ A', self.psi z i = 0) →
                (∀ i ∉ B', self.phi z i = 0) →
                  Relation.ReflTransGen
                    (fun (P Q : Finset X × Finset X) ↦
                      (self.lk P.1 P.2 ∧ (∀ i ∉ P.1, self.psi z i = 0) ∧ ∀ i ∉ P.2, self.phi z i = 0) ∧
                        (self.lk Q.1 Q.2 ∧ (∀ i ∉ Q.1, self.psi z i = 0) ∧ ∀ i ∉ Q.2, self.phi z i = 0) ∧
                          (P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card ∨ P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))
                    (A, B) (A', B')
constructor:
  FLATCHARTS.PM.mk {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] (F : Finset (Finset X)) (n : ℕ)
    (lk : Finset X → Finset X → Prop) (r1 r2 : X → E) (g h : Finset X → X → X → ℝ) (psi phi : E → X → ℝ)
    (lkF : ∀ {A B : Finset X}, lk A B → A ∈ F ∧ B ∈ F) (cd : ∀ {A : Finset X}, A ∈ F → A.card = n)
    (self : ∀ {A : Finset X}, A ∈ F → lk A A)
    (gs : ∀ {A : Finset X}, A ∈ F → ∀ a ∈ A, ∀ b ∈ A, g A a b = if a = b then 1 else 0)
    (hs : ∀ {A : Finset X}, A ∈ F → ∀ a ∈ A, ∀ b ∈ A, h A a b = if a = b then 1 else 0)
    (GH : ∀ {A B : Finset X}, lk A B → ∀ a ∈ A, ∀ a' ∈ A, ∑ b ∈ B, g A a b * h B b a' = if a = a' then 1 else 0)
    (HG : ∀ {A B : Finset X}, lk A B → ∀ b ∈ B, ∀ b' ∈ B, ∑ a ∈ A, h B b a * g A a b' = if b = b' then 1 else 0)
    (rg : ∀ {A B : Finset X}, lk A B → ∀ a ∈ A, (∀ b ∈ B, 0 ≤ g A a b) ∨ ∀ b ∈ B, g A a b ≤ 0)
    (rh : ∀ {A B : Finset X}, lk A B → ∀ b ∈ B, (∀ a ∈ A, 0 ≤ h B b a) ∨ ∀ a ∈ A, h B b a ≤ 0)
    (mono : ∀ {A B : Finset X}, lk A B → (∀ a ∈ A, ∀ b ∈ B, 0 ≤ g A a b) → (∀ b ∈ B, ∀ a ∈ A, 0 ≤ h B b a) → A = B)
    (flA :
      ∀ {A : Finset X},
        A ∈ F →
          ∀ a ∈ A,
            ∀ (s : Bool),
              ∃ (q : X) (c : X → ℝ),
                ∀ (B : Finset X),
                  lk A B →
                    (∀ b ∈ B, 0 ≤ FLATCHARTS.bsg s * g A a b) →
                      q ∉ A ∧
                        lk (insert q (A.erase a)) B ∧
                          (∀ b ∈ B, h B b q = -h B b a + ∑ e ∈ A.erase a, c e * h B b e) ∧
                            ∀ (A' : Finset X), lk A' B → A' ≠ A → A.erase a ⊆ A' → A' = insert q (A.erase a))
    (flB :
      ∀ {B : Finset X},
        B ∈ F →
          ∀ b ∈ B,
            ∀ (s : Bool),
              ∃ (q : X) (c : X → ℝ),
                ∀ (A : Finset X),
                  lk A B →
                    (∀ a ∈ A, 0 ≤ FLATCHARTS.bsg s * h B b a) →
                      q ∉ B ∧
                        lk A (insert q (B.erase b)) ∧
                          (∀ a ∈ A, g A a q = -g A a b + ∑ e ∈ B.erase b, c e * g A a e) ∧
                            ∀ (B' : Finset X), lk A B' → B' ≠ B → B.erase b ⊆ B' → B' = insert q (B.erase b))
    (cov :
      ∀ (z : E),
        ∃ (A : Finset X) (B : Finset X),
          lk A B ∧
            (∀ (i : X), 0 ≤ psi z i) ∧
              (∀ (i : X), 0 ≤ phi z i) ∧
                (∀ i ∉ A, psi z i = 0) ∧ (∀ i ∉ B, phi z i = 0) ∧ z = ∑ a ∈ A, psi z a • r1 a + ∑ b ∈ B, phi z b • r2 b)
    (uni :
      ∀ {A B : Finset X},
        lk A B →
          ∀ (p q : X → ℝ),
            (∀ (i : X), 0 ≤ p i) →
              (∀ (i : X), 0 ≤ q i) →
                (∀ i ∉ A, p i = 0) →
                  (∀ i ∉ B, q i = 0) → ∀ (z : E), z = ∑ a ∈ A, p a • r1 a + ∑ b ∈ B, q b • r2 b → psi z = p ∧ phi z = q)
    (gal :
      ∀ (z : E) {A B A' B' : Finset X},
        lk A B →
          (∀ i ∉ A, psi z i = 0) →
            (∀ i ∉ B, phi z i = 0) →
              lk A' B' →
                (∀ i ∉ A', psi z i = 0) →
                  (∀ i ∉ B', phi z i = 0) →
                    Relation.ReflTransGen
                      (fun (P Q : Finset X × Finset X) ↦
                        (lk P.1 P.2 ∧ (∀ i ∉ P.1, psi z i = 0) ∧ ∀ i ∉ P.2, phi z i = 0) ∧
                          (lk Q.1 Q.2 ∧ (∀ i ∉ Q.1, psi z i = 0) ∧ ∀ i ∉ Q.2, phi z i = 0) ∧
                            (P.1 = Q.1 ∧ (P.2 ∩ Q.2).card + 1 = P.2.card ∨ P.2 = Q.2 ∧ (P.1 ∩ Q.1).card + 1 = P.1.card))
                      (A, B) (A', B')) :
    FLATCHARTS.PM X E
```

Uses: [`FLATCHARTS.bsg`](#def-flatcharts-bsg).

<a id="def-flatcharts-pm-at"></a>
**`FLATCHARTS.PM.At`** (line 185). The pair `(A, B)` is at `z`: `z` is in its cone.

```lean
def FLATCHARTS.PM.At : {X E : Type} →
  [inst : LinearOrder X] →
    [inst_1 : AddCommGroup E] → [inst_2 : _root_.Module ℝ E] → FLATCHARTS.PM X E → E → Finset X → Finset X → Prop :=
fun {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] (P : FLATCHARTS.PM X E) (z : E) (A B : Finset X) ↦
  P.lk A B ∧ (∀ i ∉ A, P.psi z i = 0) ∧ ∀ i ∉ B, P.phi z i = 0
```

Uses: [`FLATCHARTS.PM`](#def-flatcharts-pm).

<a id="def-flatcharts-iscf"></a>
**`FLATCHARTS.IsCf`** (line 583). `r` is the coefficient of `d_a` in the expansion of `d_b` in the `d_e`, `e` a lift of the `m`-cluster of the facet `A` in the window `[t_b + δ, t_b + δ + L - 1]`, for the lift `a` in this window.

```lean
def FLATCHARTS.IsCf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) (r : ℝ) ↦
  ∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W),
    VIII11M.Fct χ st m C y f A ∧
      ∃ x ∈ C,
        ∃ (z : ℤ × B) (y' : B →₀ ℝ),
          FUSSPL.IsPl χ z ∧
            a = VIII11M.cl χ st m x (y x) ∧
              b = VIII11M.cl χ st m z y' ∧
                z.1 + δ ≤ x.1 ∧
                  x.1 ≤ z.1 + δ + VIII11M.Lp χ m - 1 ∧
                    ∃ (G : ℤ × B → ℝ), FUSSPL.dv χ z = ∑ e ∈ VIII11M.Wn χ m C (z.1 + δ), G e • FUSSPL.dv χ e ∧ r = G x
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`VIII11M.Wn`](VERIFY.md#def-viii11m-wn), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`VIII11M.Fct`](VERIFY.md#def-viii11m-fct).

<a id="def-flatcharts-cf"></a>
**`FLATCHARTS.cf`** (line 589). The coefficient of `IsCf`.

```lean
def FLATCHARTS.cf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (δ : ℤ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  if h : ∃ (r : ℝ), FLATCHARTS.IsCf χ st m δ A a b r then h.choose else 0
```

Uses: [`FLATCHARTS.IsCf`](#def-flatcharts-iscf), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-clo"></a>
**`FLATCHARTS.clo`** (line 711). A linear order of the classes (any order will do).

```lean
@[instance_reducible] def FLATCHARTS.clo : (B : Type) → LinearOrder (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun (B : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

<a id="def-flatcharts-cdec"></a>
**`FLATCHARTS.cdec`** (line 715). Equality of classes, from this order.

```lean
@[instance_reducible] def FLATCHARTS.cdec : (B : Type) → DecidableEq (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun (B : Type) (a b : Set ((ℤ × B) × (B →₀ ℝ))) ↦ LinearOrder.toDecidableEq a b
```

Uses: [`FLATCHARTS.clo`](#def-flatcharts-clo).

<a id="def-flatcharts-fs"></a>
**`FLATCHARTS.Fs`** (line 720). The facets, as finite sets.

```lean
def FLATCHARTS.Fs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Finset (Finset (Set ((ℤ × B) × (B →₀ ℝ)))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  if h : (VIII11M.Fcs χ st m).Finite then
    Finset.image (fun (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ↦ if h : A.Finite then h.toFinset else ∅) h.toFinset
  else ∅
```

Uses: [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-gv"></a>
**`FLATCHARTS.gV`** (line 758). **The entry `G^(A,A')_ab`**, `a` a vertex of the facet `A`, `b` a vertex of `A'`: the coefficient of `d_a` in the expansion `d_b = ∑ G_eb d_e`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def FLATCHARTS.gV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (a b : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  FLATCHARTS.cf χ st m (1 - VIII11M.Lp χ m) A a b
```

Uses: [`FLATCHARTS.cf`](#def-flatcharts-cf), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-hv"></a>
**`FLATCHARTS.hV`** (line 761). **The entry `H^(A,A')_ba`**, `a` a vertex of the facet `A`, `b` a vertex of `A'`: the coefficient of `d_b` in the expansion `d_a = ∑ H_ea d_e`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def FLATCHARTS.hV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (b a : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  FLATCHARTS.cf χ st m 0 A' b a
```

Uses: [`FLATCHARTS.cf`](#def-flatcharts-cf), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-lk"></a>
**`FLATCHARTS.LK`** (line 764). `(A, A')` is a linked pair of facets.

```lean
def FLATCHARTS.LK : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  ↑A ∈ VIII11M.Fcs χ st m ∧ ↑A' ∈ VIII11M.Fcs χ st m ∧ VIII11M.Linked χ st m ↑A ↑A'
```

Uses: [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY.md#def-viii11m-linked), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-vtop"></a>
**`FLATCHARTS.vtop`** (line 1299). The usual topology of the real space with the basis `B`.

```lean
@[instance_reducible] def FLATCHARTS.vtop : (B : Type) → TopologicalSpace (B →₀ ℝ) :=
fun (B : Type) ↦ TopologicalSpace.induced (fun (v : B →₀ ℝ) ↦ ⇑v) inferInstance
```

<a id="def-flatcharts-iscrd"></a>
**`FLATCHARTS.IsCrd`** (line 1324). `z = ∑ p_a r_1(a) + ∑ q_b r_2(b)` with `p, q ≥ 0`, `p` zero off `A` and `q` zero off `A'`, for a linked pair `(A, A')` of facets: `p` and `q` are the coordinates of the point `z` of `cone(A, A')`.

```lean
def FLATCHARTS.IsCrd : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → (B →₀ ℝ) × (B →₀ ℝ) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) (p q : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) ↦
  ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
    FLATCHARTS.LK χ st m A A' ∧
      (∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), 0 ≤ p v) ∧
        (∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), 0 ≤ q v) ∧
          (∀ v ∉ A, p v = 0) ∧
            (∀ v ∉ A', q v = 0) ∧ z = ∑ a ∈ A, p a • VIII11M.rv χ m false a + ∑ b ∈ A', q b • VIII11M.rv χ m true b
```

Uses: [`VIII11M.rv`](VERIFY.md#def-viii11m-rv), [`FLATCHARTS.LK`](#def-flatcharts-lk), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-psiv"></a>
**`FLATCHARTS.psiV`** (line 1330). **`ψ(z)`**, the first coordinate vector of `z`.

```lean
def FLATCHARTS.psiV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  if h : ∃ (p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ)), FLATCHARTS.IsCrd χ st m z p.1 p.2 then
    h.choose.1
  else 0
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.IsCrd`](#def-flatcharts-iscrd).

<a id="def-flatcharts-phiv"></a>
**`FLATCHARTS.phiV`** (line 1335). **`φ(z)`**, the second coordinate vector of `z`.

```lean
def FLATCHARTS.phiV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  if h : ∃ (p : (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ) × (Set ((ℤ × B) × (B →₀ ℝ)) → ℝ)), FLATCHARTS.IsCrd χ st m z p.1 p.2 then
    h.choose.2
  else 0
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.IsCrd`](#def-flatcharts-iscrd).

<a id="def-flatcharts-mp"></a>
**`FLATCHARTS.MP`** (line 1497). The model of the linked pairs of the facets of `CPF^(m)(W)`.

```lean
def FLATCHARTS.MP : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} →
                    2 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          FLATCHARTS.PM (Set ((ℤ × B) × (B →₀ ℝ))) ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [inst_3 : Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
    (hm2 : 2 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ↦
  { F := FLATCHARTS.Fs χ st m, n := Fintype.card B, lk := FLATCHARTS.LK χ st m, r1 := VIII11M.rv χ m false,
    r2 := VIII11M.rv χ m true, g := fun (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦ FLATCHARTS.gV χ st m ↑A,
    h := fun (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦ FLATCHARTS.hV χ st m ↑A, psi := FLATCHARTS.psiV χ st m,
    phi := FLATCHARTS.phiV χ st m, lkF := @FLATCHARTS.MP._proof_5 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    cd := @FLATCHARTS.MP._proof_6 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    self := @FLATCHARTS.MP._proof_7 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    gs := @FLATCHARTS.MP._proof_8 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    hs := @FLATCHARTS.MP._proof_9 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    GH := @FLATCHARTS.MP._proof_10 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    HG := @FLATCHARTS.MP._proof_11 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    rg := fun {A B_1 : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (h : FLATCHARTS.LK χ st m A B_1) ↦
      FLATCHARTS.gV_row hM χ hm2 hst h,
    rh := fun {A B_1 : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (h : FLATCHARTS.LK χ st m A B_1) ↦
      FLATCHARTS.hV_row hM χ hm2 hst h,
    mono := fun {A B_1 : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (h : FLATCHARTS.LK χ st m A B_1) ↦
      FLATCHARTS.mono_eq hM χ hm2 hst h,
    flA := @FLATCHARTS.MP._proof_12 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    flB := @FLATCHARTS.MP._proof_13 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    cov := FLATCHARTS.MP._proof_14 hM χ hm2 hst,
    uni := @FLATCHARTS.MP._proof_15 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    gal := FLATCHARTS.MP._proof_16 hM χ hm2 hst }
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`VIII11M.rv`](VERIFY.md#def-viii11m-rv), [`FLATCHARTS.LK`](#def-flatcharts-lk), [`FLATCHARTS.hV`](#def-flatcharts-hv), [`FLATCHARTS.gV`](#def-flatcharts-gv), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FLATCHARTS.PM`](#def-flatcharts-pm), [`FLATCHARTS.phiV`](#def-flatcharts-phiv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.Fs`](#def-flatcharts-fs), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-flatcharts-fanof"></a>
**`FLATCHARTS.FanOf`** (line 1541). The set of all faces of the cones in `S`.

```lean
def FLATCHARTS.FanOf : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set (Set E) → Set (Set E) :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (S : Set (Set E)) ↦ {F : Set E | ∃ T ∈ S, VIII11M.IsFaceOf F T}
```

Uses: [`VIII11M.IsFaceOf`](#def-viii11m-isfaceof).

<a id="def-flatcharts-cg"></a>
**`FLATCHARTS.CG`** (line 1548). The cone `G^(A,A')(ℝ_≥0^A')` in `ℝ^A`.

```lean
def FLATCHARTS.CG : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (↥A → ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {q : ↥A → ℝ |
    ∃ (p : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
      (∀ b ∈ A', 0 ≤ p b) ∧ ∀ (a : ↥A), q a = ∑ b ∈ A', FLATCHARTS.gV χ st m (↑A) (↑a) b * p b}
```

Uses: [`FLATCHARTS.gV`](#def-flatcharts-gv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-ch"></a>
**`FLATCHARTS.CH`** (line 1552). The cone `H^(A,A')(ℝ_≥0^A)` in `ℝ^A'`.

```lean
def FLATCHARTS.CH : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) → Set (↥A' → ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {q : ↥A' → ℝ |
    ∃ (p : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
      (∀ a ∈ A, 0 ≤ p a) ∧ ∀ (b : ↥A'), q b = ∑ a ∈ A, FLATCHARTS.hV χ st m (↑A') (↑b) a * p a}
```

Uses: [`FLATCHARTS.hV`](#def-flatcharts-hv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/ConeOfCone.lean`

<a id="def-viii11j-iscsfan"></a>
**`VIII11J.IsCSFan`** (line 47). `F` is a COMPLETE SIMPLICIAL FAN in the space `E`, as a set of cones (sets of points): it is finite; each cone is simplicial (spanned by linearly independent vectors); each face of a cone of `F` is in `F`; two cones of `F` meet in a common face; the cones cover `E`.

```lean
def VIII11J.IsCSFan : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set (Set E) → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F : Set (Set E)) ↦
  F.Finite ∧
    (∀ σ ∈ F, ∃ (d : ℕ), VIII11M.IsSimp σ d) ∧
      (∀ σ ∈ F, ∀ (τ : Set E), VIII11M.IsFaceOf τ σ → τ ∈ F) ∧
        (∀ σ ∈ F, ∀ σ' ∈ F, VIII11M.IsFaceOf (σ ∩ σ') σ ∧ VIII11M.IsFaceOf (σ ∩ σ') σ') ∧ ⋃₀ F = Set.univ
```

Uses: [`VIII11M.IsSimp`](#def-viii11m-issimp), [`VIII11M.IsFaceOf`](#def-viii11m-isfaceof).

<a id="def-viii11j-maxc"></a>
**`VIII11J.maxC`** (line 53). The maximal cones of a set `F` of cones.

```lean
def VIII11J.maxC : {E : Type} → Set (Set E) → Set (Set E) :=
fun {E : Type} (F : Set (Set E)) ↦ {T : Set E | Maximal (fun (σ : Set E) ↦ σ ∈ F) T}
```

<a id="def-viii11j-om"></a>
**`VIII11J.om`** (line 96). The source file has no comment on this definition; its meaning is the text below.

```lean
def VIII11J.om : {B : Type} → CoxeterMatrix B → B → B →₀ ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (i : B) ↦ 2 • TWM.fundW M i
```

Uses: [`TWM.fundW`](VERIFY.md#def-twm-fundw).

### File `Library/MilnorTools/ConnectedOfCentre.lean`

<a id="def-thmred-latticeroots"></a>
**`THMRED.latticeRoots`** (line 253). The vectors `v` with `⟪v, v⟫ = 2` of the lattice of the integral combinations of the `a_i`.

```lean
def THMRED.latticeRoots.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → {ι : Type u_2} → [Fintype ι] → (ι → E) → Set E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} [Fintype ι] (a : ι → E) ↦
  {v : E | inner ℝ v v = 2 ∧ ∃ (n : ι → ℤ), v = ∑ i : ι, ↑(n i) • a i}
```

<a id="def-thmred-iscol"></a>
**`THMRED.IsCol`** (line 526). `χ` is a two-colouring of the diagram of the Gram matrix `G`.

```lean
def THMRED.IsCol.{u_1} : {ι : Type u_1} → (ι → ι → ℝ) → (ι → Bool) → Prop :=
fun {ι : Type u_1} (G : ι → ι → ℝ) (χ : ι → Bool) ↦ ∀ (i j : ι), i ≠ j → G i j ≠ 0 → χ i ≠ χ j
```

### File `Library/MilnorTools/DetNeReg.lean`

<a id="def-evretract-reg"></a>
**`EVRETRACT.Reg`** (line 478). The points on no mirror.

```lean
def EVRETRACT.Reg : {n : ℕ} → Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) → Set (Fin n → ℂ) :=
fun {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) ↦
  {y : Fin n → ℂ | ∀ (s : FLATMAP.Refl W), (NCL.cmat ↑s).mulVec y ≠ y}
```

Uses: [`NCL.cmat`](VERIFY.md#def-ncl-cmat), [`FLATMAP.Refl`](VERIFY.md#def-flatmap-refl), [`NCL.EV`](VERIFY.md#def-ncl-ev), [`NCCount.IsRefl`](VERIFY.md#def-nccount-isrefl).

### File `Library/MilnorTools/DiffConst.lean`

<a id="def-fr1pl-ck"></a>
**`Fr1Pl.CK`** (line 1114). The complex cone over `K`.

```lean
def Fr1Pl.CK : {V : Type} → [inst : NormedAddCommGroup V] → [InnerProductSpace ℂ V] → Set V → Set V :=
fun {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (K : Set V) ↦ {x : V | ∃ (c : ℂ), c ≠ 0 ∧ c • x ∈ K}
```

<a id="def-fr1pl-uc"></a>
**`Fr1Pl.Uc`** (line 1727). The complement of the complex cone over `K`, without 0.

```lean
def Fr1Pl.Uc : {V : Type} → [inst : NormedAddCommGroup V] → [InnerProductSpace ℂ V] → Set V → Set V :=
fun {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (K : Set V) ↦ {x : V | x ≠ 0 ∧ x ∉ Fr1Pl.CK K}
```

Uses: [`Fr1Pl.CK`](#def-fr1pl-ck).

<a id="def-fr1pl-kp"></a>
**`Fr1Pl.Kp`** (line 2630). The points of the period cone, without 0, in the fixed space of `H`.

```lean
def Fr1Pl.Kp : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (χ : F16.Bicolouring cs) →
                (B → B) →
                  (m : ℕ) →
                    CLCHART.VC cs ≃ₜ CLCHART.VC cs →
                      {E : Type} →
                        [inst_4 : NormedAddCommGroup E] →
                          [inst_5 : InnerProductSpace ℂ E] →
                            [FiniteDimensional ℂ E] →
                              [inst_7 : DistribMulAction (Fr1G3.GD χ m) E] →
                                [inst_8 : N3RATL.UA (Fr1G3.GD χ m) E] →
                                  (ROTHOM.VC B ≃ₗ[ℂ] E) → (H : Subgroup (Fr1G3.GD χ m)) → Set ↥(N3RATL.EH E H) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E]
    [N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E) (H : Subgroup (Fr1G3.GD χ m)) ↦
  {x : ↥(N3RATL.EH E H) | (Fr1M.co cs L) ↑x ∈ SETCMP.KC cs χ st m Φ'}
```

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`N3RATL.EH`](#def-n3ratl-eh), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1M.co`](#def-fr1m-co).

<a id="def-fr1pr-qh"></a>
**`Fr1Pr.qh`** (line 3102). The group `μ_D` in `N(H)/H`.

```lean
def Fr1Pr.qh : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          {χ : F16.Bicolouring cs} →
            {m : ℕ} → (H : Subgroup (Fr1G3.GD χ m)) → Multiplicative (ZMod (Fr1G3.dg χ m)) →* N3REC.Nq H :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
    (H : Subgroup (Fr1G3.GD χ m)) ↦
  (QuotientGroup.mk' (H.subgroupOf (N3REC.Nm H))).comp
    { toFun := fun (k : Multiplicative (ZMod (Fr1G3.dg χ m))) ↦ ⟨(1, k), Fr1Pr.qh._proof_2 H k⟩,
      map_one' := Fr1Pr.qh._proof_4 H, map_mul' := Fr1Pr.qh._proof_6 H }
```

Uses: [`N3REC.Nm`](#def-n3rec-nm), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3REC.Nq`](#def-n3rec-nq), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd).

### File `Library/MilnorTools/ExactId.lean`

<a id="def-dnpos-omd"></a>
**`DNPOS.OmD`** (line 46). The connection form of type `D_n` in the coordinates of `ℂⁿ`: `m ∑_(b > 0) b(ξ)/b(z) · b(W)/2 · b`.

```lean
def DNPOS.OmD : {n : ℕ} → ℕ → (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → Fin n → ℂ :=
fun {n : ℕ} (m : ℕ) (z ξ W : Fin n → ℂ) (k : Fin n) ↦
  ∑ j : Fin n,
    if j = k then 0 else ↑m / 2 * ((ξ k - ξ j) / (z k - z j) * (W k - W j) + (ξ k + ξ j) / (z k + z j) * (W k + W j))
```

### File `Library/MilnorTools/ExistsSplitTop.lean`

<a id="def-sigrows-isinv"></a>
**`SIGROWS.IsInv`** (line 37). `f` is an invariant polynomial of `W` on `V_ℂ`.

```lean
def SIGROWS.IsInv : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → MvPolynomial B ℂ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (f : MvPolynomial B ℂ) ↦
  ∀ (w : W) (x : B → ℂ), (MvPolynomial.eval ((C86.mC cs w).mulVec x)) f = (MvPolynomial.eval x) f
```

Uses: [`C86.mC`](#def-c86-mc).

<a id="def-sigrows-degreesof"></a>
**`SIGROWS.DegreesOf`** (line 40). `d_1, …, d_n` are the degrees of `W`: the degrees of homogeneous, algebraically independent generators of the invariants.

```lean
def SIGROWS.DegreesOf : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (Fin (Fintype.card B) → ℕ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (d : Fin (Fintype.card B) → ℕ) ↦
  ∃ (p : Fin (Fintype.card B) → MvPolynomial B ℂ),
    (∀ (i : Fin (Fintype.card B)), 0 < d i ∧ (p i).IsHomogeneous (d i) ∧ SIGROWS.IsInv cs (p i)) ∧
      AlgebraicIndependent ℂ p ∧ ∀ (f : MvPolynomial B ℂ), SIGROWS.IsInv cs f → f ∈ Algebra.adjoin ℂ (Set.range p)
```

Uses: [`SIGROWS.IsInv`](#def-sigrows-isinv).

### File `Library/MilnorTools/FacesOne.lean`

<a id="def-fanone-isfan"></a>
**`FANONE.IsFan`** (line 38). `Φ` is a complete simplicial fan in `V ⊗ ℂ` on the rays `ρ₁(v)` (first copy, `false`) and `ρ₂(v)` (second copy, `true`) of the vertices `v` of `CPF^(m)(W)` (`FUSSRAY.ray`), and for each copy the rays of a set `s` of vertices span a cone of `Φ` if and only if `s` is a face of `CPF^(m)(W)`.

```lean
def FANONE.IsFan : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → ℕ → Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))) ↦
  F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ ∧
    ∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) s ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m
```

Uses: [`FUSSRED.Cop.linearOrder`](VERIFY.md#def-fussred-cop-linearorder), [`P1OF.cpfL`](VERIFY.md#def-p1of-cpfl), [`F74.IsCompleteFan`](VERIFY.md#def-f74-iscompletefan), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY.md#def-fussray-ray).

### File `Library/MilnorTools/FlatHomeo.lean`

<a id="def-flatcharts-flat4"></a>
**`FLATCHARTS.FLAT4`** (line 418). **Lemma 2.2**, the flat charts, at each point `z₀` that is not on a mirror.

```lean
def FLATCHARTS.FLAT4 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  (∀ (A A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      z₀ ∈ FLATCHARTS.Stc χ st m A →
        z₀ ∈ FLATCHARTS.Std χ st m A' → FLATCHARTS.LK χ st m A A' ∧ z₀ ∈ VIII11M.tau χ m ↑A ↑A') ∧
    ∀ (As : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      z₀ ∈ FLATCHARTS.Stc χ st m As →
        ∃ (T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
          (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              z₀ ∈ FLATCHARTS.Stc χ st m A →
                (∀ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                    z₀ ∈ FLATCHARTS.Std χ st m A' →
                      ∀ a' ∈ As,
                        ∀ b ∈ A', ∑ a ∈ A, T A a' a * FLATCHARTS.gV χ st m (↑A) a b = FLATCHARTS.gV χ st m (↑As) a' b) ∧
                  ∃ (S : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                    (∀ a' ∈ As, ∑ a ∈ A, T A a' a * S a a' = 1) ∧
                      (∀ a' ∈ As, ∀ a'' ∈ As, a' ≠ a'' → ∑ a ∈ A, T A a' a * S a a'' = 0) ∧
                        (∀ a ∈ A, ∑ a' ∈ As, S a a' * T A a' a = 1) ∧
                          ∀ a ∈ A, ∀ a₁ ∈ A, a ≠ a₁ → ∑ a' ∈ As, S a a' * T A a' a₁ = 0) ∧
            ∃ (e : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (↥As → ℂ)),
              z₀ ∈ e.source ∧
                (∀ z ∈ e.source,
                    (∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), z ∈ FLATCHARTS.Stc χ st m A) ∧
                      ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                        z ∈ FLATCHARTS.Stc χ st m A → z₀ ∈ FLATCHARTS.Stc χ st m A) ∧
                  (∀ z ∈ e.source,
                      z ∈ FLATCHARTS.Stc χ st m As → ∀ (a' : ↥As), ↑e z a' = FLATCHARTS.QU χ st m As z ↑a') ∧
                    (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                        z₀ ∈ FLATCHARTS.Stc χ st m A →
                          ∀ z ∈ e.source,
                            z ∈ FLATCHARTS.Stc χ st m A →
                              ∀ (a' : ↥As), ↑e z a' = ∑ a ∈ A, ↑(T A (↑a') a) * FLATCHARTS.QU χ st m A z a) ∧
                      (∀ (z z' : (B →₀ ℝ) × (B →₀ ℝ)),
                          FLATCHARTS.psiV χ st m z = FLATCHARTS.psiV χ st m z' →
                            ∀ (a' : ↥As), (↑e z a').re = (↑e z' a').re) ∧
                        (∀ (z z' : (B →₀ ℝ) × (B →₀ ℝ)),
                            FLATCHARTS.phiV χ st m z = FLATCHARTS.phiV χ st m z' →
                              ∀ (a' : ↥As), (↑e z a').im = (↑e z' a').im) ∧
                          ∀ (Q' : (B →₀ ℝ) × (B →₀ ℝ) → ↥As → ℂ),
                            (∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
                                z ∈ FLATCHARTS.Stc χ st m As → ∀ (a' : ↥As), Q' z a' = FLATCHARTS.QU χ st m As z ↑a') →
                              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                                  z₀ ∈ FLATCHARTS.Stc χ st m A →
                                    ∃ (T' : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                                      ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
                                        z ∈ FLATCHARTS.Stc χ st m A →
                                          ∀ (a' : ↥As), Q' z a' = ∑ a ∈ A, ↑(T' (↑a') a) * FLATCHARTS.QU χ st m A z a) →
                                ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, Q' z = ↑e z
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`FLATCHARTS.QU`](#def-flatcharts-qu), [`FLATCHARTS.LK`](#def-flatcharts-lk), [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`FLATCHARTS.gV`](#def-flatcharts-gv), [`VIII11M.tau`](#def-viii11m-tau), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FLATCHARTS.phiV`](#def-flatcharts-phiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.Std`](#def-flatcharts-std).

<a id="def-flatcharts-unit-flatch4"></a>
**`FLATCHARTS.UNIT_FLATCH4`** (line 436). `FLAT4` at each point off the mirrors, for each finite irreducible Coxeter system, each two-colouring and each `m ≥ 2`.

```lean
def FLATCHARTS.UNIT_FLATCH4 : Prop :=
∀ {B W : Type} [inst : Fintype B] [DecidableEq B] [inst_2 : Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃! st : B → B,
            ∀ (i : B),
              ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                -F16.simpleRoot (st i)) ∧
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              (∃ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)), ¬FLATCHARTS.OnMir cs z₀) ∧
                (∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                    ↑A ∈ VIII11M.Fcs χ st m → (∀ a ∈ A, 0 < FLATCHARTS.psiV χ st m z₀ a) → ¬FLATCHARTS.OnMir cs z₀) ∧
                  ∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)), ¬FLATCHARTS.OnMir cs z₀ → FLATCHARTS.FLAT4 cs χ st m z₀
```

Uses: [`FLATCHARTS.FLAT4`](#def-flatcharts-flat4), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/FlatOfCoord.lean`

<a id="def-fanvm-rl"></a>
**`FANVM.Rl`** (line 182). `p` is the point of the star of `φ A` with the coordinates that `z` has at `A`.

```lean
def FANVM.Rl : {X E : Type} →
  [inst : LinearOrder X] →
    [inst_1 : AddCommGroup E] →
      [inst_2 : _root_.Module ℝ E] →
        {X' E' : Type} →
          [inst_3 : LinearOrder X'] →
            [inst_4 : AddCommGroup E'] →
              [inst_5 : _root_.Module ℝ E'] →
                FLATCHARTS.PM X E →
                  FLATCHARTS.PM X' E' → (Finset X → Finset X') → (X' → X) → Finset X → E → E' → Prop :=
fun {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] {X' E' : Type} [LinearOrder X'] [AddCommGroup E']
    [_root_.Module ℝ E'] (P : FLATCHARTS.PM X E) (P' : FLATCHARTS.PM X' E') (φ : Finset X → Finset X') (κ : X' → X)
    (A : Finset X) (z : E) (p : E') ↦
  (∃ (B' : Finset X'), P'.At p (φ A) B') ∧ ∀ x ∈ φ A, P'.psi p x = P.psi z (κ x) ∧ P'.im (φ A) p x = P.im A z (κ x)
```

Uses: [`FLATCHARTS.PM.im`](#def-flatcharts-pm-im), [`FLATCHARTS.PM.At`](#def-flatcharts-pm-at), [`FLATCHARTS.PM`](#def-flatcharts-pm).

<a id="def-fanvm-lnk"></a>
**`FANVM.lnk`** (line 551). The facet `A'_c` of the fan of `W_c`: the vertices whose image is in `A`.

```lean
def FANVM.lnk : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [inst_3 : Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {m : ℕ} →
                  2 ≤ m →
                    {i : B} →
                      {r : ℕ} →
                        {P : Fin r → Set B} →
                          {s' : (c : Fin r) → ↑(P c) → ↑(P c)} →
                            FUSSLINK.Comps M {i} P →
                              (∀ (c : Fin r) (j : ↑(P c)),
                                  ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
                                        (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
                                      (F16.simpleRoot j) =
                                    -F16.simpleRoot (s' c j)) →
                                B →
                                  ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                                    ((c : Fin r) → ℤ × ↑(P c) → ℝ) →
                                      W → (c : Fin r) → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Finset (TUBE.Vx ↑(P c)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {i : B} {r : ℕ} {P : Fin r → Set B}
    {s' : (c : Fin r) → ↑(P c) → ↑(P c)} (hP : FUSSLINK.Comps M {i} P)
    (hs :
      ∀ (c : Fin r) (j : ↑(P c)),
        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
            (F16.simpleRoot j) =
          -F16.simpleRoot (s' c j))
    (i_1 : B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (g : W) (c : Fin r)
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {v ∈ (FLATCHARTS.MP (FANVM.lnk._proof_2 hP c) (FUSSLINK.pchi χ (P c)) hm2 (hs c)).V | LINKM.ph cs i_1 κ τ g c v ∈ A}
```

Uses: [`FLATCHARTS.MP`](#def-flatcharts-mp), [`FLATCHARTS.PM.V`](#def-flatcharts-pm-v), [`LINKM.ph`](VERIFY-DEFINITIONS-2.md#def-linkm-ph), [`FLATCHARTS.cdec`](#def-flatcharts-cdec), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](#def-tube-vx), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-fanvm-pz"></a>
**`FANVM.pz`** (line 902). **THE POINT MAP** `p_c : {ψ_u > 0} → V'_c` of Lemma FANV.

```lean
def FANVM.pz : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [inst_3 : Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} →
                    2 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          {i : B} →
                            {r : ℕ} →
                              {P : Fin r → Set B} →
                                {s' : (c : Fin r) → ↑(P c) → ↑(P c)} →
                                  {κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B} →
                                    {τ : (c : Fin r) → ℤ × ↑(P c) → ℝ} →
                                      FUSSLINK.Comps M {i} P →
                                        (∀ (c : Fin r) (j : ↑(P c)),
                                            ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
                                                  (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
                                                (F16.simpleRoot j) =
                                              -F16.simpleRoot (s' c j)) →
                                          LINKM.FACETS cs χ st m i P s' κ τ →
                                            LINKM.WALLS cs χ st m i P s' κ τ →
                                              W → (c : Fin r) → (B →₀ ℝ) × (B →₀ ℝ) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    {i : B} {r : ℕ} {P : Fin r → Set B} {s' : (c : Fin r) → ↑(P c) → ↑(P c)} {κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B}
    {τ : (c : Fin r) → ℤ × ↑(P c) → ℝ} (hP : FUSSLINK.Comps M {i} P)
    (hs :
      ∀ (c : Fin r) (j : ↑(P c)),
        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
            (F16.simpleRoot j) =
          -F16.simpleRoot (s' c j))
    (hF : LINKM.FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) (g : W) (c : Fin r) ↦
  Classical.choose (FANVM.pz._proof_1 hM χ hm2 hst hP hs hF hW g c)
```

Uses: [`FLATCHARTS.MP`](#def-flatcharts-mp), [`LINKM.ph`](VERIFY-DEFINITIONS-2.md#def-linkm-ph), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FLATCHARTS.PM.At`](#def-flatcharts-pm-at), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`FANVM.Rl`](#def-fanvm-rl), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FANVM.lnk`](#def-fanvm-lnk), [`FLATCHARTS.PM`](#def-flatcharts-pm), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LINKM.WALLS`](VERIFY-DEFINITIONS-2.md#def-linkm-walls), [`LINKM.vt`](VERIFY-DEFINITIONS-2.md#def-linkm-vt), [`LINKM.FACETS`](VERIFY-DEFINITIONS-2.md#def-linkm-facets), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/FlipBEx.lean`

<a id="def-k1-flatcharts-mp"></a>
**`K1.FLATCHARTS.MP`** (line 597). The model of the linked pairs of the facets of `CPF^(m)(W)`.

```lean
def K1.FLATCHARTS.MP : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [Finite W] →
          {M : CoxeterMatrix B} →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} →
                    1 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          FLATCHARTS.PM (Set ((ℤ × B) × (B →₀ ℝ))) ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] [inst_2 : Group W] [inst_3 : Finite W]
    {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
    (hm2 : 1 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ↦
  { F := FLATCHARTS.Fs χ st m, n := Fintype.card B, lk := FLATCHARTS.LK χ st m, r1 := VIII11M.rv χ m false,
    r2 := VIII11M.rv χ m true, g := fun (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦ FLATCHARTS.gV χ st m ↑A,
    h := fun (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦ FLATCHARTS.hV χ st m ↑A, psi := FLATCHARTS.psiV χ st m,
    phi := FLATCHARTS.phiV χ st m,
    lkF := @K1.FLATCHARTS.MP._proof_4 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    cd := @K1.FLATCHARTS.MP._proof_5 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    self := @K1.FLATCHARTS.MP._proof_6 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    gs := @K1.FLATCHARTS.MP._proof_7 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    hs := @K1.FLATCHARTS.MP._proof_8 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    GH := @K1.FLATCHARTS.MP._proof_9 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    HG := @K1.FLATCHARTS.MP._proof_10 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    rg := fun {A B_1 : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (h : FLATCHARTS.LK χ st m A B_1) ↦
      K1.FLATCHARTS.gV_row hM χ hm2 hst h,
    rh := fun {A B_1 : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (h : FLATCHARTS.LK χ st m A B_1) ↦
      K1.FLATCHARTS.hV_row hM χ hm2 hst h,
    mono := fun {A B_1 : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} (h : FLATCHARTS.LK χ st m A B_1) ↦
      K1.FLATCHARTS.mono_eq hM χ hm2 hst h,
    flA := @K1.FLATCHARTS.MP._proof_11 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    flB := @K1.FLATCHARTS.MP._proof_12 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    cov := K1.FLATCHARTS.MP._proof_13 hM χ hm2 hst,
    uni := @K1.FLATCHARTS.MP._proof_14 B W inst inst_1 inst_2 inst_3 M cs hM χ m hm2 st hst,
    gal := K1.FLATCHARTS.MP._proof_15 hM χ hm2 hst }
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`VIII11M.rv`](VERIFY.md#def-viii11m-rv), [`FLATCHARTS.LK`](#def-flatcharts-lk), [`FLATCHARTS.hV`](#def-flatcharts-hv), [`FLATCHARTS.gV`](#def-flatcharts-gv), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FLATCHARTS.PM`](#def-flatcharts-pm), [`FLATCHARTS.phiV`](#def-flatcharts-phiv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.Fs`](#def-flatcharts-fs), [`FLATCHARTS.clo`](#def-flatcharts-clo), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/FrameSymm.lean`

<a id="def-extendm-fch"></a>
**`EXTENDM.FCh`** (line 638). `c` is a flat chart at `z₀`: on each star `St(A)` the coordinates of `c` and the `Q^A_a` are linear in each other, with real matrices.

```lean
structure EXTENDM.FCh {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ))
  (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) : Prop
number of parameters: 11
fields:
  EXTENDM.FCh.src : z₀ ∈ c.source
  EXTENDM.FCh.dn : ∃ (T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → B → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
      ∀ z ∈ c.source,
        ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z ∈ FLATCHARTS.Stc χ st m A → ∀ (i : B), ↑c z i = ∑ a ∈ A, ↑(T A i a) * FLATCHARTS.QU χ st m A z a
  EXTENDM.FCh.up : ∃ (S : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → B → ℝ),
      ∀ z ∈ c.source,
        ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z ∈ FLATCHARTS.Stc χ st m A → ∀ a ∈ A, FLATCHARTS.QU χ st m A z a = ∑ i : B, ↑(S A a i) * ↑c z i
constructor:
  EXTENDM.FCh.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {z₀ : (B →₀ ℝ) × (B →₀ ℝ)}
    {c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)} (src : z₀ ∈ c.source)
    (dn :
      ∃ (T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → B → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
        ∀ z ∈ c.source,
          ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            z ∈ FLATCHARTS.Stc χ st m A → ∀ (i : B), ↑c z i = ∑ a ∈ A, ↑(T A i a) * FLATCHARTS.QU χ st m A z a)
    (up :
      ∃ (S : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → B → ℝ),
        ∀ z ∈ c.source,
          ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            z ∈ FLATCHARTS.Stc χ st m A → ∀ a ∈ A, FLATCHARTS.QU χ st m A z a = ∑ i : B, ↑(S A a i) * ↑c z i) :
    EXTENDM.FCh χ st m z₀ c
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`FLATCHARTS.QU`](#def-flatcharts-qu), [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-extendm-aff"></a>
**`EXTENDM.Aff`** (line 736). A rule for a map `σ` of the fan at the points near `z₂`: in the charts of the stars `σ` is one of finitely many affine maps.

```lean
def EXTENDM.Aff : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → ((B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (σ : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)) (z₂ : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∃ (ι : Type) (_ : Finite ι) (A : ι → Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (A₁ : ι → Finset (Set ((ℤ × B) × (B →₀ ℝ))))
    (K : ι → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) (k : ι → Set ((ℤ × B) × (B →₀ ℝ)) → ℂ),
    ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₂,
      ∃ (p : ι),
        z ∈ FLATCHARTS.Stc χ st m (A p) ∧
          σ z ∈ FLATCHARTS.Stc χ st m (A₁ p) ∧
            ∀ a₁ ∈ A₁ p,
              FLATCHARTS.QU χ st m (A₁ p) (σ z) a₁ = ∑ a ∈ A p, K p a₁ a * FLATCHARTS.QU χ st m (A p) z a + k p a₁
```

Uses: [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`FLATCHARTS.QU`](#def-flatcharts-qu), [`FLATCHARTS.Stc`](#def-flatcharts-stc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-extendm-ka"></a>
**`EXTENDM.ka`** (line 957). `κ = (m h + 2)/2`.

```lean
def EXTENDM.ka : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  (↑m * ↑χ.order + 2) / 2
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/GoodFormRestrictS.lean`

<a id="def-reds-isstraight"></a>
**`REDS.IsStraight`** (line 36). The path `c` is a straight segment near its end `x`.

```lean
def REDS.IsStraight.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → (ℝ → E × E) → E × E → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ → E × E) (x : E × E) ↦
  ∃ (v : E × E), ∃ δ > 0, ∀ t ∈ Set.Icc (1 - δ) 1, c t = x + (1 - t) • v
```

<a id="def-reds-sig1s"></a>
**`REDS.SIG1S`** (line 39). A proposition; it is the text below.

```lean
def REDS.SIG1S.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [InnerProductSpace ℝ E] → {ι : Type u_2} → [Fintype ι] → Set E → (ι → E) → (ι → Bool) → ℕ → ℕ → Set (E × E) :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} [Fintype ι] (Φ : Set E) (a : ι → E)
    (χ : ι → Bool) (m h : ℕ) ↦
  {x : E × E |
    ∃ (c : ℝ → E × E),
      FOLDU.IsPath Φ a c x ∧
        REDS.IsStraight c x ∧
          ∀ (j : ι) (w : E → E),
            FOLDU.IsWallFlat Φ a m j w →
              ∀ (W : ℝ → E × E),
                FOLDU.IsFlatAlong Φ a m c W →
                  W 0 = (w (c 0).1, 0) →
                    ∃ (y : ℝ),
                      Filter.Tendsto
                        (fun (t : ℝ) ↦
                          (if χ j = true then Complex.I ^ m else 1) * (FOLDU.cdot (c t) (W t) / (1 + ↑m * ↑h / 2)))
                        (nhdsWithin 1 (Set.Iio 1)) (nhds ↑y)}
```

Uses: [`FOLDU.IsPath`](#def-foldu-ispath), [`FOLDU.cdot`](#def-foldu-cdot), [`REDS.IsStraight`](#def-reds-isstraight), [`FOLDU.IsWallFlat`](#def-foldu-iswallflat), [`FOLDU.IsFlatAlong`](#def-foldu-isflatalong).

### File `Library/MilnorTools/HasHeightOfA.lean`

<a id="def-anpos-oma"></a>
**`ANPOS.OmA`** (line 311). The connection form of type `A` in coordinates.

```lean
def ANPOS.OmA : {n : ℕ} → ℕ → (Fin n → ℂ) → (Fin n → ℂ) → (Fin n → ℂ) → Fin n → ℂ :=
fun {n : ℕ} (m : ℕ) (z ξ W : Fin n → ℂ) (k : Fin n) ↦
  ∑ j : Fin n, if j = k then 0 else ↑m / 2 * ((ξ k - ξ j) / (z k - z j) * (W k - W j))
```

<a id="def-anpos-isfla"></a>
**`ANPOS.IsFlA`** (line 1152). A field with `dΦ = σ OmA Φ` on `U`.

```lean
def ANPOS.IsFlA : {n : ℕ} → ℂ → ℕ → (DNPOS.CV n → DNPOS.CV n) → Set (DNPOS.CV n) → Prop :=
fun {n : ℕ} (σ : ℂ) (m : ℕ) (Φ : DNPOS.CV n → DNPOS.CV n) (U : Set (DNPOS.CV n)) ↦
  ∀ z ∈ U,
    ∀ (k : Fin n),
      ∃ (D : DNPOS.CV n →L[ℂ] ℂ),
        HasFDerivAt (fun (z : DNPOS.CV n) ↦ Φ z k) D z ∧ ∀ (ξ : DNPOS.CV n), D ξ = σ * ANPOS.OmA m z ξ (Φ z) k
```

Uses: [`DNPOS.CV`](#def-dnpos-cv), [`ANPOS.OmA`](#def-anpos-oma).

<a id="def-anpos-rega"></a>
**`ANPOS.RegA`** (line 1156). The source file has no comment on this definition; its meaning is the text below.

```lean
def ANPOS.RegA : (n : ℕ) → Set (DNPOS.CV n) :=
fun (n : ℕ) ↦ {z : DNPOS.CV n | ∀ (j k : Fin n), j ≠ k → z k - z j ≠ 0}
```

Uses: [`DNPOS.CV`](#def-dnpos-cv).

<a id="def-anpos-sua"></a>
**`ANPOS.suA`** (line 3556). The coordinate sum.

```lean
def ANPOS.suA : (r : ℕ) → DNPOS.ED (r + 1) →ₗ[ℝ] ℝ :=
fun (r : ℕ) ↦
  { toFun := fun (x : DNPOS.ED (r + 1)) ↦ ∑ k : Fin (r + 1), x.ofLp k, map_add' := ANPOS.suA._proof_1 r,
    map_smul' := ANPOS.suA._proof_2 r }
```

Uses: [`DNPOS.ED`](#def-dnpos-ed).

<a id="def-anpos-ua"></a>
**`ANPOS.UA`** (line 3562). The space of type `A_r`.

```lean
@[reducible] def ANPOS.UA : (r : ℕ) → Submodule ℝ (DNPOS.ED (r + 1)) :=
fun (r : ℕ) ↦ (ANPOS.suA r).ker
```

Uses: [`ANPOS.suA`](#def-anpos-sua), [`DNPOS.ED`](#def-dnpos-ed).

<a id="def-anpos-ra"></a>
**`ANPOS.rA`** (line 3571). The vector `e_p - e_q`.

```lean
def ANPOS.rA : {r : ℕ} → Fin (r + 1) → Fin (r + 1) → ↥(ANPOS.UA r) :=
fun {r : ℕ} (p q : Fin (r + 1)) ↦ ⟨DNPOS.ev (r + 1) p - DNPOS.ev (r + 1) q, ANPOS.rA._proof_1 p q⟩
```

Uses: [`ANPOS.UA`](#def-anpos-ua), [`DNPOS.ev`](#def-dnpos-ev), [`DNPOS.ED`](#def-dnpos-ed).

<a id="def-anpos-aa"></a>
**`ANPOS.aA`** (line 3580). The simple roots.

```lean
def ANPOS.aA : {r : ℕ} → Fin r → ↥(ANPOS.UA r) :=
fun {r : ℕ} (i : Fin r) ↦ ANPOS.rA i.castSucc i.succ
```

Uses: [`ANPOS.rA`](#def-anpos-ra), [`ANPOS.UA`](#def-anpos-ua), [`DNPOS.ED`](#def-dnpos-ed).

<a id="def-anpos-pha"></a>
**`ANPOS.PhA`** (line 3628). The roots.

```lean
def ANPOS.PhA : (r : ℕ) → Set ↥(ANPOS.UA r) :=
fun (r : ℕ) ↦ THMRED.latticeRoots ANPOS.aA
```

Uses: [`THMRED.latticeRoots`](#def-thmred-latticeroots), [`ANPOS.UA`](#def-anpos-ua), [`ANPOS.aA`](#def-anpos-aa), [`DNPOS.ED`](#def-dnpos-ed).

<a id="def-anpos-ca"></a>
**`ANPOS.cA`** (line 3765). The complex coordinates of a pair.

```lean
def ANPOS.cA : (r : ℕ) → ↥(ANPOS.UA r) × ↥(ANPOS.UA r) →L[ℝ] DNPOS.CV (r + 1) :=
fun (r : ℕ) ↦
  LinearMap.toContinuousLinearMap
    { toFun := fun (z : ↥(ANPOS.UA r) × ↥(ANPOS.UA r)) (k : Fin (r + 1)) ↦ { re := (↑z.1).ofLp k, im := (↑z.2).ofLp k },
      map_add' := ANPOS.cA._proof_11 r, map_smul' := ANPOS.cA._proof_12 r }
```

Uses: [`ANPOS.UA`](#def-anpos-ua), [`DNPOS.CV`](#def-dnpos-cv), [`DNPOS.ED`](#def-dnpos-ed).

### File `Library/MilnorTools/HeqOfHomotopic.lean`

<a id="def-n3rec-fxm"></a>
**`N3REC.fxm`** (line 696). A map of spaces with action on the fixed sets of a subgroup.

```lean
def N3REC.fxm : {G X Y : Type} →
  [inst : Group G] →
    [inst_1 : TopologicalSpace X] →
      [inst_2 : TopologicalSpace Y] →
        [inst_3 : MulAction G X] →
          [inst_4 : MulAction G Y] →
            (f : C(X, Y)) →
              (∀ (g : G) (x : X), f (g • x) = g • f x) → (H : Subgroup G) → C(↑(N3REC.Fx H X), ↑(N3REC.Fx H Y)) :=
fun {G X Y : Type} [Group G] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : C(X, Y))
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (H : Subgroup G) ↦
  { toFun := fun (x : ↑(N3REC.Fx H X)) ↦ ⟨f ↑x, N3REC.fxm._proof_1 f hf H x⟩,
    continuous_toFun := N3REC.fxm._proof_3 f hf H }
```

Uses: [`N3REC.Fx`](VERIFY.md#def-n3rec-fx).

<a id="def-n3rec-he"></a>
**`N3REC.HE`** (line 1003). `f` restricts to a homotopy equivalence `A → B`.

```lean
def N3REC.HE : {X Y : Type} → [TopologicalSpace X] → [TopologicalSpace Y] → (X → Y) → Set X → Set Y → Prop :=
fun {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (A : Set X) (B : Set Y) ↦
  ∃ (e : ContinuousMap.HomotopyEquiv ↑A ↑B), ∀ (x : ↑A), ↑(e.toFun x) = f ↑x
```

<a id="def-n3rec-nm"></a>
**`N3REC.Nm`** (line 1710). The normalizer.

```lean
@[reducible] def N3REC.Nm : {G : Type} → [inst : Group G] → Subgroup G → Subgroup G :=
fun {G : Type} [Group G] (H : Subgroup G) ↦ Subgroup.normalizer ↑H
```

<a id="def-n3rec-nq"></a>
**`N3REC.Nq`** (line 1713). The group `N(H)/H`.

```lean
@[reducible] def N3REC.Nq : {G : Type} → [inst : Group G] → Subgroup G → Type :=
fun {G : Type} [Group G] (H : Subgroup G) ↦ ↥(N3REC.Nm H) ⧸ H.subgroupOf (N3REC.Nm H)
```

Uses: [`N3REC.Nm`](#def-n3rec-nm).

<a id="def-n3rec-nact"></a>
**`N3REC.nAct`** (line 1716). The action of the normalizer on the fixed points.

```lean
@[reducible] def N3REC.nAct : {G : Type} →
  [inst : Group G] →
    (H : Subgroup G) → (α : Type) → [inst_1 : MulAction G α] → MulAction ↥(N3REC.Nm H) ↑(N3REC.Fx H α) :=
fun {G : Type} [Group G] (H : Subgroup G) (α : Type) [MulAction G α] ↦
  { smul := fun (n : ↥(N3REC.Nm H)) (x : ↑(N3REC.Fx H α)) ↦ ⟨↑n • ↑x, N3REC.nAct._proof_2 H α n x⟩,
    mul_smul := N3REC.nAct._proof_3 H α, one_smul := N3REC.nAct._proof_4 H α }
```

Uses: [`N3REC.Nm`](#def-n3rec-nm), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx).

<a id="def-n3rec-qact"></a>
**`N3REC.qAct`** (line 1724). The action of `N(H)/H` on the fixed points.

```lean
@[reducible] def N3REC.qAct : {G : Type} →
  [inst : Group G] →
    (H : Subgroup G) → (α : Type) → [inst_1 : MulAction G α] → MulAction (N3REC.Nq H) ↑(N3REC.Fx H α) :=
fun {G : Type} [Group G] (H : Subgroup G) (α : Type) [MulAction G α] ↦
  MulAction.compHom (↑(N3REC.Fx H α))
    (QuotientGroup.lift (H.subgroupOf (N3REC.Nm H)) (MulAction.toPermHom ↥(N3REC.Nm H) ↑(N3REC.Fx H α))
      (N3REC.qAct._proof_1 H α))
```

Uses: [`N3REC.Nm`](#def-n3rec-nm), [`N3REC.nAct`](#def-n3rec-nact), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3REC.Nq`](#def-n3rec-nq).

<a id="def-n3rec-instmulactionnqelemfx"></a>
**`N3REC.instMulActionNqElemFx`** (line 1729). An instance: `MulAction (N3REC.Nq H) ↑(N3REC.Fx H α)`.

```lean
@[instance_reducible] def N3REC.instMulActionNqElemFx : {G : Type} →
  [inst : Group G] →
    (H : Subgroup G) → (α : Type) → [inst_1 : MulAction G α] → MulAction (N3REC.Nq H) ↑(N3REC.Fx H α) :=
fun {G : Type} [Group G] (H : Subgroup G) (α : Type) [MulAction G α] ↦ N3REC.qAct H α
```

Uses: [`N3REC.qAct`](#def-n3rec-qact), [`N3REC.Nm`](#def-n3rec-nm), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3REC.Nq`](#def-n3rec-nq).

<a id="def-n3rec-oact"></a>
**`N3REC.OAct`** (line 3462). `G` acts on the complex `K` and keeps the order of the vertices of each face.

```lean
class N3REC.OAct (G : Type) {Q : Type} [Group G] [LinearOrder Q] [MulAction G Q] (K : AbstractSimplicialComplex Q) :
  Prop
number of parameters: 6
fields:
  N3REC.OAct.img : ∀ (g : G), ∀ s ∈ K, Finset.image (fun (x : Q) ↦ g • x) s ∈ K
  N3REC.OAct.mono : ∀ (g : G), ∀ s ∈ K, StrictMonoOn (fun (x : Q) ↦ g • x) ↑s
constructor:
  N3REC.OAct.mk {G Q : Type} [Group G] [LinearOrder Q] [MulAction G Q] {K : AbstractSimplicialComplex Q}
    (img : ∀ (g : G), ∀ s ∈ K, Finset.image (fun (x : Q) ↦ g • x) s ∈ K)
    (mono : ∀ (g : G), ∀ s ∈ K, StrictMonoOn (fun (x : Q) ↦ g • x) ↑s) : N3REC.OAct G K
```

<a id="def-n3rec-gmap"></a>
**`N3REC.gmap`** (line 3469). The source file has no comment on this definition; its meaning is the text below.

```lean
def N3REC.gmap : {G Q : Type} →
  [inst : Group G] →
    [inst_1 : LinearOrder Q] →
      [inst_2 : MulAction G Q] →
        (K : AbstractSimplicialComplex Q) → [N3REC.OAct G K] → G → C(K.Realization, K.Realization) :=
fun {G Q : Type} [Group G] [LinearOrder Q] [MulAction G Q] (K : AbstractSimplicialComplex Q) [N3REC.OAct G K] (g : G) ↦
  { toFun := fun (x : Q) ↦ g • x,
      map_face' := fun (s : Finset Q) (hs : s ∈ K.toPreAbstractSimplicialComplex) ↦
        N3REC.OAct.img g s hs }.realizationMap
```

Uses: [`PreAbstractSimplicialComplex.SimplicialMap.realizationMap`](VERIFY-DEFINITIONS-2.md#def-preabstractsimplicialcomplex-simplicialmap-realizationmap), [`N3REC.OAct`](#def-n3rec-oact), [`AbstractSimplicialComplex.Realization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-realization), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`PreAbstractSimplicialComplex.SimplicialMap`](VERIFY-DEFINITIONS-2.md#def-preabstractsimplicialcomplex-simplicialmap).

<a id="def-n3rec-racto"></a>
**`N3REC.ractO`** (line 3475). An instance: `MulAction G K.Realization`.

```lean
@[instance_reducible] def N3REC.ractO : {G Q : Type} →
  [inst : Group G] →
    [inst_1 : LinearOrder Q] →
      [inst_2 : MulAction G Q] → (K : AbstractSimplicialComplex Q) → [N3REC.OAct G K] → MulAction G K.Realization :=
fun {G Q : Type} [Group G] [LinearOrder Q] [MulAction G Q] (K : AbstractSimplicialComplex Q) [N3REC.OAct G K] ↦
  { smul := fun (g : G) (x : K.Realization) ↦ (N3REC.gmap K g) x, mul_smul := N3REC.ractO._proof_1 K,
    one_smul := N3REC.ractO._proof_2 K }
```

Uses: [`AbstractSimplicialComplex.Realization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-realization), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3REC.OAct`](#def-n3rec-oact), [`N3REC.gmap`](#def-n3rec-gmap).

<a id="def-n3rec-fc"></a>
**`N3REC.Fc`** (line 3591). The nonempty faces of `K`.

```lean
structure N3REC.Fc {V : Type} (K : Finset (Finset V)) : Type
number of parameters: 2
fields:
  N3REC.Fc.s : Finset V
  N3REC.Fc.mem : self.s ∈ K
  N3REC.Fc.ne : self.s.Nonempty
constructor:
  N3REC.Fc.mk {V : Type} {K : Finset (Finset V)} (s : Finset V) (mem : s ∈ K) (ne : s.Nonempty) : N3REC.Fc K
```

<a id="def-n3rec-instfintypefc"></a>
**`N3REC.instFintypeFc`** (line 3603). An instance: `Fintype (N3REC.Fc K)`.

```lean
@[instance_reducible] def N3REC.instFintypeFc : {V : Type} →
  [Fintype V] → [DecidableEq V] → {K : Finset (Finset V)} → Fintype (N3REC.Fc K) :=
fun {V : Type} [Fintype V] [DecidableEq V] {K : Finset (Finset V)} ↦ Fintype.ofFinite (N3REC.Fc K)
```

Uses: [`N3REC.Fc`](#def-n3rec-fc).

<a id="def-n3rec-fc-enc"></a>
**`N3REC.Fc.enc`** (line 3605). The source file has no comment on this definition; its meaning is the text below.

```lean
def N3REC.Fc.enc : {V : Type} →
  [Fintype V] → [DecidableEq V] → (K : Finset (Finset V)) → N3REC.Fc K ≃ Fin (Nat.card (N3REC.Fc K)) :=
fun {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) ↦ Finite.equivFin (N3REC.Fc K)
```

Uses: [`N3REC.Fc`](#def-n3rec-fc).

<a id="def-n3rec-instlinearorderfc"></a>
**`N3REC.instLinearOrderFc`** (line 3607). A linear order of the faces that refines the number of vertices.

```lean
@[instance_reducible] def N3REC.instLinearOrderFc : {V : Type} →
  [Fintype V] → [DecidableEq V] → {K : Finset (Finset V)} → LinearOrder (N3REC.Fc K) :=
fun {V : Type} [Fintype V] [DecidableEq V] {K : Finset (Finset V)} ↦
  LinearOrder.lift' (fun (q : N3REC.Fc K) ↦ toLex (q.s.card, (N3REC.Fc.enc K) q)) N3REC.instLinearOrderFc._proof_1
```

Uses: [`N3REC.Fc`](#def-n3rec-fc), [`N3REC.Fc.enc`](#def-n3rec-fc-enc).

<a id="def-n3rec-instmulactionfcofginv"></a>
**`N3REC.instMulActionFcOfGInv`** (line 3612). An instance: `MulAction G (N3REC.Fc K)`.

```lean
@[instance_reducible] def N3REC.instMulActionFcOfGInv : {G V : Type} →
  [inst : Group G] →
    [inst_1 : DecidableEq V] →
      [inst_2 : MulAction G V] → {K : Finset (Finset V)} → [N3REC.GInv G K] → MulAction G (N3REC.Fc K) :=
fun {G V : Type} [Group G] [DecidableEq V] [MulAction G V] {K : Finset (Finset V)} [N3REC.GInv G K] ↦
  {
    smul := fun (g : G) (q : N3REC.Fc K) ↦
      { s := Finset.image (fun (x : V) ↦ g • x) q.s, mem := N3REC.instMulActionFcOfGInv._proof_1 g q,
        ne := N3REC.instMulActionFcOfGInv._proof_2 g q },
    mul_smul := N3REC.instMulActionFcOfGInv._proof_3, one_smul := N3REC.instMulActionFcOfGInv._proof_4 }
```

Uses: [`N3REC.Fc`](#def-n3rec-fc), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv).

<a id="def-n3rec-isch"></a>
**`N3REC.IsCh`** (line 3624). A chain of faces.

```lean
def N3REC.IsCh : {V : Type} → {K : Finset (Finset V)} → Finset (N3REC.Fc K) → Prop :=
fun {V : Type} {K : Finset (Finset V)} (c : Finset (N3REC.Fc K)) ↦ ∀ a ∈ c, ∀ b ∈ c, a.s ⊆ b.s ∨ b.s ⊆ a.s
```

Uses: [`N3REC.Fc`](#def-n3rec-fc).

<a id="def-n3rec-chc"></a>
**`N3REC.ChC`** (line 3642). The complex of the chains of nonempty faces.

```lean
def N3REC.ChC : {V : Type} →
  [Fintype V] → [DecidableEq V] → (K : Finset (Finset V)) → AbstractSimplicialComplex (N3REC.Fc K) :=
fun {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) ↦
  { faces := {c : Finset (N3REC.Fc K) | c.Nonempty ∧ N3REC.IsCh c}, isRelLowerSet_faces := N3REC.ChC._proof_1 K,
    singleton_mem := N3REC.ChC._proof_2 K }
```

Uses: [`N3REC.Fc`](#def-n3rec-fc), [`N3REC.IsCh`](#def-n3rec-isch).

<a id="def-n3rec-chk"></a>
**`N3REC.chK`** (line 3656). The source file has no comment on this definition; its meaning is the text below.

```lean
def N3REC.chK : {V : Type} → [Fintype V] → [DecidableEq V] → (K : Finset (Finset V)) → Finset (Finset (N3REC.Fc K)) :=
fun {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) ↦ Finset.filter N3REC.IsCh Finset.univ
```

Uses: [`N3REC.Fc`](#def-n3rec-fc), [`N3REC.IsCh`](#def-n3rec-isch), [`N3REC.instFintypeFc`](#def-n3rec-instfintypefc).

<a id="def-n3rec-sdf"></a>
**`N3REC.sdF`** (line 3684). The linear map of the subdivision onto the complex.

```lean
def N3REC.sdF : {V : Type} → [Fintype V] → [DecidableEq V] → {K : Finset (Finset V)} → (N3REC.Fc K → ℝ) → V → ℝ :=
fun {V : Type} [Fintype V] [DecidableEq V] {K : Finset (Finset V)} (y : N3REC.Fc K → ℝ) (v : V) ↦
  ∑ q : N3REC.Fc K, y q * if v ∈ q.s then (↑q.s.card)⁻¹ else 0
```

Uses: [`N3REC.Fc`](#def-n3rec-fc), [`N3REC.instFintypeFc`](#def-n3rec-instfintypefc).

<a id="def-n3rec-sd"></a>
**`N3REC.sd`** (line 3704). The source file has no comment on this definition; its meaning is the text below.

```lean
def N3REC.sd : {V : Type} →
  [inst : Fintype V] →
    [inst_1 : DecidableEq V] → (K : Finset (Finset V)) → C(HXP3T95HT.R (N3REC.chK K), HXP3T95HT.R K) :=
fun {V : Type} [Fintype V] [DecidableEq V] (K : Finset (Finset V)) ↦
  { toFun := fun (y : HXP3T95HT.R (N3REC.chK K)) ↦ ⟨N3REC.sdF ↑y, N3REC.sd._proof_1 K y⟩,
    continuous_toFun := N3REC.sd._proof_2 K }
```

Uses: [`N3REC.sdF`](#def-n3rec-sdf), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.Fc`](#def-n3rec-fc), [`N3REC.chK`](#def-n3rec-chk), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r).

### File `Library/MilnorTools/HopfGeTwo.lean`

<a id="def-milrot-rt"></a>
**`MILROT.rt`** (line 996). **the retraction**: `∑ ψ_a ρ_1(a) + ∑ φ_b ρ_2(b) ↦ ∑ ψ_a ρ_1(a)`.

```lean
def MILROT.rt : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∑ a ∈ (FLATCHARTS.Fs χ st m).biUnion id, FLATCHARTS.psiV χ st m z a • VIII11M.rv χ m false a
```

Uses: [`FLATCHARTS.cdec`](#def-flatcharts-cdec), [`VIII11M.rv`](VERIFY.md#def-viii11m-rv), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.Fs`](#def-flatcharts-fs).

<a id="def-milrot-kap"></a>
**`MILROT.kap`** (line 1436). The real linear coordinates `V × V = V_ℂ`.

```lean
def MILROT.kap : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  LinearEquiv.ofBijective
    { toFun := fun (v : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) v),
      map_add' := MILROT.kap._proof_1 cs, map_smul' := fun (r : ℝ) (x : (B →₀ ℝ) × (B →₀ ℝ)) ↦ EXTENDM.vc_smul r x }
    (MILROT.kap._proof_2 cs)
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY.md#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](VERIFY.md#def-clchart-tovc), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY.md#def-clchart-instmodulerealvc).

<a id="def-milrot-ps"></a>
**`MILROT.Ps`** (line 1454). The period map in complex coordinates.

```lean
def MILROT.Ps : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → CLCHART.VC cs ≃ₜ CLCHART.VC cs → (B → ℂ) ≃ₜ (B → ℂ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  (CLFOLDOPP.vcH cs).symm.trans (Φ'.trans (CLFOLDOPP.vcH cs))
```

Uses: [`CLFOLDOPP.vcH`](#def-clfoldopp-vch), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc).

<a id="def-milrot-rc"></a>
**`MILROT.rc`** (line 3147). The vector of a vertex in complex coordinates.

```lean
def MILROT.rc : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → {m : ℕ} → FUSS.FussVtx B → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (v : FUSS.FussVtx B) ↦
  (MILROT.kap cs) (FUSSRAY.ray χ m false v)
```

Uses: [`MILROT.kap`](#def-milrot-kap), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`FUSSRAY.ray`](VERIFY.md#def-fussray-ray).

### File `Library/MilnorTools/InnerNonnegOfPos.lean`

<a id="def-foldu-posroots"></a>
**`FOLDU.posRoots`** (line 64). The positive roots for the simple system `a`.

```lean
def FOLDU.posRoots.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → {ι : Type u_2} → [Fintype ι] → Set E → (ι → E) → Set E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} [Fintype ι] (Φ : Set E) (a : ι → E) ↦
  {b : E | b ∈ Φ ∧ ∃ (n : ι → ℝ), b = ∑ i : ι, n i • a i ∧ ∀ (i : ι), 0 ≤ n i}
```

<a id="def-foldu-chamber"></a>
**`FOLDU.chamber`** (line 68). The open chamber of the simple system `a`.

```lean
def FOLDU.chamber.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → {ι : Type u_2} → (ι → E) → Set E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} (a : ι → E) ↦
  {x : E | ∀ (i : ι), 0 < inner ℝ (a i) x}
```

<a id="def-foldu-isorder"></a>
**`FOLDU.IsOrder`** (line 75). `l` lists each element of `ι` exactly once.

```lean
def FOLDU.IsOrder.{u_2} : {ι : Type u_2} → List ι → Prop :=
fun {ι : Type u_2} (l : List ι) ↦ l.Nodup ∧ ∀ (i : ι), i ∈ l
```

<a id="def-foldu-coxelt"></a>
**`FOLDU.coxElt`** (line 78). The product of the simple reflections in the order `l` (a Coxeter element if `l` is an order of all nodes).

```lean
def FOLDU.coxElt.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → {ι : Type u_2} → (ι → E) → List ι → E ≃ₗᵢ[ℝ] E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} (a : ι → E) (l : List ι) ↦
  (List.map (fun (i : ι) ↦ FOLDU.refl (a i)) l).prod
```

Uses: [`FOLDU.refl`](VERIFY.md#def-foldu-refl).

<a id="def-foldu-iscoxeternumber"></a>
**`FOLDU.IsCoxeterNumber`** (line 82). `h` is the Coxeter number: each Coxeter element (each order of the simple reflections) has order `h`.

```lean
def FOLDU.IsCoxeterNumber.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → {ι : Type u_2} → (ι → E) → ℕ → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} (a : ι → E) (h : ℕ) ↦
  ∀ (l : List ι), FOLDU.IsOrder l → orderOf (FOLDU.coxElt a l) = h
```

Uses: [`FOLDU.IsOrder`](#def-foldu-isorder), [`FOLDU.coxElt`](#def-foldu-coxelt).

<a id="def-foldu-blockvec"></a>
**`FOLDU.blockVec`** (line 581). `be_l`: the weighted sum of the simple roots of the block `l`.

```lean
def FOLDU.blockVec.{u_1, u_2, u_3} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [InnerProductSpace ℝ E] →
      {ι : Type u_2} → {κ : Type u_3} → [Fintype ι] → [DecidableEq κ] → (ι → E) → (ι → κ) → (ι → ℝ) → κ → E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} {κ : Type u_3} [Fintype ι]
    [DecidableEq κ] (a : ι → E) (π : ι → κ) (d : ι → ℝ) (l : κ) ↦
  ∑ i : ι with π i = l, d i • a i
```

<a id="def-foldu-foldspace"></a>
**`FOLDU.foldSpace`** (line 584). `U`: the span of the vectors `be_l`.

```lean
@[reducible] def FOLDU.foldSpace.{u_1, u_2, u_3} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℝ E] →
      {ι : Type u_2} → {κ : Type u_3} → [Fintype ι] → [DecidableEq κ] → (ι → E) → (ι → κ) → (ι → ℝ) → Submodule ℝ E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} {κ : Type u_3} [Fintype ι]
    [DecidableEq κ] (a : ι → E) (π : ι → κ) (d : ι → ℝ) ↦
  Submodule.span ℝ (Set.range (FOLDU.blockVec a π d))
```

Uses: [`FOLDU.blockVec`](#def-foldu-blockvec).

<a id="def-foldu-foldsimple"></a>
**`FOLDU.foldSimple`** (line 588). `be_l` as a vector of `U`, scaled to `⟪r, r⟫ = 2`: the simple roots of `W`.

```lean
def FOLDU.foldSimple.{u_1, u_2, u_3} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℝ E] →
      {ι : Type u_2} →
        {κ : Type u_3} →
          [inst_2 : Fintype ι] →
            [inst_3 : DecidableEq κ] → (a : ι → E) → (π : ι → κ) → (d : ι → ℝ) → κ → ↥(FOLDU.foldSpace a π d) :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} {κ : Type u_3} [Fintype ι]
    [DecidableEq κ] (a : ι → E) (π : ι → κ) (d : ι → ℝ) (l : κ) ↦
  (√2 / ‖FOLDU.blockVec a π d l‖) • ⟨FOLDU.blockVec a π d l, FOLDU.foldSimple._proof_3 a π d l⟩
```

Uses: [`FOLDU.blockVec`](#def-foldu-blockvec), [`FOLDU.foldSpace`](#def-foldu-foldspace).

<a id="def-foldu-foldroots"></a>
**`FOLDU.foldRoots`** (line 592). The root system of `W`: the vectors `r` of `U` with `⟪r, r⟫ = 2` whose reflection is in the group that the reflections in the `be_l` generate.

```lean
def FOLDU.foldRoots.{u_1, u_2, u_3} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℝ E] →
      {ι : Type u_2} →
        {κ : Type u_3} →
          [inst_2 : Fintype ι] →
            [inst_3 : DecidableEq κ] → (a : ι → E) → (π : ι → κ) → (d : ι → ℝ) → Set ↥(FOLDU.foldSpace a π d) :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} {κ : Type u_3} [Fintype ι]
    [DecidableEq κ] (a : ι → E) (π : ι → κ) (d : ι → ℝ) ↦
  {r : ↥(FOLDU.foldSpace a π d) |
    inner ℝ r r = 2 ∧ FOLDU.refl r ∈ Subgroup.closure (Set.range fun (l : κ) ↦ FOLDU.refl (FOLDU.foldSimple a π d l))}
```

Uses: [`FOLDU.refl`](VERIFY.md#def-foldu-refl), [`FOLDU.foldSpace`](#def-foldu-foldspace), [`FOLDU.foldSimple`](#def-foldu-foldsimple).

<a id="def-foldu-blocklist"></a>
**`FOLDU.blockList`** (line 835). The nodes of the block `j`, as a list.

```lean
def FOLDU.blockList.{u_2, u_3} : {ι : Type u_2} →
  {κ : Type u_3} → [Fintype ι] → [DecidableEq κ] → (ι → κ) → κ → List ι :=
fun {ι : Type u_2} {κ : Type u_3} [Fintype ι] [DecidableEq κ] (π : ι → κ) (j : κ) ↦ {i : ι | π i = j}.toList
```

### File `Library/MilnorTools/InnerSmulSmul.lean`

<a id="def-n3ratl-eh"></a>
**`N3RATL.EH`** (line 3234). The fixed space.

```lean
def N3RATL.EH : (E : Type) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] →
      {G : Type} →
        [inst_2 : Group G] → [inst_3 : DistribMulAction G E] → [N3RATL.UA G E] → Subgroup G → Submodule ℂ E :=
fun (E : Type) [inst : NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [inst_2 : Group G]
    [inst_3 : DistribMulAction G E] [N3RATL.UA G E] (H : Subgroup G) ↦
  { carrier := N3REC.Fx H E, add_mem' := @N3RATL.EH._proof_1 E inst G inst_2 inst_3 H,
    zero_mem' := N3RATL.EH._proof_2 E H, smul_mem' := N3RATL.EH._proof_3 E H }
```

Uses: [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua).

<a id="def-n3ratl-ef"></a>
**`N3RATL.eF`** (line 3245). A fixed point of the space as a point of the fixed set.

```lean
def N3RATL.eF : {E : Type} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] →
      {G : Type} →
        [inst_2 : Group G] →
          [inst_3 : DistribMulAction G E] →
            [inst_4 : N3RATL.UA G E] → (H : Subgroup G) → ↥(N3RATL.EH E H) → ↑(N3REC.Fx H E) :=
fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) (x : ↥(N3RATL.EH E H)) ↦
  ⟨↑x, N3RATL.eF._proof_1 H x⟩
```

Uses: [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.EH`](#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua).

<a id="def-n3ratl-ehact"></a>
**`N3RATL.ehAct`** (line 3248). An instance: `MulAction (N3REC.Nq H) ↥(N3RATL.EH E H)`.

```lean
@[instance_reducible] def N3RATL.ehAct : {E : Type} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] →
      {G : Type} →
        [inst_2 : Group G] →
          [inst_3 : DistribMulAction G E] →
            [inst_4 : N3RATL.UA G E] → (H : Subgroup G) → MulAction (N3REC.Nq H) ↥(N3RATL.EH E H) :=
fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) ↦
  { smul := fun (q : N3REC.Nq H) (x : ↥(N3RATL.EH E H)) ↦ ⟨↑(q • N3RATL.eF H x), N3RATL.ehAct._proof_1 H q x⟩,
    mul_smul := N3RATL.ehAct._proof_2 H, one_smul := N3RATL.ehAct._proof_3 H }
```

Uses: [`N3REC.instMulActionNqElemFx`](#def-n3rec-instmulactionnqelemfx), [`N3REC.Nm`](#def-n3rec-nm), [`N3RATL.eF`](#def-n3ratl-ef), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.EH`](#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3REC.Nq`](#def-n3rec-nq).

<a id="def-n3ratl-ehdist"></a>
**`N3RATL.ehDist`** (line 3253). An instance: `DistribMulAction (N3REC.Nq H) ↥(N3RATL.EH E H)`.

```lean
@[instance_reducible] def N3RATL.ehDist : {E : Type} →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] →
      {G : Type} →
        [inst_2 : Group G] →
          [inst_3 : DistribMulAction G E] →
            [inst_4 : N3RATL.UA G E] → (H : Subgroup G) → DistribMulAction (N3REC.Nq H) ↥(N3RATL.EH E H) :=
fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) ↦
  { toMulAction := N3RATL.ehAct H, smul_zero := N3RATL.ehDist._proof_2 H, smul_add := N3RATL.ehDist._proof_3 H }
```

Uses: [`N3REC.Nm`](#def-n3rec-nm), [`N3RATL.EH`](#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3RATL.ehAct`](#def-n3ratl-ehact), [`N3REC.Nq`](#def-n3rec-nq).

### File `Library/MilnorTools/InvOfInj.lean`

<a id="def-nform-isproj"></a>
**`NFORM.IsProj`** (line 76). `π` is the orthogonal projection of `V_ℂ` onto the span `V_K` of the simple roots of `K`, written in the basis of these roots: `(α_i, π z) = (α_i, z)` for `i ∈ K`.

```lean
def NFORM.IsProj : {B : Type} → [Fintype B] → CoxeterMatrix B → (K : Set B) → ((B → ℂ) →L[ℂ] ↑K → ℂ) → Prop :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (K : Set B) (π : (B → ℂ) →L[ℂ] ↑K → ℂ) ↦
  ∀ (i : ↑K) (z : B → ℂ),
    (CLFOLDOPP.pr (F13.restrictMatrix M K) (F16.simpleRoot i)) (π z) = (CLFOLDOPP.pr M (F16.simpleRoot ↑i)) z
```

Uses: [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-nform-inc"></a>
**`NFORM.inc`** (line 81). The inclusion of `V_K` in `V_ℂ`: extension by zero in the coordinates of the simple roots.

```lean
def NFORM.inc : {B : Type} → (K : Set B) → (↑K → ℂ) → B → ℂ :=
fun {B : Type} (K : Set B) (v : ↑K → ℂ) (i : B) ↦ if h : i ∈ K then v ⟨i, h⟩ else 0
```

<a id="def-nfexp-lf"></a>
**`NFEXP.lf`** (line 1749). The polynomial of a linear form.

```lean
def NFEXP.lf : {B : Type} → [Fintype B] → [DecidableEq B] → ((B → ℂ) →L[ℂ] ℂ) → MvPolynomial B ℂ :=
fun {B : Type} [Fintype B] [DecidableEq B] (l : (B → ℂ) →L[ℂ] ℂ) ↦
  ∑ i : B, MvPolynomial.C (l (Pi.single i 1)) * MvPolynomial.X i
```

<a id="def-nform-incl"></a>
**`NFORM.incL`** (line 2313). The inclusion as a continuous linear map.

```lean
def NFORM.incL : {B : Type} → [Fintype B] → [DecidableEq B] → (K : Set B) → (↑K → ℂ) →L[ℂ] B → ℂ :=
fun {B : Type} [Fintype B] [DecidableEq B] (K : Set B) ↦
  LinearMap.toContinuousLinearMap { toFun := NFORM.inc K, map_add' := NFORM.inc_add, map_smul' := NFORM.inc_smul }
```

Uses: [`NFORM.inc`](#def-nform-inc).

### File `Library/MilnorTools/IpSmul.lean`

<a id="def-viii11c-per"></a>
**`VIII11C.per`** (line 39). `L = mh + 2`.

```lean
def VIII11C.per : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↑m * ↑χ.order + 2
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-viii11c-comp"></a>
**`VIII11C.Comp`** (line 42). `C` is the set of all lifts of a set of pairwise compatible `m`-labels.

```lean
def VIII11C.Comp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) ↦
  (∀ x ∈ C, FANPLACE.Pl χ x ∧ ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ C) ∧
    ∀ x ∈ C,
      ∀ y ∈ C,
        x ≠ y →
          0 ≤ x.1 - y.1 → x.1 - y.1 ≤ VIII11C.per χ m - 1 → FANPLACE.ip M (FANPLACE.dd χ y) (FANPLACE.ll χ ω x) = 0
```

Uses: [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk), [`FANPLACE.dd`](#def-fanplace-dd), [`FANPLACE.ip`](#def-fanplace-ip), [`VIII11C.per`](#def-viii11c-per), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FANPLACE.Pl`](#def-fanplace-pl), [`FANPLACE.ll`](#def-fanplace-ll).

<a id="def-viii11c-mcl"></a>
**`VIII11C.MCl`** (line 47). `C` is the set of all lifts of an `m`-cluster.

```lean
def VIII11C.MCl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) ↦
  VIII11C.Comp χ ω st m C ∧ ∀ (C' : Set (ℤ × B)), VIII11C.Comp χ ω st m C' → C ⊆ C' → C' = C
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11C.Comp`](#def-viii11c-comp).

<a id="def-viii11c-cpl"></a>
**`VIII11C.Cpl`** (line 164). The place `b` is a complement of `N`: the set `N` and the `m`-label of `b` form an `m`-cluster.

```lean
def VIII11C.Cpl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → (B → B) → ℕ → Set (ℤ × B) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b : ℤ × B) ↦
  FANPLACE.Pl χ b ∧ VIII11C.MCl χ ω st m (N ∪ Set.range fun (k : ℤ) ↦ FUSSPL.shk χ st m k b)
```

Uses: [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk), [`VIII11C.MCl`](#def-viii11c-mcl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FANPLACE.Pl`](#def-fanplace-pl).

### File `Library/MilnorTools/IsSolCongr.lean`

<a id="def-solm-solset"></a>
**`SOLM.SolSet`** (line 51). The solutions of level `m` on `U`.

```lean
def SOLM.SolSet : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set (B → ℂ) → Set ((B → ℂ) → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (U : Set (B → ℂ)) ↦
  {f : (B → ℂ) → ℂ | (∀ z ∈ U, SOLM.IsSolm cs χ m f z) ∧ ∀ z ∉ U, f z = 0}
```

Uses: [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-solm-sol"></a>
**`SOLM.Sol`** (line 326). The space of the solutions on `U`.

```lean
def SOLM.Sol : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set (B → ℂ) → Submodule ℂ ((B → ℂ) → ℂ) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] {M : CoxeterMatrix B} [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (U : Set (B → ℂ)) ↦
  { carrier := SOLM.SolSet cs χ m U, add_mem' := @SOLM.Sol._proof_1 B W inst inst_1 M inst_2 inst_3 cs χ m U,
    zero_mem' := SOLM.Sol._proof_2 cs χ m U, smul_mem' := SOLM.Sol._proof_3 cs χ m U }
```

Uses: [`SOLM.SolSet`](#def-solm-solset), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/JointCard.lean`

<a id="def-perc-nxt"></a>
**`PERC.Nxt`** (line 47). `N` is the set of the lifts of `n - 1` labels, `b` and `b'` are places.

```lean
structure PERC.Nxt {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b' : ℤ × B) : Prop
number of parameters: 12
fields:
  PERC.Nxt.pl : FUSSPL.IsPl χ b
  PERC.Nxt.pl' : FUSSPL.IsPl χ b'
  PERC.Nxt.cl : VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N b)
  PERC.Nxt.cl' : VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N b')
  PERC.Nxt.lo : b.1 + 2 ≤ b'.1
  PERC.Nxt.hi : b'.1 ≤ b.1 + ↑χ.order
  PERC.Nxt.brk : VIII11M.bk χ b b' = -1
  PERC.Nxt.gap : ∀ (q : ℤ × B),
      FUSSPL.IsPl χ q → VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N q) → b.1 ≤ q.1 → q.1 ≤ b'.1 → q = b ∨ q = b'
  PERC.Nxt.rel : ∃ (κ : ℤ × B →₀ ℝ),
      (∀ e ∈ κ.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b'.1) ∧
        (∀ (e : ℤ × B), 0 ≤ κ e) ∧
          (FUSSPL.dv χ b + FUSSPL.dv χ b' = κ.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e) ∧
            FUSSPL.lv χ b + FUSSPL.lv χ b' = κ.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.lv χ e
constructor:
  PERC.Nxt.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs}
    {st : B → B} {m : ℕ} {N : Set (ℤ × B)} {b b' : ℤ × B} (pl : FUSSPL.IsPl χ b) (pl' : FUSSPL.IsPl χ b')
    (cl : VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N b)) (cl' : VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N b'))
    (lo : b.1 + 2 ≤ b'.1) (hi : b'.1 ≤ b.1 + ↑χ.order) (brk : VIII11M.bk χ b b' = -1)
    (gap :
      ∀ (q : ℤ × B),
        FUSSPL.IsPl χ q → VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m N q) → b.1 ≤ q.1 → q.1 ≤ b'.1 → q = b ∨ q = b')
    (rel :
      ∃ (κ : ℤ × B →₀ ℝ),
        (∀ e ∈ κ.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b'.1) ∧
          (∀ (e : ℤ × B), 0 ≤ κ e) ∧
            (FUSSPL.dv χ b + FUSSPL.dv χ b' = κ.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e) ∧
              FUSSPL.lv χ b + FUSSPL.lv χ b' = κ.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.lv χ e) :
    PERC.Nxt χ st m N b b'
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/LPLenAll.lean`

<a id="def-n3mixed-the"></a>
**`N3Mixed.thE`** (line 1344). The source file has no comment on this definition; its meaning is the text below.

```lean
def N3Mixed.thE : (B : Type) → TensorProduct ℝ ℂ (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) ↦
  TensorProduct.congr Complex.equivRealProdLm (LinearEquiv.refl ℝ (B →₀ ℝ)) ≪≫ₗ
    (TensorProduct.prodLeft ℝ ℝ ℝ ℝ (B →₀ ℝ) ≪≫ₗ
      (TensorProduct.lid ℝ (B →₀ ℝ)).prodCongr (TensorProduct.lid ℝ (B →₀ ℝ)))
```

### File `Library/MilnorTools/LocOfDeriv.lean`

<a id="def-clhalf-cxh"></a>
**`CLHALF.cxH`** (line 1346). `(u, v) ↦ u + i v`.

```lean
def CLHALF.cxH : {B : Type} → (B → ℝ) × (B → ℝ) ≃ₜ (B → ℂ) :=
fun {B : Type} ↦
  { toFun := fun (p : (B → ℝ) × (B → ℝ)) ↦ CLHALF.cx p.1 p.2,
    invFun := fun (w : B → ℂ) ↦ (fun (i : B) ↦ (w i).re, fun (i : B) ↦ (w i).im), left_inv := CLHALF.cxH._proof_1,
    right_inv := CLHALF.cxH._proof_2, continuous_toFun := CLHALF.cxH._proof_3,
    continuous_invFun := CLHALF.cxH._proof_4 }
```

Uses: [`CLHALF.cx`](VERIFY.md#def-clhalf-cx).

### File `Library/MilnorTools/NamesUniq.lean`

<a id="def-confn-vs"></a>
**`CONFN.vs`** (line 44). The set of the vertices of a list `A` of vertices of `K(W,m)`.

```lean
def CONFN.vs : {B : Type} → [Fintype B] → (B → Set ((ℤ × B) × (B →₀ ℝ))) → Finset (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B : Type} [Fintype B] (A : B → Set ((ℤ × B) × (B →₀ ℝ))) ↦ Finset.image A Finset.univ
```

### File `Library/MilnorTools/NonnegIff.lean`

<a id="def-fanplace-ip"></a>
**`FANPLACE.ip`** (line 42). The inner product of the printed text, `⟨α, α⟩ = 2` for the roots.

```lean
def FANPLACE.ip : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → (B →₀ ℝ) → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (u v : B →₀ ℝ) ↦ 2 * ((F16.CoxeterMatrix.geometricForm M) u) v
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform).

<a id="def-fanplace-fs"></a>
**`FANPLACE.Fs`** (line 45). The source file has no comment on this definition; its meaning is the text below.

```lean
def FANPLACE.Fs : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) ↦
  χ.prod false * HXT190.gT χ t
```

Uses: [`HXT190.gT`](VERIFY-DEFINITIONS-2.md#def-hxt190-gt), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY.md#def-f16-bicolouring-prod).

<a id="def-fanplace-pl"></a>
**`FANPLACE.Pl`** (line 50). A place `x = (t, i)`: the node `i` is in the class `I_t`.

```lean
def FANPLACE.Pl : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : ℤ × B) ↦
  χ.colour x.2 = decide (x.1 % 2 = 1)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-fanplace-dd"></a>
**`FANPLACE.dd`** (line 53). The root `d_x = F_t α_i`.

```lean
def FANPLACE.dd : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ x.1)) (F16.simpleRoot x.2)
```

Uses: [`FANPLACE.Fs`](#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-fanplace-ll"></a>
**`FANPLACE.ll`** (line 56). The vector `l_x = F_t ω_i`.

```lean
def FANPLACE.ll : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B →₀ ℝ) → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (ω : B → B →₀ ℝ) (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FANPLACE.Fs χ x.1)) ((1 / 2) • ω x.2)
```

Uses: [`FANPLACE.Fs`](#def-fanplace-fs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/NonnegOfRay.lean`

<a id="def-clfoldopp-vch"></a>
**`CLFOLDOPP.vcH`** (line 200). The coordinates as a homeomorphism.

```lean
def CLFOLDOPP.vcH : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → CLCHART.VC cs ≃ₜ (B → ℂ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦ CLHALF.cxH
```

Uses: [`CLHALF.cxH`](#def-clhalf-cxh), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc).

### File `Library/MilnorTools/NrmNonneg.lean`

<a id="def-loc6z-bil"></a>
**`LOC6Z.bil`** (line 44). The complex bilinear extension of the reflection form: `bil M x η = (x, η)`.

```lean
def LOC6Z.bil : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → ℂ) → (B → ℂ) →L[ℂ] ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (x : B → ℂ) ↦ ∑ i : B, x i • CLFOLDOPP.pr M (F16.simpleRoot i)
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `Library/MilnorTools/OmDSmulLeft.lean`

<a id="def-dnpos-cv"></a>
**`DNPOS.CV`** (line 30). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def DNPOS.CV : ℕ → Type :=
fun (n : ℕ) ↦ Fin n → ℂ
```

<a id="def-dnpos-isfl"></a>
**`DNPOS.IsFl`** (line 137). A field with `dΦ = σ OmD Φ` on `U`.

```lean
def DNPOS.IsFl : {n : ℕ} → ℂ → ℕ → (DNPOS.CV n → DNPOS.CV n) → Set (DNPOS.CV n) → Prop :=
fun {n : ℕ} (σ : ℂ) (m : ℕ) (Φ : DNPOS.CV n → DNPOS.CV n) (U : Set (DNPOS.CV n)) ↦
  ∀ z ∈ U,
    ∀ (k : Fin n),
      ∃ (D : DNPOS.CV n →L[ℂ] ℂ),
        HasFDerivAt (fun (z : DNPOS.CV n) ↦ Φ z k) D z ∧ ∀ (ξ : DNPOS.CV n), D ξ = σ * DNPOS.OmD m z ξ (Φ z) k
```

Uses: [`DNPOS.OmD`](#def-dnpos-omd), [`DNPOS.CV`](#def-dnpos-cv).

<a id="def-dnpos-regs"></a>
**`DNPOS.RegS`** (line 141). The source file has no comment on this definition; its meaning is the text below.

```lean
def DNPOS.RegS : (n : ℕ) → Set (DNPOS.CV n) :=
fun (n : ℕ) ↦ {z : DNPOS.CV n | ∀ (j k : Fin n), j ≠ k → z k - z j ≠ 0 ∧ z k + z j ≠ 0}
```

Uses: [`DNPOS.CV`](#def-dnpos-cv).

### File `Library/MilnorTools/OmegaToC.lean`

<a id="def-dnpos-ed"></a>
**`DNPOS.ED`** (line 34). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def DNPOS.ED : ℕ → Type :=
fun (n : ℕ) ↦ EuclideanSpace ℝ (Fin n)
```

### File `Library/MilnorTools/OmmNonneg.lean`

<a id="def-boundm-omm"></a>
**`BOUNDM.Omm`** (line 50). The source file has no comment on this definition; its meaning is the text below.

```lean
def BOUNDM.Omm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → CoxeterSystem M W → ℕ → (B → ℂ) → (B → ℂ) → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)
    (z ξ x : B → ℂ) ↦
  ↑m • ((LINEZ.Om cs z) ξ) x
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.Om`](#def-linez-om).

<a id="def-boundm-isflatm"></a>
**`BOUNDM.IsFlatm`** (line 52). `w` is a flat vector on `U`: `w` is holomorphic and `dw = m Om w`, that is `d_ξ w = m ∑_u ((u, ξ)/(u, z)) (u, w) u`, the sum over the positive roots.

```lean
def BOUNDM.IsFlatm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → CoxeterSystem M W → ℕ → ((B → ℂ) → B → ℂ) → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)
    (w : (B → ℂ) → B → ℂ) (U : Set (B → ℂ)) ↦
  ∀ z ∈ U, DifferentiableAt ℂ w z ∧ ∀ (ξ : B → ℂ), (fderiv ℂ w z) ξ = BOUNDM.Omm cs m z ξ (w z)
```

Uses: [`BOUNDM.Omm`](#def-boundm-omm).

### File `Library/MilnorTools/OverUniq.lean`

<a id="def-tube-vx"></a>
**`TUBE.Vx`** (line 42). A vertex of the level-`m` complex: a class `[x; y]` (the type of `VIII11M.cl`).

```lean
@[reducible] def TUBE.Vx : Type → Type :=
fun (B : Type) ↦ Set ((ℤ × B) × (B →₀ ℝ))
```

<a id="def-tube-wallc"></a>
**`TUBE.WallC`** (line 52). **A WALL BETWEEN TWO `m`-CLUSTERS.** `C'` is the NEXT flip of `C` at the label of `b`: `C' = C - b + b'`, `b'` the next complement after `b` (`PERC.Nxt`).

```lean
structure TUBE.WallC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (C C' : Set (ℤ × B)) (b b' : ℤ × B) (c : ℤ × B → ℝ) : Prop
number of parameters: 14
fields:
  TUBE.WallC.clu : VIII11M.IsCl χ st m C
  TUBE.WallC.mem : b ∈ C
  TUBE.WallC.nx : PERC.Nxt χ st m (FIVEFLIPS.Rem χ st m C b) b b'
  TUBE.WallC.eq : C' = FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b'
  TUBE.WallC.nn : ∀ e ∈ FIVEFLIPS.Rem χ st m C b, 0 ≤ c e
  TUBE.WallC.sh : ∀ e ∈ FIVEFLIPS.Rem χ st m C b, c (FUSSPL.shk χ st m 1 e) = c e
  TUBE.WallC.bt : ∀ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c e ≠ 0 → b.1 < e.1 ∧ e.1 < b'.1
  TUBE.WallC.dr : FUSSPL.dv χ b + FUSSPL.dv χ b' =
      ∑ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c e • FUSSPL.dv χ e
  TUBE.WallC.lr : FUSSPL.lv χ b + FUSSPL.lv χ b' =
      ∑ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c e • FUSSPL.lv χ e
constructor:
  TUBE.WallC.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {C C' : Set (ℤ × B)} {b b' : ℤ × B} {c : ℤ × B → ℝ}
    (clu : VIII11M.IsCl χ st m C) (mem : b ∈ C) (nx : PERC.Nxt χ st m (FIVEFLIPS.Rem χ st m C b) b b')
    (eq : C' = FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b') (nn : ∀ e ∈ FIVEFLIPS.Rem χ st m C b, 0 ≤ c e)
    (sh : ∀ e ∈ FIVEFLIPS.Rem χ st m C b, c (FUSSPL.shk χ st m 1 e) = c e)
    (bt : ∀ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c e ≠ 0 → b.1 < e.1 ∧ e.1 < b'.1)
    (dr : FUSSPL.dv χ b + FUSSPL.dv χ b' = ∑ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c e • FUSSPL.dv χ e)
    (lr : FUSSPL.lv χ b + FUSSPL.lv χ b' = ∑ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1, c e • FUSSPL.lv χ e) :
    TUBE.WallC χ st m C C' b b' c
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk), [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`VIII11M.Wn`](VERIFY.md#def-viii11m-wn), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`PERC.Nxt`](#def-perc-nxt).

<a id="def-tube-wallf"></a>
**`TUBE.WallF`** (line 65). **A WALL BETWEEN TWO FACETS.** `A'` is the NEXT facet after `A` at the vertex `v`, `v'` is its new vertex, `c` the coefficients at the other vertices.

```lean
def TUBE.WallF : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Set (TUBE.Vx B) → Set (TUBE.Vx B) → TUBE.Vx B → TUBE.Vx B → (TUBE.Vx B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Set (TUBE.Vx B)) (v v' : TUBE.Vx B) (c : TUBE.Vx B → ℝ) ↦
  ∃ (C : Set (ℤ × B)) (C' : Set (ℤ × B)) (b : ℤ × B) (b' : ℤ × B) (c₀ : ℤ × B → ℝ) (g : W),
    TUBE.WallC χ st m C C' b b' c₀ ∧
      A = VIII11M.fac χ st m C g b.1 ∧
        A' = VIII11M.fac χ st m C' g b.1 ∧
          v = VIII11M.cl χ st m b (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ b)) ∧
            v' = VIII11M.cl χ st m b' (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ b')) ∧
              ∀ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Rem χ st m C b) b.1,
                c (VIII11M.cl χ st m e (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ e))) = c₀ e
```

Uses: [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`VIII11M.Wn`](VERIFY.md#def-viii11m-wn), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](#def-tube-vx), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`TUBE.WallC`](#def-tube-wallc), [`VIII11M.fac`](VERIFY.md#def-viii11m-fac).

### File `Library/MilnorTools/PerRegOfHolFormm.lean`

<a id="def-endn-isframem"></a>
**`ENDN.IsFramem`** (line 60). `G` is a FRAME OF SOLUTIONS OF LEVEL `m` near `z₀`: each coordinate `G_i` is in `Sol_m(W)` near `z₀` (`SOLM.IsSolm`), the derivative of `G` at `z₀` is invertible, and the elements of `Sol_m(W)` near `z₀` are exactly the linear combinations of the `G_i`.

```lean
def ENDN.IsFramem : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ((B → ℂ) → B → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (G : (B → ℂ) → B → ℂ) (z₀ : B → ℂ) ↦
  (∀ (i : B), SOLM.IsSolm cs χ m (fun (z : B → ℂ) ↦ G z i) z₀) ∧
    (fderiv ℂ G z₀).IsInvertible ∧
      ∀ (f : (B → ℂ) → ℂ),
        SOLM.IsSolm cs χ m f z₀ → ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, f z = ∑ i : B, c i * G z i
```

Uses: [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-endn-tv"></a>
**`ENDN.tv`** (line 287). `V × V` and `V_ℂ` are one space.

```lean
def ENDN.tv : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  let __Equiv := (CLCHART.toVC cs).toEquiv;
  { toEquiv := __Equiv, continuous_toFun := ENDN.tv._proof_1 cs, continuous_invFun := ENDN.tv._proof_2 cs }
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY.md#def-clchart-instaddcommgroupvc), [`FLATCHARTS.vtop`](#def-flatcharts-vtop), [`CLCHART.toVC`](VERIFY.md#def-clchart-tovc), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`CLCHART.instModuleRealVC`](VERIFY.md#def-clchart-instmodulerealvc).

### File `Library/MilnorTools/PfSubIff.lean`

<a id="def-p1of-iscl"></a>
**`P1OF.IsCl`** (line 73). An `m`-CLUSTER (Section 4.1: "a cluster a face with `n` labels"): a face of the paper's `m`-cluster complex `gammaP` with as many labels as nodes.

```lean
def P1OF.IsCl : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Finset ((B →₀ ℝ) × ℕ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (C : Finset ((B →₀ ℝ) × ℕ)) ↦
  C ∈ P1OF.gammaP χ m ∧ C.card = Fintype.card B
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`P1OF.gammaP`](VERIFY.md#def-p1of-gammap).

### File `Library/MilnorTools/PosoddOfPeriods.lean`

<a id="def-dnpos-toc"></a>
**`DNPOS.toC`** (line 200). The point of `ℂⁿ` of a pair `(x, y)`.

```lean
def DNPOS.toC : (n : ℕ) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Fin n → ℂ :=
fun (n : ℕ) (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (k : Fin n) ↦
  { re := z.1.ofLp k, im := z.2.ofLp k }
```

### File `Library/MilnorTools/PrevLink.lean`

<a id="def-fiveflips-rownn"></a>
**`FIVEFLIPS.RowNN`** (line 38). The row of `b` of the matrix `H = (K_(ba))` is `≥ 0`; the entries are those of the lifts `a ∈ C` with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def FIVEFLIPS.RowNN : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C : Set (ℤ × B)) (K : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) ↦
  ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → 0 ≤ K b a
```

Uses: [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-fiveflips-rownp"></a>
**`FIVEFLIPS.RowNP`** (line 42). The row of `b` of the matrix `H = (K_(ba))` is `≤ 0`.

```lean
def FIVEFLIPS.RowNP : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C : Set (ℤ × B)) (K : ℤ × B → ℤ × B → ℝ) (b : ℤ × B) ↦
  ∀ a ∈ C, 0 ≤ b.1 - a.1 → b.1 - a.1 ≤ VIII11M.Lp χ m - 1 → K b a ≤ 0
```

Uses: [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/ProjOnLine.lean`

<a id="def-foldu-cvec"></a>
**`FOLDU.cvec`** (line 47). The vector `c b` of `V_ℂ`, for a complex number `c` and a real vector `b`.

```lean
def FOLDU.cvec.{u_1} : {E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → ℂ → E → E × E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℂ) (b : E) ↦ (c.re • b, c.im • b)
```

<a id="def-foldu-cdot"></a>
**`FOLDU.cdot`** (line 50). The complex bilinear extension of the inner product.

```lean
def FOLDU.cdot.{u_1} : {E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → E × E → E × E → ℂ :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z w : E × E) ↦
  { re := inner ℝ z.1 w.1 - inner ℝ z.2 w.2, im := inner ℝ z.1 w.2 + inner ℝ z.2 w.1 }
```

<a id="def-foldu-omega"></a>
**`FOLDU.omega`** (line 56). The level-`m` connection form at the point `x`, on the tangent vector `u`, applied to `w`: `m ∑_(b > 0) (b(u) / b(x)) (b(w) / 2) b`.

```lean
def FOLDU.omega.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [InnerProductSpace ℝ E] → {ι : Type u_2} → [Fintype ι] → Set E → (ι → E) → ℕ → E × E → E × E → E × E → E × E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} [Fintype ι] (Φ : Set E) (a : ι → E)
    (m : ℕ) (x u w : E × E) ↦
  ↑m • ∑ᶠ (b : E) (_ : b ∈ FOLDU.posRoots Φ a), FOLDU.cvec (FOLDU.cval b u / FOLDU.cval b x * (FOLDU.cval b w / 2)) b
```

Uses: [`FOLDU.cval`](VERIFY.md#def-foldu-cval), [`FOLDU.cvec`](#def-foldu-cvec), [`FOLDU.posRoots`](#def-foldu-posroots).

<a id="def-foldu-iswallflat"></a>
**`FOLDU.IsWallFlat`** (line 61). `w` is a real flat vector on the chamber `C` of `a` whose flat function `x ↦ ⟪x, w x⟫` is `0` on the wall `j` of `C` (as a limit from `C`): the elements of `S_(H_j)` that are real on `C`.

```lean
def FOLDU.IsWallFlat.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [InnerProductSpace ℝ E] → {ι : Type u_2} → [Fintype ι] → Set E → (ι → E) → ℕ → ι → (E → E) → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} [Fintype ι] (Φ : Set E) (a : ι → E)
    (m : ℕ) (j : ι) (w : E → E) ↦
  (∀ x ∈ FOLDU.chamber a,
      DifferentiableAt ℝ w x ∧ ∀ (u : E), ((fderiv ℝ w x) u, 0) = FOLDU.omega Φ a m (x, 0) (u, 0) (w x, 0)) ∧
    ∀ y ∈ closure (FOLDU.chamber a),
      inner ℝ (a j) y = 0 → Filter.Tendsto (fun (x : E) ↦ inner ℝ x (w x)) (nhdsWithin y (FOLDU.chamber a)) (nhds 0)
```

Uses: [`FOLDU.chamber`](#def-foldu-chamber), [`FOLDU.omega`](#def-foldu-omega).

<a id="def-foldu-ispath"></a>
**`FOLDU.IsPath`** (line 68). `c` is a path from the real chamber `C` to `x`, in the regular points for all times `< 1`.

```lean
structure FOLDU.IsPath.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2}
  (Φ : Set E) (a : ι → E) (c : ℝ → E × E) (x : E × E) : Prop
number of parameters: 8
fields:
  FOLDU.IsPath.cont : ContinuousOn c (Set.Icc 0 1)
  FOLDU.IsPath.diff : ∀ t ∈ Set.Ioo 0 1, DifferentiableAt ℝ c t
  FOLDU.IsPath.start_real : (c 0).2 = 0
  FOLDU.IsPath.start_mem : (c 0).1 ∈ FOLDU.chamber a
  FOLDU.IsPath.stop : c 1 = x
  FOLDU.IsPath.regular : ∀ t ∈ Set.Ico 0 1, ∀ b ∈ Φ, FOLDU.cval b (c t) ≠ 0
constructor:
  FOLDU.IsPath.mk.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} {Φ : Set E}
    {a : ι → E} {c : ℝ → E × E} {x : E × E} (cont : ContinuousOn c (Set.Icc 0 1))
    (diff : ∀ t ∈ Set.Ioo 0 1, DifferentiableAt ℝ c t) (start_real : (c 0).2 = 0)
    (start_mem : (c 0).1 ∈ FOLDU.chamber a) (stop : c 1 = x)
    (regular : ∀ t ∈ Set.Ico 0 1, ∀ b ∈ Φ, FOLDU.cval b (c t) ≠ 0) : FOLDU.IsPath Φ a c x
```

Uses: [`FOLDU.cval`](VERIFY.md#def-foldu-cval), [`FOLDU.chamber`](#def-foldu-chamber).

<a id="def-foldu-isflatalong"></a>
**`FOLDU.IsFlatAlong`** (line 77). `W` is a flat vector along the path `c`.

```lean
def FOLDU.IsFlatAlong.{u_1, u_2} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [InnerProductSpace ℝ E] → {ι : Type u_2} → [Fintype ι] → Set E → (ι → E) → ℕ → (ℝ → E × E) → (ℝ → E × E) → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2} [Fintype ι] (Φ : Set E) (a : ι → E)
    (m : ℕ) (c W : ℝ → E × E) ↦
  ContinuousOn W (Set.Ico 0 1) ∧ ∀ t ∈ Set.Ioo 0 1, HasDerivAt W (FOLDU.omega Φ a m (c t) (deriv c t) (W t)) t
```

Uses: [`FOLDU.omega`](#def-foldu-omega).

<a id="def-foldu-incl"></a>
**`FOLDU.incl`** (line 82). The inclusion `U_ℂ → V_ℂ`.

```lean
def FOLDU.incl.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → {U : Submodule ℝ E} → ↥U × ↥U → E × E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : Submodule ℝ E} (z : ↥U × ↥U) ↦ (↑z.1, ↑z.2)
```

### File `Library/MilnorTools/RankMapField.lean`

<a id="def-c86-mr"></a>
**`C86.mR`** (line 225). The matrix of `w` in the basis of the simple roots.

```lean
def C86.mR : {B W : Type} →
  [inst : Group W] → [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Matrix B B ℝ :=
fun {B W : Type} [Group W] [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne) ((F16.CoxeterSystem.geometricRepresentation cs) w)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-c86-mc"></a>
**`C86.mC`** (line 238). The source file has no comment on this definition; its meaning is the text below.

```lean
def C86.mC : {B W : Type} →
  [inst : Group W] → [Fintype B] → [DecidableEq B] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Matrix B B ℂ :=
fun {B W : Type} [Group W] [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  (C86.mR cs w).map ⇑(algebraMap ℝ ℂ)
```

Uses: [`C86.mR`](#def-c86-mr).

### File `Library/MilnorTools/ReDual.lean`

<a id="def-flatcharts-pm-v"></a>
**`FLATCHARTS.PM.V`** (line 36). All vertices.

```lean
def FLATCHARTS.PM.V : {X E : Type} →
  [inst : LinearOrder X] → [inst_1 : AddCommGroup E] → [inst_2 : _root_.Module ℝ E] → FLATCHARTS.PM X E → Finset X :=
fun {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] (P : FLATCHARTS.PM X E) ↦ P.F.biUnion id
```

Uses: [`FLATCHARTS.PM`](#def-flatcharts-pm).

<a id="def-flatcharts-pm-im"></a>
**`FLATCHARTS.PM.im`** (line 48). `Im Q^A(z)_a = (G φ)_a`.

```lean
def FLATCHARTS.PM.im : {X E : Type} →
  [inst : LinearOrder X] →
    [inst_1 : AddCommGroup E] → [inst_2 : _root_.Module ℝ E] → FLATCHARTS.PM X E → Finset X → E → X → ℝ :=
fun {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] (P : FLATCHARTS.PM X E) (A : Finset X) (z : E)
    (a : X) ↦
  ∑ b ∈ P.V, P.g A a b * P.phi z b
```

Uses: [`FLATCHARTS.PM.V`](#def-flatcharts-pm-v), [`FLATCHARTS.PM`](#def-flatcharts-pm).

<a id="def-flatcharts-pm-qa"></a>
**`FLATCHARTS.PM.QA`** (line 233). The chart at `A` as a function on `E`.

```lean
def FLATCHARTS.PM.QA : {X E : Type} →
  [inst : LinearOrder X] →
    [inst_1 : AddCommGroup E] → [inst_2 : _root_.Module ℝ E] → FLATCHARTS.PM X E → Finset X → E → X → ℂ :=
fun {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] (P : FLATCHARTS.PM X E) (A : Finset X) (z : E)
    (a : X) ↦
  ↑(P.psi z a) + Complex.I * ↑(P.im A z a)
```

Uses: [`FLATCHARTS.PM.im`](#def-flatcharts-pm-im), [`FLATCHARTS.PM`](#def-flatcharts-pm).

<a id="def-flatcharts-pm-st"></a>
**`FLATCHARTS.PM.St`** (line 236). The union of the cones of the pairs with first member `A`.

```lean
def FLATCHARTS.PM.St : {X E : Type} →
  [inst : LinearOrder X] →
    [inst_1 : AddCommGroup E] → [inst_2 : _root_.Module ℝ E] → FLATCHARTS.PM X E → Finset X → Set E :=
fun {X E : Type} [LinearOrder X] [AddCommGroup E] [_root_.Module ℝ E] (P : FLATCHARTS.PM X E) (A : Finset X) ↦
  {z : E | ∃ (B : Finset X), P.At z A B}
```

Uses: [`FLATCHARTS.PM.At`](#def-flatcharts-pm-at), [`FLATCHARTS.PM`](#def-flatcharts-pm).

<a id="def-flatcharts-stc"></a>
**`FLATCHARTS.Stc`** (line 320). `St(A)`: the union of the cones `cone(A, A')` over the facets `A'` linked with `A`; "`A` is at `z`" is `z ∈ Stc χ st m A`.

```lean
def FLATCHARTS.Stc : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), FLATCHARTS.LK χ st m A A' ∧ z ∈ VIII11M.tau χ m ↑A ↑A'}
```

Uses: [`FLATCHARTS.LK`](#def-flatcharts-lk), [`VIII11M.tau`](#def-viii11m-tau), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-std"></a>
**`FLATCHARTS.Std`** (line 324). `St'(A')`: the union of the cones `cone(A, A')` over the facets `A` linked with `A'`.

```lean
def FLATCHARTS.Std : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) |
    ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), FLATCHARTS.LK χ st m A A' ∧ z ∈ VIII11M.tau χ m ↑A ↑A'}
```

Uses: [`FLATCHARTS.LK`](#def-flatcharts-lk), [`VIII11M.tau`](#def-viii11m-tau), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-qu"></a>
**`FLATCHARTS.QU`** (line 328). `Q^A(z)_a = ψ_a(z) + i ∑_b G_ab φ_b(z)`; the sum is over all vertices `b`, and `φ(z)` has a finite support.

```lean
def FLATCHARTS.QU : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ))
    (a : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  ↑(FLATCHARTS.psiV χ st m z a) +
    Complex.I * ↑(∑ᶠ (b : Set ((ℤ × B) × (B →₀ ℝ))), FLATCHARTS.gV χ st m (↑A) a b * FLATCHARTS.phiV χ st m z b)
```

Uses: [`FLATCHARTS.gV`](#def-flatcharts-gv), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FLATCHARTS.phiV`](#def-flatcharts-phiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-flatcharts-ql"></a>
**`FLATCHARTS.QL`** (line 332). `Q_(A')(z)_b = ∑_a H_ba ψ_a(z) + i φ_b(z)`.

```lean
def FLATCHARTS.QL : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (B →₀ ℝ) × (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (z : (B →₀ ℝ) × (B →₀ ℝ))
    (b : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  ↑(∑ᶠ (a : Set ((ℤ × B) × (B →₀ ℝ))), FLATCHARTS.hV χ st m (↑A') b a * FLATCHARTS.psiV χ st m z a) +
    Complex.I * ↑(FLATCHARTS.phiV χ st m z b)
```

Uses: [`FLATCHARTS.hV`](#def-flatcharts-hv), [`FLATCHARTS.psiV`](#def-flatcharts-psiv), [`FLATCHARTS.phiV`](#def-flatcharts-phiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/ReflCommOfOrth.lean`

<a id="def-dnpos-ev"></a>
**`DNPOS.ev`** (line 132). The source file has no comment on this definition; its meaning is the text below.

```lean
def DNPOS.ev : (n : ℕ) → Fin n → EuclideanSpace ℝ (Fin n) :=
fun (n : ℕ) (k : Fin n) ↦ EuclideanSpace.single k 1
```

<a id="def-dnpos-ix"></a>
**`DNPOS.ix`** (line 134). The index `n - j`, for `j = 1, 2, 3`.

```lean
def DNPOS.ix : (n : ℕ) → [hn : Fact (4 ≤ n)] → (j : ℕ) → 1 ≤ j → Fin n :=
fun (n : ℕ) [Fact (4 ≤ n)] (j : ℕ) (hj : 1 ≤ j) ↦ ⟨n - j, DNPOS.ix._proof_2 n j hj⟩
```

<a id="def-dnpos-dv"></a>
**`DNPOS.dv`** (line 137). `e_i - e_(i+1)` for `i < n - 1` and `e_(n-2) + e_(n-1)` for the last index (indices from `0`).

```lean
def DNPOS.dv : (n : ℕ) → [hn : Fact (4 ≤ n)] → Fin n → EuclideanSpace ℝ (Fin n) :=
fun (n : ℕ) [Fact (4 ≤ n)] (i : Fin n) ↦
  if h : ↑i + 1 < n then DNPOS.ev n i - DNPOS.ev n ⟨↑i + 1, h⟩
  else DNPOS.ev n (DNPOS.ix n 2 (DNPOS.dv._proof_2 n i)) + DNPOS.ev n (DNPOS.ix n 1 DNPOS.dv._proof_3)
```

Uses: [`DNPOS.ev`](#def-dnpos-ev), [`DNPOS.ix`](#def-dnpos-ix).

<a id="def-dnpos-phi"></a>
**`DNPOS.Phi`** (line 214). The root system.

```lean
def DNPOS.Phi : (n : ℕ) → [hn : Fact (4 ≤ n)] → Set (EuclideanSpace ℝ (Fin n)) :=
fun (n : ℕ) [Fact (4 ≤ n)] ↦ THMRED.latticeRoots (DNPOS.dv n)
```

Uses: [`THMRED.latticeRoots`](#def-thmred-latticeroots), [`DNPOS.dv`](#def-dnpos-dv).

### File `Library/MilnorTools/RemovableFinite.lean`

<a id="def-linez-pi1"></a>
**`LINEZ.pi1`** (line 49). `π_u`, the orthogonal projection `x ↦ (u, x) u` on the line of the root `u` (roots have length 1).

```lean
def LINEZ.pi1 : {B : Type} → [inst : Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → LINEZ.EndV B :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) ↦ (CLFOLDOPP.pr M u).smulRight (CLFOLDOPP.cv u)
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv).

<a id="def-linez-dl"></a>
**`LINEZ.dl`** (line 52). The form `d log (u, ·) ⊗ P` at `z`: `ξ ↦ ((u, ξ) / (u, z)) P`.

```lean
def LINEZ.dl : {B : Type} →
  [inst : Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℂ) → LINEZ.EndV B → (B → ℂ) →L[ℂ] LINEZ.EndV B :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) (z : B → ℂ) (P : LINEZ.EndV B) ↦
  ((CLFOLDOPP.pr M u) z)⁻¹ • (CLFOLDOPP.pr M u).smulRight P
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr).

<a id="def-linez-om"></a>
**`LINEZ.Om`** (line 56). The connection form of the periods, `Om = ∑_u d log (u, ·) ⊗ π_u`, the sum over the positive roots.

```lean
def LINEZ.Om : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] → [Finite W] → CoxeterSystem M W → (B → ℂ) → (B → ℂ) →L[ℂ] LINEZ.EndV B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (z : B → ℂ) ↦
  ∑ u : VIII10A.Lbl cs, if F16.IsNonneg ↑u then LINEZ.dl M (↑u) z (LINEZ.pi1 M ↑u) else 0
```

Uses: [`LINEZ.dl`](#def-linez-dl), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.pi1`](#def-linez-pi1), [`F16.aPos`](VERIFY.md#def-f16-apos), [`VIII10A.Lbl`](VERIFY.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY.md#def-f16-isnonneg).

### File `Library/MilnorTools/RescaleSerSq.lean`

<a id="def-dnpos-sq1"></a>
**`DNPOS.sq1`** (line 30). `(1 + X)^(1/2)`.

```lean
def DNPOS.sq1 : PowerSeries ℂ :=
PowerSeries.binomialSeries ℂ (1 / 2)
```

<a id="def-dnpos-ser"></a>
**`DNPOS.ser`** (line 40). `(1 - X^2)^(m/2)`.

```lean
def DNPOS.ser : ℕ → PowerSeries ℂ :=
fun (m : ℕ) ↦ (DNPOS.sq1 * (PowerSeries.rescale (-1)) DNPOS.sq1) ^ m
```

Uses: [`DNPOS.sq1`](#def-dnpos-sq1).

<a id="def-dnpos-useries"></a>
**`DNPOS.useries`** (line 69). The series at infinity: `∏ (1 - x_k² q²)^(m/2)`.

```lean
def DNPOS.useries : {n : ℕ} → ℕ → (Fin n → ℂ) → PowerSeries ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦ ∏ k : Fin n, (PowerSeries.rescale (x k)) (DNPOS.ser m)
```

Uses: [`DNPOS.ser`](#def-dnpos-ser).

<a id="def-dnpos-vseries"></a>
**`DNPOS.vseries`** (line 72). The series at zero: `∏ x_k^m (1 - q²/x_k²)^(m/2)`.

```lean
def DNPOS.vseries : {n : ℕ} → ℕ → (Fin n → ℂ) → PowerSeries ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦ ∏ k : Fin n, PowerSeries.C (x k ^ m) * (PowerSeries.rescale (x k)⁻¹) (DNPOS.ser m)
```

Uses: [`DNPOS.ser`](#def-dnpos-ser).

<a id="def-dnpos-uc"></a>
**`DNPOS.uc`** (line 189). The coefficients of `useries`.

```lean
def DNPOS.uc : {n : ℕ} → ℕ → ℕ → (Fin n → ℂ) → ℂ :=
fun {n : ℕ} (m i : ℕ) (x : Fin n → ℂ) ↦ (PowerSeries.coeff i) (DNPOS.useries m x)
```

Uses: [`DNPOS.useries`](#def-dnpos-useries).

<a id="def-dnpos-vc"></a>
**`DNPOS.vc`** (line 205). The coefficients of `vseries`, in the range where they are polynomials.

```lean
def DNPOS.vc : {n : ℕ} → ℕ → ℕ → (Fin n → ℂ) → ℂ :=
fun {n : ℕ} (m i : ℕ) (x : Fin n → ℂ) ↦
  ∑ l ∈ Finset.univ.finsuppAntidiag i, ∏ k : Fin n, x k ^ (m - l k) * (PowerSeries.coeff (l k)) (DNPOS.ser m)
```

Uses: [`DNPOS.ser`](#def-dnpos-ser).

### File `Library/MilnorTools/RhoSimple.lean`

<a id="def-viii11m-vtx"></a>
**`VIII11M.Vtx`** (line 1118). The set of all vertices `[x; y]`, `x` a place, `y ∈ W l_x`.

```lean
def VIII11M.Vtx : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {v : Set ((ℤ × B) × (B →₀ ℝ)) |
    ∃ (x : ℤ × B) (g : W),
      FUSSPL.IsPl χ x ∧ v = VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl).

<a id="def-viii11m-dn"></a>
**`VIII11M.dn`** (line 1356). `x[-1]`, at the time `t_x - h`.

```lean
def VIII11M.dn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) ↦
  (x.1 - ↑χ.order, st x.2)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-viii11m-br"></a>
**`VIII11M.br`** (line 1359). `x̄ = (-t, i)`.

```lean
def VIII11M.br : {B : Type} → ℤ × B → ℤ × B :=
fun {B : Type} (x : ℤ × B) ↦ (-x.1, x.2)
```

<a id="def-viii11m-rm"></a>
**`VIII11M.Rm`** (line 1362). `R [x; y] = [x[-1]; -y]`, on classes: the image of the class.

```lean
def VIII11M.Rm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (VIII11M.dn χ st q.1, -q.2)) '' v
```

Uses: [`VIII11M.dn`](#def-viii11m-dn), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-viii11m-s1"></a>
**`VIII11M.S1`** (line 1365). `S_1 [x; y] = [x̄; y]`.

```lean
def VIII11M.S1 : {B : Type} → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B : Type} (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦ (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (VIII11M.br q.1, q.2)) '' v
```

Uses: [`VIII11M.br`](#def-viii11m-br).

<a id="def-viii11m-s2"></a>
**`VIII11M.S2`** (line 1368). `S_2 [x; y] = [x̄[1]; -y]`.

```lean
def VIII11M.S2 : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (FUSSPL.up χ st (VIII11M.br q.1), -q.2)) '' v
```

Uses: [`FUSSPL.up`](VERIFY.md#def-fusspl-up), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11M.br`](#def-viii11m-br).

<a id="def-viii11m-wa"></a>
**`VIII11M.Wa`** (line 1371). `w [x; y] = [x; w y]`.

```lean
def VIII11M.Wa : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → CoxeterSystem M W → W → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  (fun (q : (ℤ × B) × (B →₀ ℝ)) ↦ (q.1, ((F16.CoxeterSystem.geometricRepresentation cs) w) q.2)) '' v
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation).

<a id="def-viii11m-tau"></a>
**`VIII11M.tau`** (line 1378). `τ(A, A')`: the cone spanned by the vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`.

```lean
def VIII11M.tau : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            ℕ →
              Set (Set ((ℤ × B) × (B →₀ ℝ))) →
                Set (Set ((ℤ × B) × (B →₀ ℝ))) → Submodule NNReal ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  Submodule.span NNReal (VIII11M.rv χ m false '' A ∪ VIII11M.rv χ m true '' A')
```

Uses: [`VIII11M.rv`](VERIFY.md#def-viii11m-rv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-viii11m-cns"></a>
**`VIII11M.Cns`** (line 1614). The set of the cones `τ(A, A')` of the linked pairs of facets.

```lean
def VIII11M.Cns : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {T : Set ((B →₀ ℝ) × (B →₀ ℝ)) |
    ∃ A ∈ VIII11M.Fcs χ st m, ∃ A' ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A' ∧ T = ↑(VIII11M.tau χ m A A')}
```

Uses: [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY.md#def-viii11m-linked), [`VIII11M.tau`](#def-viii11m-tau), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-viii11m-km"></a>
**`VIII11M.Km`** (line 1998). The matrix `(K_ba)`, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def VIII11M.Km : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (ℤ × B → ℤ × B → ℝ) → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (K : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) ↦
  Matrix.of fun (j i : B) ↦ K (VIII11M.lif χ st m (x i).1 (y j)) (x i)
```

Uses: [`VIII11M.lif`](VERIFY.md#def-viii11m-lif), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-viii11m-cjl"></a>
**`VIII11M.cjL`** (line 2438). Complex conjugation on `V ⊗ ℂ = V × V`.

```lean
def VIII11M.cjL : (B : Type) → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) ↦ LinearMap.id.prodMap (-LinearMap.id)
```

<a id="def-viii11m-ze"></a>
**`VIII11M.ze`** (line 2441). Multiplication by `ζ = exp(πi/(mh + 2))` on `V ⊗ ℂ`.

```lean
def VIII11M.ze : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))
```

Uses: [`ROTCM.rotL`](VERIFY.md#def-rotcm-rotl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-viii11m-isfaceof"></a>
**`VIII11M.IsFaceOf`** (line 2444). `F` is a face of the cone `T`: the zero set in `T` of a linear form that is `≥ 0` on `T`.

```lean
def VIII11M.IsFaceOf : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set E → Set E → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (F T : Set E) ↦
  ∃ (l : E →ₗ[ℝ] ℝ), (∀ z ∈ T, 0 ≤ l z) ∧ F = {z : E | z ∈ T ∧ l z = 0}
```

<a id="def-viii11m-issimp"></a>
**`VIII11M.IsSimp`** (line 2447). `T` is a simplicial cone of dimension `d`: it is spanned by `d` linearly independent vectors.

```lean
def VIII11M.IsSimp : {E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → Set E → ℕ → Prop :=
fun {E : Type} [AddCommGroup E] [_root_.Module ℝ E] (T : Set E) (d : ℕ) ↦
  ∃ (w : Fin d → E), LinearIndependent ℝ w ∧ T = ↑(Submodule.span NNReal (Set.range w))
```

<a id="def-viii11m-fanm"></a>
**`VIII11M.Fanm`** (line 2450). The fan `Fan_m`: all cones `τ(A, A')` of the linked pairs of facets, and all their faces.

```lean
def VIII11M.Fanm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((B →₀ ℝ) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {F : Set ((B →₀ ℝ) × (B →₀ ℝ)) | ∃ T ∈ VIII11M.Cns χ st m, VIII11M.IsFaceOf F T}
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11M.IsFaceOf`](#def-viii11m-isfaceof), [`VIII11M.Cns`](#def-viii11m-cns).
