# Verification guide, second part: the other statements

This file belongs to [VERIFY.md](VERIFY.md), release `milnor-fibres-v1.10`. Lean printed the statements for `milnor-fibres-v1.5`; "Status of this release" in `VERIFY.md` says how they were compared with the present files. The two files `VERIFY-OTHER.md` and `VERIFY-OTHER-2.md` have one entry for each of the 116 other rows of `MilnorFibres/CLAIMS.tsv`: printed text, Lean names, exact statements, axioms and hypotheses. The notes on each statement and the differences from the print are in `MilnorFibres/CORRESPONDENCE.md`, under the heading that the entry names. Commit and toolchain: Section 4 of `VERIFY.md`. Reproduction: Section 5 there. A Lean theorem that serves more than one entry is printed at the first one.

### 1.1 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 1.1

**Printed text.**

> An equivalence as in part (2) restricts to a homotopy equivalence between the fixed sets of each subgroup of $W\times\mu_D$, and these restrictions are compatible with the inclusions of the fixed sets. So one map from the complex to the Milnor fibre gives all these equivalences.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.FixedSetMaps.main_fixed`, file `MilnorFibres/ShortProofs/FixedSetMaps.lean`

```lean
theorem MilnorFibres.FixedSetMaps.main_fixed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 2 ≤ m)
  (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool)
  (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a) :
  ∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hQ.Lev)) (hf : N3REC.Eqv (MILROT.GG cs (m * χ.order + 2)) f),
    (∀ (H : Subgroup (MILROT.GG cs (m * χ.order + 2))),
        ∃ (e : ContinuousMap.HomotopyEquiv ↑(N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ m))) ↑(N3REC.Fx H ↥hQ.Lev)),
          e.toFun = N3REC.fxm f hf H) ∧
      ∀ (K H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hKH : K ≤ H)
        (x : ↑(N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ m)))),
        (N3REC.fxm f hf K) (MilnorFibres.FixedSetMaps.incl (HXP3T95HT.R (MILROT.Kx χ m)) hKH x) =
          MilnorFibres.FixedSetMaps.incl (↥hQ.Lev) hKH ((N3REC.fxm f hf H) x)
```

```text
'MilnorFibres.FixedSetMaps.main_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `MILROT.IsGood cs (m * χ.order + 2) Q` (named `hQ`)
  - `MILROT.IsRot χ m s a` (named `h`)

`MilnorFibres.FixedSetMaps.fixed_sets`, file `MilnorFibres/ShortProofs/FixedSetMaps.lean`

```lean
theorem MilnorFibres.FixedSetMaps.fixed_sets {G A B : Type} [Group G] [TopologicalSpace A] [TopologicalSpace B]
  [MulAction G A] [MulAction G B] (h : N3REC.GEquiv G A B) :
  ∃ (f : C(A, B)) (hf : N3REC.Eqv G f),
    (∀ (H : Subgroup G),
        ∃ (e : ContinuousMap.HomotopyEquiv ↑(N3REC.Fx H A) ↑(N3REC.Fx H B)), e.toFun = N3REC.fxm f hf H) ∧
      ∀ (K H : Subgroup G) (hKH : K ≤ H) (x : ↑(N3REC.Fx H A)),
        (N3REC.fxm f hf K) (MilnorFibres.FixedSetMaps.incl A hKH x) =
          MilnorFibres.FixedSetMaps.incl B hKH ((N3REC.fxm f hf H) x)
```

```text
'MilnorFibres.FixedSetMaps.fixed_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `N3REC.GEquiv G A B` (named `h`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.Eqv`](VERIFY.md#def-n3rec-eqv), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3REC.fxm`](VERIFY-DEFINITIONS.md#def-n3rec-fxm), [`MilnorFibres.FixedSetMaps.incl`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fixedsetmaps-incl), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv).

### 1.2 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 1.2

**Printed text.**

> The same picture with $q=\id$ has degree $D=2$, so it belongs to the level $m=0$, where the complex is the Coxeter complex of $W$ [Douvropoulos and Josuat-Vergès 2025, Remark 3.2]. It is the classical one: the unit sphere $S(V)$, which the mirrors cut into the Coxeter complex of $W$, is a retract of the quadric.
>
> For a real group this degree is $2$, and the unit sphere of $V$ is such a retract of $\{\ip xx=1\}$, as above.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RealQuadric.least_degree`, file `MilnorFibres/ShortProofs/RealQuadric.lean`

```lean
theorem MilnorFibres.RealQuadric.least_degree {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) :
  (∀ (P : MvPolynomial B ℂ),
      P.IsHomogeneous 1 →
        (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P) → P = 0) ∧
    (Nonempty B →
      ∃ (P : MvPolynomial B ℂ),
        P ≠ 0 ∧
          P.IsHomogeneous 2 ∧
            (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P) ∧
              ∀ (z : B → ℂ), (MvPolynomial.eval z) P = 2 * (LOC6Z.bil M z) z)
```

```text
'MilnorFibres.RealQuadric.least_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)

`MilnorFibres.RealQuadric.sphere_retract`, file `MilnorFibres/ShortProofs/RealQuadric.lean`

```lean
theorem MilnorFibres.RealQuadric.sphere_retract {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) :
  ∃ (H : ℝ → (B → ℂ) → B → ℂ),
    ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ MilnorFibres.RealQuadric.Quad M) ∧
      (∀ t ∈ Set.Icc 0 1, ∀ x ∈ MilnorFibres.RealQuadric.Quad M, H t x ∈ MilnorFibres.RealQuadric.Quad M) ∧
        (∀ x ∈ MilnorFibres.RealQuadric.Quad M, H 1 x = x) ∧
          (∀ x ∈ MilnorFibres.RealQuadric.Quad M, H 0 x ∈ MilnorFibres.RealQuadric.RealSphere M) ∧
            (∀ t ∈ Set.Icc 0 1, ∀ x ∈ MilnorFibres.RealQuadric.RealSphere M, H t x = x) ∧
              (∀ (w : W) (t : ℝ) (x : B → ℂ), H t ((LINEZ.gC cs w) x) = (LINEZ.gC cs w) (H t x)) ∧
                (∀ (t : ℝ) (x : B → ℂ), H t (-x) = -H t x) ∧
                  ∀ (t : ℝ) (x : B → ℂ), H t (MILROT.cjv x) = MILROT.cjv (H t x)
```

```text
'MilnorFibres.RealQuadric.sphere_retract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)

`MilnorFibres.SphereComplex.sphere_complex`, file `MilnorFibres/ShortProofs/SphereComplex.lean`

```lean
theorem MilnorFibres.SphereComplex.sphere_complex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  ∃ (V : Type) (x : Fintype V) (x_1 : DecidableEq V) (x_2 : MulAction (MILROT.GG cs 2) V) (L : Finset (Finset V)) (x_3
    : N3REC.GInv (MILROT.GG cs 2) L) (ρ : V → B → ℂ) (e : HXP3T95HT.R L ≃ₜ ↑(MilnorFibres.RealQuadric.RealSphere M)),
    F1.IsComplex L ∧
      Function.Injective ρ ∧
        (∀ (g : MILROT.GG cs 2) (v : V), ρ (g • v) = g • ρ v) ∧
          (∀ (g : MILROT.GG cs 2) (x_4 : HXP3T95HT.R L), ↑(e (g • x_4)) = g • ↑(e x_4)) ∧
            ∀ (x_4 : HXP3T95HT.R L), ∃ (r : ℝ), 0 < r ∧ ↑(e x_4) = r • ∑ v : V, ↑x_4 v • ρ v
```

```text
'MilnorFibres.SphereComplex.sphere_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`MilnorFibres.CoxeterSphere.coxeter_sphere`, file `MilnorFibres/ShortProofs/CoxeterSphere.lean`

```lean
theorem MilnorFibres.CoxeterSphere.coxeter_sphere {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  (∃ (V : Type) (x : Fintype V) (x_1 : DecidableEq V) (x_2 : MulAction (MILROT.GG cs 2) V) (L : Finset (Finset V))
      (x_3 : N3REC.GInv (MILROT.GG cs 2) L) (ρ : V → B → ℂ) (e :
      HXP3T95HT.R L ≃ₜ ↑(MilnorFibres.RealQuadric.RealSphere M)),
      F1.IsComplex L ∧
        Function.Injective ρ ∧
          (∀ (g : MILROT.GG cs 2) (v : V), ρ (g • v) = g • ρ v) ∧
            (∀ (g : MILROT.GG cs 2) (x_4 : HXP3T95HT.R L), ↑(e (g • x_4)) = g • ↑(e x_4)) ∧
              (∀ (x_4 : HXP3T95HT.R L), ∃ (r : ℝ), 0 < r ∧ ↑(e x_4) = r • ∑ v : V, ↑x_4 v • ρ v) ∧
                (∃ (ω : B → B →₀ ℝ),
                    (∀ (i j : B),
                        ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot j)) (ω i) = if j = i then 1 else 0) ∧
                      Set.range ρ =
                        {z : B → ℂ |
                          ∃ (w : W) (i : B),
                            z = CLFOLDOPP.cv (((F16.CoxeterSystem.geometricRepresentation cs) w) (ω i))}) ∧
                  (∀ (s : Finset V),
                      s ∈ L ↔
                        ∃ (w : W),
                          ∀ v ∈ s,
                            ∀ (i : B),
                              0 ≤
                                ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i))
                                  (MilnorFibres.RealQuadric.reV ((LINEZ.gC cs w) (ρ v)))) ∧
                    ∀ (x y : HXP3T95HT.R L),
                      (∀ (v : V), ↑x v = 0 ↔ ↑y v = 0) ↔
                        ∀ b ∈ F16.roots cs,
                          SignType.sign
                              (((F16.CoxeterMatrix.geometricForm M) b) (MilnorFibres.RealQuadric.reV ↑(e x))) =
                            SignType.sign
                              (((F16.CoxeterMatrix.geometricForm M) b) (MilnorFibres.RealQuadric.reV ↑(e y)))) ∧
    ∃ (H : ℝ → (B → ℂ) → B → ℂ),
      ContinuousOn (Function.uncurry H) (Set.Icc 0 1 ×ˢ MilnorFibres.RealQuadric.Quad M) ∧
        (∀ t ∈ Set.Icc 0 1,
            ∀ x ∈ MilnorFibres.RealQuadric.Quad M,
              H t x ∈ MilnorFibres.RealQuadric.Quad M ∧
                ∃ (r : ℝ),
                  0 < r ∧
                    H t x =
                      r •
                        (CLFOLDOPP.cv (MilnorFibres.RealQuadric.reV x) +
                          Complex.I • CLFOLDOPP.cv (t • MilnorFibres.RealQuadric.imV x))) ∧
          (∀ x ∈ MilnorFibres.RealQuadric.Quad M, H 1 x = x) ∧
            (∀ x ∈ MilnorFibres.RealQuadric.Quad M, H 0 x ∈ MilnorFibres.RealQuadric.RealSphere M) ∧
              (∀ t ∈ Set.Icc 0 1, ∀ x ∈ MilnorFibres.RealQuadric.RealSphere M, H t x = x) ∧
                (∀ (w : W) (t : ℝ) (x : B → ℂ), H t ((LINEZ.gC cs w) x) = (LINEZ.gC cs w) (H t x)) ∧
                  (∀ (t : ℝ) (x : B → ℂ), H t (-x) = -H t x) ∧
                    ∀ (t : ℝ) (x : B → ℂ), H t (MILROT.cjv x) = MILROT.cjv (H t x)
```

```text
'MilnorFibres.CoxeterSphere.coxeter_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

Definitions of the project in these statements: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`LOC6Z.bil`](VERIFY-DEFINITIONS.md#def-loc6z-bil), [`MilnorFibres.RealQuadric.Quad`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realquadric-quad), [`MilnorFibres.RealQuadric.RealSphere`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realquadric-realsphere), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`F1.IsComplex`](VERIFY.md#def-f1-iscomplex), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`MilnorFibres.RealQuadric.reV`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realquadric-rev), [`F16.roots`](VERIFY.md#def-f16-roots), [`MilnorFibres.RealQuadric.imV`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realquadric-imv).

### 1.2 (after), text: every good form, also in the abstract

Heading in `CORRESPONDENCE.md`: Text after Theorem 1.2: every good form

**Printed text.**

> The complex is also a retract of the Milnor fibres of the other good forms. Let $Q$ be any good form, and let $m$ be even, or let $m\ge1$ be odd and $W$ of type $A_n$, $B_n$, $D_n$, $H_3$ or $I_2(k)$. Then the fibre $\{Q=1\}$ contains a closed $W\times\mu_D$-stable subset that is $W\times\mu_D$-homeomorphic to $|\CPF^{(m)}(W)|$ and is a strong deformation retract of the fibre by a homotopy that commutes with $W\times\mu_D$. For even $m$ this follows from Theorems 4.1(4) and 6.2, and for odd $m$ it is Corollary 8.2.
>
> At even levels for all groups, and at odd levels for all but the five exceptional groups of rank at least four, each such fibre retracts equivariantly onto a copy of the complex.

**Status:** proved. **Assumptions:** none; even_every_form is for even m and all W, retract_families is for odd m >= 1 and the listed types.

`MilnorFibres.EvenEveryForm.even_every_form`, file `MilnorFibres/ShortProofs/EvenEveryForm.lean`

```lean
theorem MilnorFibres.EvenEveryForm.even_every_form {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 0 < m)
  (he : Even m) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      (∃! a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m), MILROT.IsRot χ m s a) ∧
        ∀ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
          ∃ (A : Set ↥hQ.Lev),
            IsClosed A ∧
              (∀ (g : MILROT.GG cs (m * χ.order + 2)), ∀ y ∈ A, g • y ∈ A) ∧
                (∃ (e : HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ ↑A),
                    ∀ (g : MILROT.GG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                      ↑(e (g • t)) = g • ↑(e t)) ∧
                  ∃ (H : C(↑unitInterval × ↥hQ.Lev, ↥hQ.Lev)),
                    (∀ (y : ↥hQ.Lev), H (0, y) = y) ∧
                      (∀ (y : ↥hQ.Lev), H (1, y) ∈ A) ∧
                        (∀ (t : ↑unitInterval), ∀ y ∈ A, H (t, y) = y) ∧
                          ∀ (g : MILROT.GG cs (m * χ.order + 2)) (t : ↑unitInterval) (y : ↥hQ.Lev),
                            H (t, g • y) = g • H (t, y)
```

```text
'MilnorFibres.EvenEveryForm.even_every_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `0 < m` and `Even m`

`LV1.RetractLevelOne.retract_families`: see Corollary 8.2 in [VERIFY.md](VERIFY.md).

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r).

### 1.3, example

Heading in `CORRESPONDENCE.md`: Example 1.3

**Printed text.**

> Let $W=\mathfrak S_3$ and $m=2$. Then $n=2$, $h=3$ and $D=8$. The complex $\CPF^{(2)}(W)$ is a graph with $24$ vertices and $72$ edges. A good form is here a $W$-invariant product of $8$ pairwise nonproportional linear forms in two variables, and its Milnor fibre is a surface of genus $21$ with $8$ punctures. Indeed, for a good form $Q$ the closure of $\{Q=1\}$ in the projective plane is the smooth curve $Q(z_1,z_2)=z_0^8$ of degree $8$, whose genus is $\frac12\cdot7\cdot6=21$ [Hitchin 2009, Theorem 23], and it has $8$ points with $z_0=0$. The complex and the fibre have the Euler characteristic $-48$ and are homotopy equivalent to a wedge of $49$ circles. By Theorem 1.2 the graph is a deformation retract of the surface for a particular good form $P$.
>
> This is easiest to see in the quotients by $\mu_8$. Let $(z_1,z_2)$ be coordinates of $\VC$ with $z_2=\overline{z_1}$ on $V$ in which the reflections are $(z_1,z_2)\mapsto(\xi z_2,\xi^{-1}z_1)$, $\xi^3=1$. Then
> \[
> q=(z_1^4+2z_1z_2^3,\ z_2^4+2z_1^3z_2)
> \]
> has the properties of Theorem 1.2, and $P$ is a positive multiple of the product $(z_1^4+2z_1z_2^3)(z_2^4+2z_1^3z_2)$ of its two components. The ratio $t=z_1/z_2$ identifies the quotient $\{P=1\}/\mu_8$ with the sphere $\C\cup\{\infty\}$ without the $8$ zeros of $P$, which are $t=0$, $t=\infty$ and the solutions of $t^3=-2$ and of $t^3=-\frac12$. A point of $\{P=1\}$ is in $Z$ if the two components of $q$ are conjugate. On $\{P=1\}$ their product is a positive constant, so this means that they have the same absolute value. Hence the quotient of the complex is the set
> \[
> |t^4+2t|=|2t^3+1| .
> \]
> Figure 1 shows it. It is a graph with the $3$ vertices $t^3=1$ and with $9$ edges, and it divides the sphere into $8$ discs with one zero of $P$ in each. So the punctured sphere retracts by deformation onto the graph, and this deformation lifts to the surface.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RankTwoComplex.complex_graph`, file `MilnorFibres/ShortProofs/RankTwoComplex.lean`

```lean
theorem MilnorFibres.RankTwoComplex.complex_graph :
  Nat.card MilnorFibres.RankTwoComplex.Vertex = 24 ∧
    (∀ (s : ℤ), MilnorFibres.RankTwoComplex.Facets s = MilnorFibres.RankTwoComplex.Facets 0) ∧
      (MilnorFibres.RankTwoComplex.Facets 0).ncard = 72 ∧
        (∀ A ∈ MilnorFibres.RankTwoComplex.Facets 0, A.ncard = 2) ∧
          (∀ (v : MilnorFibres.RankTwoComplex.Vertex), ∃ A ∈ MilnorFibres.RankTwoComplex.Facets 0, v ∈ A) ∧
            ↑(Nat.card MilnorFibres.RankTwoComplex.Vertex) - ↑(MilnorFibres.RankTwoComplex.Facets 0).ncard = -48
```

```text
'MilnorFibres.RankTwoComplex.complex_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none.

`MilnorFibres.RankTwoForm.form_and_types`, file `MilnorFibres/ShortProofs/RankTwoForm.lean`

```lean
theorem MilnorFibres.RankTwoForm.form_and_types :
  (∀ (P : MvPolynomial (Fin 2) ℂ),
      (P.IsHomogeneous 8 ∧
          ∀ (x : MilnorFibres.RankTwoForm.V2),
            fderiv ℂ (fun (z : MilnorFibres.RankTwoForm.V2) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0) ↔
        ∃ (a : Fin 8 → MilnorFibres.RankTwoForm.V2),
          (∀ (i j : Fin 8), i ≠ j → MilnorFibres.RankTwoForm.det (a i) (a j) ≠ 0) ∧
            P = ∏ i : Fin 8, MilnorFibres.RankTwoForm.lin (a i)) ∧
    (∀ (P : MvPolynomial (Fin 2) ℂ),
        P.IsHomogeneous 8 →
          (∀ (x : MilnorFibres.RankTwoForm.V2),
              fderiv ℂ (fun (z : MilnorFibres.RankTwoForm.V2) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0) →
            (∀ (x : Fin 3 → ℂ),
                (MvPolynomial.eval x) (MilnorFibres.RankTwoForm.curve 8 P) =
                  (MvPolynomial.eval ![x 0, x 1]) P - x 2 ^ 8) ∧
              (∀ (x : Fin 3 → ℂ),
                  (∀ (i : Fin 3),
                      (MvPolynomial.eval x) ((MvPolynomial.pderiv i) (MilnorFibres.RankTwoForm.curve 8 P)) = 0) →
                    x = 0) ∧
                (MilnorFibres.RankTwoForm.zeros P).ncard = 8 ∧
                  (8 - 1) * (8 - 2) / 2 = 21 ∧
                    49 = 2 * 21 + 8 - 1 ∧
                      Nonempty
                        (ContinuousMap.HomotopyEquiv
                          { z : MilnorFibres.RankTwoForm.V2 // (MvPolynomial.eval z) P = 1 } (N3REC.Wdg 49 1))) ∧
      ∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
        (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
        (∀ (i : B), i = a ∨ i = b) →
          M.M a b = 3 →
            2 * χ.order + 2 = 8 ∧
              Nonempty (ContinuousMap.HomotopyEquiv (HXP3T95HT.R (MILROT.Kx χ 2)) (N3REC.Wdg 49 1))
```

```text
'MilnorFibres.RankTwoForm.form_and_types' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.RankTwoEuler.euler_48`, file `MilnorFibres/ShortProofs/EulerFibre.lean`

```lean
theorem MilnorFibres.RankTwoEuler.euler_48 :
  (∀ (P : MvPolynomial (Fin 2) ℂ),
      P.IsHomogeneous 8 →
        (∀ (x : MilnorFibres.RankTwoForm.V2),
            fderiv ℂ (fun (z : MilnorFibres.RankTwoForm.V2) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0) →
          (∀ (n : ℕ),
              Module.Finite ℤ
                ↑(MilnorFibres.RankTwoEuler.Hn n
                    { z : MilnorFibres.RankTwoForm.V2 // (MvPolynomial.eval z) P = 1 })) ∧
            Module.finrank ℤ
                  ↑(MilnorFibres.RankTwoEuler.Hn 0
                      { z : MilnorFibres.RankTwoForm.V2 // (MvPolynomial.eval z) P = 1 }) =
                1 ∧
              Module.finrank ℤ
                    ↑(MilnorFibres.RankTwoEuler.Hn 1
                        { z : MilnorFibres.RankTwoForm.V2 // (MvPolynomial.eval z) P = 1 }) =
                  49 ∧
                (∀ (n : ℕ),
                    2 ≤ n →
                      Subsingleton
                        ↑(MilnorFibres.RankTwoEuler.Hn n
                            { z : MilnorFibres.RankTwoForm.V2 // (MvPolynomial.eval z) P = 1 })) ∧
                  MilnorFibres.RankTwoEuler.eulerChar
                      { z : MilnorFibres.RankTwoForm.V2 // (MvPolynomial.eval z) P = 1 } =
                    -48) ∧
    ∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
      (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (a b : B),
      (∀ (i : B), i = a ∨ i = b) →
        M.M a b = 3 → MilnorFibres.RankTwoEuler.eulerChar (HXP3T95HT.R (MILROT.Kx χ 2)) = -48
```

```text
'MilnorFibres.RankTwoEuler.euler_48' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.RankTwoQuotient.quotient_picture`, file `MilnorFibres/ShortProofs/RankTwoQuotient.lean`

```lean
theorem MilnorFibres.RankTwoQuotient.quotient_picture {c : ℝ} (hc : 0 < c) :
  ((∀ (ξ : ℂ),
        ξ ^ 3 = 1 →
          ∀ (z : MilnorFibres.RankTwoQuotient.V2),
            MilnorFibres.RankTwoQuotient.q (MilnorFibres.RankTwoQuotient.refl ξ z) =
              MilnorFibres.RankTwoQuotient.refl ξ (MilnorFibres.RankTwoQuotient.q z)) ∧
      (∀ (r : ℂ) (z : MilnorFibres.RankTwoQuotient.V2),
          MilnorFibres.RankTwoQuotient.q (r • z) = r ^ 4 • MilnorFibres.RankTwoQuotient.q z) ∧
        (∀ z ∈ MilnorFibres.RankTwoQuotient.V, MilnorFibres.RankTwoQuotient.q z ∈ MilnorFibres.RankTwoQuotient.V) ∧
          ∀ (z : MilnorFibres.RankTwoQuotient.V2), MilnorFibres.RankTwoQuotient.q z = 0 ↔ z = 0) ∧
    ((∀ (z : MilnorFibres.RankTwoQuotient.V2),
          MilnorFibres.RankTwoQuotient.P c z = ↑c * ((z.1 ^ 4 + 2 * z.1 * z.2 ^ 3) * (z.2 ^ 4 + 2 * z.1 ^ 3 * z.2))) ∧
        (∀ (r : ℂ) (z : MilnorFibres.RankTwoQuotient.V2),
            MilnorFibres.RankTwoQuotient.P c (r • z) = r ^ 8 * MilnorFibres.RankTwoQuotient.P c z) ∧
          (∀ (ξ : ℂ),
              ξ ^ 3 = 1 →
                ∀ (z : MilnorFibres.RankTwoQuotient.V2),
                  MilnorFibres.RankTwoQuotient.P c (MilnorFibres.RankTwoQuotient.refl ξ z) =
                    MilnorFibres.RankTwoQuotient.P c z) ∧
            ∀ (z : MilnorFibres.RankTwoQuotient.V2), fderiv ℂ (MilnorFibres.RankTwoQuotient.P c) z = 0 ↔ z = 0) ∧
      (MilnorFibres.RankTwoQuotient.Zer.ncard = 8 ∧
          ∀ (z : MilnorFibres.RankTwoQuotient.V2),
            z ≠ 0 →
              (MilnorFibres.RankTwoQuotient.P c z = 0 ↔
                MilnorFibres.RankTwoQuotient.ratio z ∈ MilnorFibres.RankTwoQuotient.Zer)) ∧
        (∃ (e : Quotient (MilnorFibres.RankTwoQuotient.orb c) ≃ₜ ↑MilnorFibres.RankTwoQuotient.Zerᶜ),
            ∀ (z : MilnorFibres.RankTwoQuotient.Fib c), ↑(e ⟦z⟧) = ↑((↑z).1 / (↑z).2)) ∧
          (∀ (z : MilnorFibres.RankTwoQuotient.Fib c),
              (MilnorFibres.RankTwoQuotient.q ↑z ∈ MilnorFibres.RankTwoQuotient.V ↔
                  ‖(MilnorFibres.RankTwoQuotient.q ↑z).1‖ = ‖(MilnorFibres.RankTwoQuotient.q ↑z).2‖) ∧
                (‖(MilnorFibres.RankTwoQuotient.q ↑z).1‖ = ‖(MilnorFibres.RankTwoQuotient.q ↑z).2‖ ↔
                  ‖((↑z).1 / (↑z).2) ^ 4 + 2 * ((↑z).1 / (↑z).2)‖ = ‖2 * ((↑z).1 / (↑z).2) ^ 3 + 1‖)) ∧
            (fun (z : MilnorFibres.RankTwoQuotient.Fib c) ↦ (↑z).1 / (↑z).2) ''
                {z : MilnorFibres.RankTwoQuotient.Fib c |
                  MilnorFibres.RankTwoQuotient.q ↑z ∈ MilnorFibres.RankTwoQuotient.V} =
              {t : ℂ | ‖t ^ 4 + 2 * t‖ = ‖2 * t ^ 3 + 1‖}
```

```text
'MilnorFibres.RankTwoQuotient.quotient_picture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `0 < c` (named `hc`)

`MilnorFibres.RankTwoGraph.graph`, file `MilnorFibres/ShortProofs/RankTwoGraph.lean`

```lean
theorem MilnorFibres.RankTwoGraph.graph :
  ({t : ℂ | t ^ 3 = 1}.ncard = 3 ∧ {t : ℂ | t ^ 3 = 1} ⊆ MilnorFibres.RankTwoGraph.Gam) ∧
    (∀ (e : Fin 3 × Fin 3),
        Continuous (MilnorFibres.RankTwoGraph.gam e) ∧
          Set.InjOn (MilnorFibres.RankTwoGraph.gam e) (Set.Icc 0 1) ∧
            MilnorFibres.RankTwoGraph.gam e 0 ^ 3 = 1 ∧
              MilnorFibres.RankTwoGraph.gam e 1 ^ 3 = 1 ∧
                ∀ x ∈ Set.Ioo 0 1, MilnorFibres.RankTwoGraph.gam e x ^ 3 ≠ 1) ∧
      (∀ (e e' : Fin 3 × Fin 3),
          ∀ x ∈ Set.Ioo 0 1,
            ∀ x' ∈ Set.Ioo 0 1,
              MilnorFibres.RankTwoGraph.gam e x = MilnorFibres.RankTwoGraph.gam e' x' → e = e' ∧ x = x') ∧
        MilnorFibres.RankTwoGraph.Gam =
          {t : ℂ | t ^ 3 = 1} ∪ ⋃ (e : Fin 3 × Fin 3), MilnorFibres.RankTwoGraph.gam e '' Set.Ioo 0 1
```

```text
'MilnorFibres.RankTwoGraph.graph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.RankTwoDiscs.discs`, file `MilnorFibres/ShortProofs/RankTwoDiscs.lean`

```lean
theorem MilnorFibres.RankTwoDiscs.discs :
  ∃ (D : Fin 8 → Set (OnePoint ℂ)),
    (∀ (i : Fin 8), IsOpen (D i)) ∧
      (∀ (i j : Fin 8), i ≠ j → Disjoint (D i) (D j)) ∧
        ⋃ (i : Fin 8), D i = ((fun (t : ℂ) ↦ ↑t) '' MilnorFibres.RankTwoGraph.Gam)ᶜ ∧
          (∀ (i : Fin 8), Nonempty (↑(D i) ≃ₜ ↑(Metric.ball 0 1))) ∧
            ∀ (i : Fin 8), ∃! x : OnePoint ℂ, x ∈ D i ∧ x ∈ MilnorFibres.RankTwoQuotient.Zer
```

```text
'MilnorFibres.RankTwoDiscs.discs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.RankTwoEven.even_picture`, file `MilnorFibres/ShortProofs/RankTwoEven.lean`

```lean
theorem MilnorFibres.RankTwoEven.even_picture {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {a b : B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hB : ∀ (i : B), i = a ∨ i = b)
  (h3 : M.M a b = 3) :
  ∃ (E : (B → ℂ) ≃L[ℂ] MilnorFibres.RankTwoQuotient.V2) (p : B → MvPolynomial B ℂ) (ξ : ℂ),
    (∀ (z : B → ℂ), (∀ (i : B), (z i).im = 0) ↔ E z ∈ MilnorFibres.RankTwoQuotient.V) ∧
      (∀ (z : B → ℂ), E ((LINEZ.gC cs (cs.simple a)) z) = MilnorFibres.RankTwoQuotient.refl 1 (E z)) ∧
        (ξ ^ 3 = 1 ∧ ∀ (z : B → ℂ), E ((LINEZ.gC cs (cs.simple b)) z) = MilnorFibres.RankTwoQuotient.refl ξ (E z)) ∧
          (∀ (z : B → ℂ), (E fun (i : B) ↦ (MvPolynomial.eval z) (p i)) = MilnorFibres.RankTwoQuotient.q (E z)) ∧
            (∀ (z : B → ℂ), (MvPolynomial.eval z) (EVMIL.sqQ M p) = MilnorFibres.RankTwoQuotient.P 1 (E z)) ∧
              MilnorFibres.EvenLevels.Properties cs χ 2 p ∧
                (∃ (H : C(↑unitInterval × MilnorFibres.RankTwoQuotient.Fib 1, MilnorFibres.RankTwoQuotient.Fib 1)) (K
                    : C(↑unitInterval × ↑MilnorFibres.RankTwoQuotient.Zerᶜ, ↑MilnorFibres.RankTwoQuotient.Zerᶜ)),
                    ((∀ (z : MilnorFibres.RankTwoQuotient.Fib 1), H (0, z) = z) ∧
                        (∀ (z : MilnorFibres.RankTwoQuotient.Fib 1),
                            MilnorFibres.RankTwoQuotient.q ↑(H (1, z)) ∈ MilnorFibres.RankTwoQuotient.V) ∧
                          ∀ (t : ↑unitInterval) (z : MilnorFibres.RankTwoQuotient.Fib 1),
                            MilnorFibres.RankTwoQuotient.q ↑z ∈ MilnorFibres.RankTwoQuotient.V → H (t, z) = z) ∧
                      ((∀ (s : ↑MilnorFibres.RankTwoQuotient.Zerᶜ), K (0, s) = s) ∧
                          (∀ (s : ↑MilnorFibres.RankTwoQuotient.Zerᶜ), MilnorFibres.RankTwoEven.OnGraph (K (1, s))) ∧
                            ∀ (t : ↑unitInterval) (s : ↑MilnorFibres.RankTwoQuotient.Zerᶜ),
                              MilnorFibres.RankTwoEven.OnGraph s → K (t, s) = s) ∧
                        ∀ (t : ↑unitInterval) (z : MilnorFibres.RankTwoQuotient.Fib 1),
                          MilnorFibres.RankTwoQuotient.tm one_pos (H (t, z)) =
                            K (t, MilnorFibres.RankTwoQuotient.tm one_pos z)) ∧
                  ∀ (s : Bool) (α : MulAction (PLDIH.DG cs (2 * χ.order + 2)) (MILROT.VT χ 2))
                    (h : PLDIH.IsDih χ 2 s α),
                    ∃ (f :
                      C(HXP3T95HT.R (MILROT.Kx χ 2),
                        { s : ↑MilnorFibres.RankTwoQuotient.Zerᶜ // MilnorFibres.RankTwoEven.OnGraph s })),
                      Topology.IsQuotientMap ⇑f ∧
                        ∀ (x y : HXP3T95HT.R (MILROT.Kx χ 2)),
                          f x = f y ↔ ∃ (i : ZMod (2 * χ.order + 2)), y = (1, DihedralGroup.r i) • x
```

```text
'MilnorFibres.RankTwoEven.even_picture' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.GenusOfSurface.genus_twentyone`, file `MilnorFibres/ShortProofs/GenusOfSurface.lean`

```lean
theorem MilnorFibres.GenusOfSurface.genus_twentyone {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b)
  (h3 : M.M a b = 3) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs 8 Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs 8 Q),
      ∃ (j : ↥hQ.Lev → MilnorFibres.GenusOfSurface.Plane),
        Topology.IsEmbedding j ∧
          (∀ (z : ↥hQ.Lev), ∃ (h : ![↑z a, ↑z b, 1] ≠ 0), j z = Projectivization.mk ℂ ![↑z a, ↑z b, 1] h) ∧
            closure (Set.range j) =
                MilnorFibres.GenusOfSurface.planeCurve
                  (MilnorFibres.RankTwoForm.curve 8
                    ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q)) ∧
              (MilnorFibres.RankTwoForm.curve 8
                      ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q)).IsHomogeneous
                  8 ∧
                (∀ (x : Fin 3 → ℂ),
                    (∀ (i : Fin 3),
                        (MvPolynomial.eval x)
                            ((MvPolynomial.pderiv i)
                              (MilnorFibres.RankTwoForm.curve 8
                                ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q))) =
                          0) →
                      x = 0) ∧
                  IsCompact (closure (Set.range j)) ∧
                    IsConnected (closure (Set.range j)) ∧
                      MilnorFibres.GenusOfSurface.HasGenus (↑(closure (Set.range j))) 21 ∧
                        Set.range j = closure (Set.range j) \ MilnorFibres.GenusOfSurface.infinity ∧
                          (closure (Set.range j) ∩ MilnorFibres.GenusOfSurface.infinity).ncard = 8
```

```text
'MilnorFibres.GenusOfSurface.genus_twentyone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.ClosedSurface.closed_surface`, file `MilnorFibres/ShortProofs/ClosedSurface.lean`

```lean
theorem MilnorFibres.ClosedSurface.closed_surface {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b)
  (h3 : M.M a b = 3) (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs 8 Q) :
  ∃ (j : ↥hQ.Lev → MilnorFibres.GenusOfSurface.Plane),
    Topology.IsEmbedding j ∧
      (∀ (z : ↥hQ.Lev), ∃ (h : ![↑z a, ↑z b, 1] ≠ 0), j z = Projectivization.mk ℂ ![↑z a, ↑z b, 1] h) ∧
        (∃ (A : ChartedSpace ℂ ↑(closure (Set.range j))),
            MilnorFibres.ClosedSurface.IsClosedRiemannSurface (↑(closure (Set.range j))) A) ∧
          closure (Set.range j) =
              MilnorFibres.GenusOfSurface.planeCurve
                (MilnorFibres.RankTwoForm.curve 8
                  ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q)) ∧
            MilnorFibres.GenusOfSurface.HasGenus (↑(closure (Set.range j))) 21 ∧
              Set.range j = closure (Set.range j) \ MilnorFibres.GenusOfSurface.infinity ∧
                (closure (Set.range j) ∩ MilnorFibres.GenusOfSurface.infinity).ncard = 8
```

```text
'MilnorFibres.ClosedSurface.closed_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)
  - `MILROT.IsGood cs 8 Q` (named `hQ`)

`MilnorFibres.ClosedSurface.smooth_curve`, file `MilnorFibres/ShortProofs/ClosedSurface.lean`

```lean
theorem MilnorFibres.ClosedSurface.smooth_curve {F : MvPolynomial (Fin 3) ℂ} {D : ℕ} (hF : F.IsHomogeneous D) (hD : 1 ≤ D)
  (hcr :
    ∀ (x : MilnorFibres.ClosedSurface.C3),
      (∀ (i : Fin 3), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) F) = 0) → x = 0)
  (hcon : IsConnected (MilnorFibres.GenusOfSurface.planeCurve F)) :
  ∃ (A : ChartedSpace ℂ ↑(MilnorFibres.GenusOfSurface.planeCurve F)),
    ChartedSpace.atlas =
        {e : OpenPartialHomeomorph ↑(MilnorFibres.GenusOfSurface.planeCurve F) ℂ |
          MilnorFibres.ClosedSurface.Nice F e} ∧
      MilnorFibres.ClosedSurface.IsClosedRiemannSurface (↑(MilnorFibres.GenusOfSurface.planeCurve F)) A
```

```text
'MilnorFibres.ClosedSurface.smooth_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `F.IsHomogeneous D` (named `hF`)
  - `1 ≤ D` (named `hD`)
  - `∀ (x : MilnorFibres.ClosedSurface.C3), (∀ (i : Fin 3), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) F) = 0) → x = 0` (named `hcr`)
  - `IsConnected (MilnorFibres.GenusOfSurface.planeCurve F)` (named `hcon`)

`MilnorFibres.PlaceLink.place_link`, file `MilnorFibres/ShortProofs/PlaceLink.lean`

```lean
theorem MilnorFibres.PlaceLink.place_link {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {a b : B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hB : ∀ (i : B), i = a ∨ i = b) (h3 : M.M a b = 3) :
  ∃ (φ : MilnorFibres.RankTwoComplex.Vertex ≃ MILROT.VT χ 2) (e : W →* Equiv.Perm (Fin 3)),
    Function.Bijective ⇑e ∧
      (∀ (s : Finset (MILROT.VT χ 2)), s ∈ MILROT.Kx χ 2 ↔ ∃ A ∈ MilnorFibres.RankTwoComplex.Facets 0, ↑s ⊆ ⇑φ '' A) ∧
        (∀ (w u : W) (t : ℤ),
            R3EVEN.fuAct cs w
                (MILROT.vv
                  (φ
                    (MilnorFibres.RankTwoComplex.mk
                      ⟨(t, MilnorFibres.RankTwoComplex.act (e u) (MilnorFibres.RankTwoComplex.l t)),
                        Exists.intro (e u) rfl⟩))) =
              MILROT.vv
                (φ
                  (MilnorFibres.RankTwoComplex.mk
                    ⟨(t, MilnorFibres.RankTwoComplex.act (e w * e u) (MilnorFibres.RankTwoComplex.l t)),
                      Exists.intro (e w * e u) rfl⟩))) ∧
          ∀ (u : W) (t : ℤ),
            R3EVEN.fuR χ 2
                (MILROT.vv
                  (φ
                    (MilnorFibres.RankTwoComplex.mk
                      ⟨(t, MilnorFibres.RankTwoComplex.act (e u) (MilnorFibres.RankTwoComplex.l t)),
                        Exists.intro (e u) rfl⟩))) =
              MILROT.vv
                (φ
                  (MilnorFibres.RankTwoComplex.mk
                    ⟨(t + 3, MilnorFibres.RankTwoComplex.act (e u) (MilnorFibres.RankTwoComplex.l (t + 3))),
                      Exists.intro (e u) rfl⟩))
```

```text
'MilnorFibres.PlaceLink.place_link' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.PlaceLink.complex_counts`, file `MilnorFibres/ShortProofs/PlaceLink.lean`

```lean
theorem MilnorFibres.PlaceLink.complex_counts {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {a b : B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hB : ∀ (i : B), i = a ∨ i = b)
  (h3 : M.M a b = 3) :
  (Fintype.card B = 2 ∧ χ.order = 3 ∧ 2 * χ.order + 2 = 8) ∧
    (∀ s ∈ MILROT.Kx χ 2, s.card ≤ 2) ∧
      Fintype.card (MILROT.VT χ 2) = 24 ∧
        {s : Finset (MILROT.VT χ 2) | s ∈ MILROT.Kx χ 2 ∧ s.card = 2}.ncard = 72 ∧
          (∀ (v : MILROT.VT χ 2), ∃ s ∈ MILROT.Kx χ 2, s.card = 2 ∧ v ∈ s) ∧
            ↑(Fintype.card (MILROT.VT χ 2)) - ↑{s : Finset (MILROT.VT χ 2) | s ∈ MILROT.Kx χ 2 ∧ s.card = 2}.ncard =
                -48 ∧
              ∃ (q : B → MvPolynomial B ℂ), MilnorFibres.EvenLevels.Properties cs χ 2 q
```

```text
'MilnorFibres.PlaceLink.complex_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.TypeATwo.isRefl_iff`, file `MilnorFibres/ShortProofs/TypeATwo.lean`

```lean
theorem MilnorFibres.TypeATwo.isRefl_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {a b : B} {hB : ∀ (i : B), i = a ∨ i = b} {hab : a ≠ b} {cs : CoxeterSystem M W} (h3 : M.M a b = 3) (w : W) :
  cs.IsReflection w ↔ ∃ (ξ : ℂ), ξ ^ 3 = 1 ∧ MilnorFibres.TypeATwo.Rf hB hab cs w ξ
```

```text
'MilnorFibres.TypeATwo.isRefl_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.PlaneCurveHomology.curve_homology`, file `MilnorFibres/ShortProofs/PlaneCurveHomology.lean`

```lean
theorem MilnorFibres.PlaneCurveHomology.curve_homology {k : Type} [CommRing k] [IsDomain k] [IsPrincipalIdealRing k]
  [CharZero k] {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial (Fin 2) ℂ} (hP : P.IsHomogeneous d)
  (hs :
    ∀ (x : MilnorFibres.RankTwoForm.V2),
      fderiv ℂ (fun (z : MilnorFibres.RankTwoForm.V2) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0) :
  Module.Free k
      ↑(MilnorFibres.HomologyOfCovers.Hh k 1
          ↑(MilnorFibres.GenusOfSurface.planeCurve (MilnorFibres.RankTwoForm.curve d P))) ∧
    Module.finrank k
        ↑(MilnorFibres.HomologyOfCovers.Hh k 1
            ↑(MilnorFibres.GenusOfSurface.planeCurve (MilnorFibres.RankTwoForm.curve d P))) =
      (d - 1) * (d - 2)
```

```text
'MilnorFibres.PlaneCurveHomology.curve_homology' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `IsDomain k` (instance)
  - `IsPrincipalIdealRing k` (instance)
  - `CharZero k` (instance)
  - `2 ≤ d` (named `hd`)
  - `P.IsHomogeneous d` (named `hP`)
  - `∀ (x : MilnorFibres.RankTwoForm.V2), fderiv ℂ (fun (z : MilnorFibres.RankTwoForm.V2) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0` (named `hs`)

`MilnorFibres.AuditSolution.homology_of_curve`, file `AuditExtra/SolutionFaces.lean`

```lean
theorem MilnorFibres.AuditSolution.homology_of_curve : MilnorFibres.ChallengeFaces.Homology_of_curve
```

```text
'MilnorFibres.AuditSolution.homology_of_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - those in the definition of `Homology_of_curve` below

The definition of `AuditExtra/ChallengeFaces.lean` that `homology_of_curve` proves:

```lean
def MilnorFibres.ChallengeFaces.Homology_of_curve : Prop :=
∀ (k : Type) [inst : CommRing k] [IsDomain k] [IsPrincipalIdealRing k] [CharZero k] (d : ℕ),
  2 ≤ d →
    ∀ (P : MvPolynomial (Fin 2) ℂ),
      P.IsHomogeneous d →
        (∀ (x : Fin 2 → ℂ), fderiv ℂ (fun (z : Fin 2 → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0) →
          Module.Free k ↑(MilnorFibres.ChallengeFaces.H1 k ↑(MilnorFibres.ChallengeFaces.planeCurve d P)) ∧
            Module.finrank k ↑(MilnorFibres.ChallengeFaces.H1 k ↑(MilnorFibres.ChallengeFaces.planeCurve d P)) =
              (d - 1) * (d - 2)
```

Definitions of the project in these statements: [`MilnorFibres.RankTwoComplex.Vertex`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-vertex), [`MilnorFibres.RankTwoComplex.Facets`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-facets), [`MilnorFibres.RankTwoForm.V2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-v2), [`MilnorFibres.RankTwoForm.det`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-det), [`MilnorFibres.RankTwoForm.lin`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-lin), [`MilnorFibres.RankTwoForm.curve`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-curve), [`MilnorFibres.RankTwoForm.zeros`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-zeros), [`N3REC.Wdg`](VERIFY.md#def-n3rec-wdg), [`TopCat.sphereWedge`](VERIFY.md#def-topcat-spherewedge), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`MilnorFibres.RankTwoEuler.Hn`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoeuler-hn), [`MilnorFibres.RankTwoEuler.eulerChar`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoeuler-eulerchar), [`MilnorFibres.RankTwoQuotient.V2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoQuotient.q`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-q), [`MilnorFibres.RankTwoQuotient.refl`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-refl), [`MilnorFibres.RankTwoQuotient.V`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-v), [`MilnorFibres.RankTwoQuotient.P`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-p), [`MilnorFibres.RankTwoQuotient.Zer`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-zer), [`MilnorFibres.RankTwoQuotient.ratio`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-ratio), [`MilnorFibres.RankTwoQuotient.Fib`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-fib), [`MilnorFibres.RankTwoQuotient.orb`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-orb), [`MilnorFibres.RankTwoGraph.Gam`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwograph-gam-2), [`MilnorFibres.RankTwoGraph.gam`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwograph-gam), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MilnorFibres.EvenLevels.Properties`](VERIFY.md#def-milnorfibres-evenlevels-properties), [`MilnorFibres.RankTwoEven.OnGraph`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoeven-ongraph), [`MilnorFibres.RankTwoQuotient.tm`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-tm), [`PLDIH.DG`](VERIFY.md#def-pldih-dg), [`PLDIH.IsDih`](VERIFY.md#def-pldih-isdih), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.GenusOfSurface.Plane`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-plane), [`MilnorFibres.GenusOfSurface.planeCurve`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-planecurve), [`MilnorFibres.PuncturedSurface.nd`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-puncturedsurface-nd), [`MilnorFibres.GenusOfSurface.HasGenus`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-hasgenus), [`MilnorFibres.GenusOfSurface.infinity`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-infinity), [`MilnorFibres.ClosedSurface.IsClosedRiemannSurface`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-closedsurface-isclosedriemannsurface), [`MilnorFibres.ClosedSurface.C3`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-closedsurface-c3), [`MilnorFibres.ClosedSurface.Nice`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-closedsurface-nice), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`R3EVEN.fuAct`](VERIFY.md#def-r3even-fuact), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`MilnorFibres.RankTwoComplex.mk`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-mk), [`MilnorFibres.RankTwoComplex.Vec`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.W`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.act`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-act), [`MilnorFibres.RankTwoComplex.l`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-l), [`R3EVEN.fuR`](VERIFY.md#def-r3even-fur), [`MilnorFibres.TypeATwo.Rf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-rf), [`MilnorFibres.HomologyOfCovers.Hh`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-homologyofcovers-hh).

### Section 2.2, text of the section: the set of the [C,u] does not depend on s

Heading in `CORRESPONDENCE.md`: Section 2.2: the window

**Printed text.**

> The set of the $[C,u]$, $u\in W$, does not depend on the choice of $s\in\Z$, which we fix.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.FacetDescriptions.described`, file `MilnorFibres/ShortProofs/FacetDescriptions.lean`

```lean
theorem MilnorFibres.FacetDescriptions.described {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) :
  A ∈ VIII11M.Fcs χ st m ↔ ∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W), VIII11M.Fct χ st m C y f A
```

```text
'MilnorFibres.FacetDescriptions.described' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`VIII11M.Fct`](VERIFY.md#def-viii11m-fct).

### Section 2.2, text of the section: the number of the elements of an m-cluster, and the coordinates of a point in the fan

Heading in `CORRESPONDENCE.md`: Section 2.2: clusters and coordinates

**Printed text.**

> An *$m$-cluster* is a maximal set of pairwise compatible $m$-labels. It has $n$ elements (Lemma A.7).
>
> Each $z\in\VC$ has unique coordinates $\psi_v,\varphi_v\ge0$ with
> \[
> z=\sum_v\psi_v\rho_1(v)+\sum_v\varphi_v\rho_2(v)
> \]
> that are supported on one cone.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.SmallFacts.cluster_card`, file `MilnorFibres/ShortProofs/SmallFacts.lean`

```lean
theorem MilnorFibres.SmallFacts.cluster_card {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (s : ℤ)
  (C : Finset (ℤ × B)) (hC : FUSSPL.Cmp χ m s C)
  (hmax : ∀ (C' : Finset (ℤ × B)), FUSSPL.Cmp χ m s C' → C ⊆ C' → C' = C) : C.card = Fintype.card B
```

```text
'MilnorFibres.SmallFacts.cluster_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `FUSSPL.Cmp χ m s C` (named `hC`)
  - `∀ (C' : Finset (ℤ × B)), FUSSPL.Cmp χ m s C' → C ⊆ C' → C' = C` (named `hmax`)

`MilnorFibres.SmallFacts.coordinates`, file `MilnorFibres/ShortProofs/SmallFacts.lean`

```lean
theorem MilnorFibres.SmallFacts.coordinates {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
  ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
    F74.IsCompleteFan ⊤ (MilnorFibres.Fan.rho χ m) Φ ∧
      (∀ (b : Bool) (A : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) A ∈ Φ ↔ A ∈ P1OF.cpfL cs χ m) ∧
        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
          ∃! a : FUSSRED.Cop Bool (FUSS.FussVtx B) → ℝ,
            (∀ (i : FUSSRED.Cop Bool (FUSS.FussVtx B)), 0 ≤ a i) ∧
              ∃ c ∈ Φ, (∀ i ∉ c, a i = 0) ∧ z = ∑ i ∈ c, a i • MilnorFibres.Fan.rho χ m i
```

```text
'MilnorFibres.SmallFacts.coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.Cmp`](VERIFY.md#def-fusspl-cmp), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`F74.IsCompleteFan`](VERIFY.md#def-f74-iscompletefan), [`FUSSRED.Cop.linearOrder`](VERIFY.md#def-fussred-cop-linearorder), [`MilnorFibres.Fan.rho`](VERIFY.md#def-milnorfibres-fan-rho), [`P1OF.cpfL`](VERIFY.md#def-p1of-cpfl).

### 2.3, example

Heading in `CORRESPONDENCE.md`: Example 2.3

**Printed text.**

> Let $n=1$. Then $h=2$, $D=2m+2$, there are $D$ vertices, and the facets are the single vertices. The vectors $\rho_1(v)$ are the $\zeta^{mt_0+2j}\omega_1$, $0\le j<D$, where $1\in I_{t_0}$. A good form is $cx^D$ with $c\ne0$, and $\{cx^D=1\}$ is one orbit of $\mu_D$. The element $-1\in W$ and the element $e^{\pi\ii}\in\mu_D$ act in the same way on both sides. So the two $G$-sets are isomorphic. For $\mu_D$ acting through $R^{-1}$ the inversion of $\mu_D$ gives an isomorphism.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RankOne.rank_one`, file `MilnorFibres/ShortProofs/RankOne.lean`

```lean
theorem MilnorFibres.RankOne.rank_one (m : ℕ) (t₀ : Fin 2) :
  MilnorFibres.RankOne.D m = 2 * m + 2 ∧
    Nat.card (MilnorFibres.RankOne.Vertex m t₀) = MilnorFibres.RankOne.D m ∧
      (∀ (s : ℤ) (A : Set (MilnorFibres.RankOne.Vertex m t₀)),
          (∃ (C : Set (MilnorFibres.RankOne.Label m t₀)) (u : ℤˣ),
              MilnorFibres.RankOne.IsCluster C ∧ A = MilnorFibres.RankOne.facet m s C u) ↔
            ∃ (v : MilnorFibres.RankOne.Vertex m t₀), A = {v}) ∧
        Function.Injective (MilnorFibres.RankOne.rh m) ∧
          Set.range (MilnorFibres.RankOne.rh m) =
              {z : ℂ |
                ∃ j < MilnorFibres.RankOne.D m,
                  z = MilnorFibres.RankOne.ze m ^ (m * ↑t₀ + 2 * j) * ↑MilnorFibres.RankOne.om} ∧
            (∀ (P : MvPolynomial (Fin 1) ℂ),
                MilnorFibres.RankOne.IsGood m P ↔
                  ∃ (c : ℂ), c ≠ 0 ∧ P = MvPolynomial.C c * MvPolynomial.X 0 ^ MilnorFibres.RankOne.D m) ∧
              (∀ (c : ℂ),
                  c ≠ 0 →
                    ∃ (x₀ : ℂ),
                      x₀ ≠ 0 ∧
                        {x : ℂ | c * x ^ MilnorFibres.RankOne.D m = 1} =
                          {x : ℂ | ∃ (z : ℂ), z ^ MilnorFibres.RankOne.D m = 1 ∧ x = z * x₀}) ∧
                (MilnorFibres.RankOne.ze m ^ (2 * (m + 1)) = -1 ∧
                    (∀ (v : MilnorFibres.RankOne.Vertex m t₀),
                        MilnorFibres.RankOne.wV m (-1) v = (MilnorFibres.RankOne.RV m)^[m + 1] v) ∧
                      ∀ (x : ℂ),
                        ↑(MilnorFibres.RankOne.sg (-1)) * x = MilnorFibres.RankOne.ze m ^ (2 * (m + 1)) * x) ∧
                  ∀ (c : ℂ),
                    c ≠ 0 →
                      (∃ (e : MilnorFibres.RankOne.Vertex m t₀ ≃ { x : ℂ // c * x ^ MilnorFibres.RankOne.D m = 1 }),
                          ∀ (u : ℤˣ) (k : ℕ) (v : MilnorFibres.RankOne.Vertex m t₀),
                            ↑(e ((MilnorFibres.RankOne.RV m)^[k] (MilnorFibres.RankOne.wV m u v))) =
                              MilnorFibres.RankOne.ze m ^ (2 * k) * (↑(MilnorFibres.RankOne.sg u) * ↑(e v))) ∧
                        ∃ (e : MilnorFibres.RankOne.Vertex m t₀ ≃ { x : ℂ // c * x ^ MilnorFibres.RankOne.D m = 1 }),
                          ∀ (u : ℤˣ) (k : ℕ) (v : MilnorFibres.RankOne.Vertex m t₀),
                            ↑(e ((MilnorFibres.RankOne.RV m)^[k] (MilnorFibres.RankOne.wV m u v))) =
                              (MilnorFibres.RankOne.ze m ^ (2 * k))⁻¹ * (↑(MilnorFibres.RankOne.sg u) * ↑(e v))
```

```text
'MilnorFibres.RankOne.rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

Definitions of the project in these statements: [`MilnorFibres.RankOne.D`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-d), [`MilnorFibres.RankOne.Vertex`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-vertex), [`MilnorFibres.RankOne.Label`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-label), [`MilnorFibres.RankOne.IsCluster`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-iscluster), [`MilnorFibres.RankOne.facet`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-facet), [`MilnorFibres.RankOne.rh`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-rh), [`MilnorFibres.RankOne.ze`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-ze), [`MilnorFibres.RankOne.om`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-om), [`MilnorFibres.RankOne.IsGood`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-isgood), [`MilnorFibres.RankOne.wV`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-wv), [`MilnorFibres.RankOne.RV`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-rv), [`MilnorFibres.RankOne.sg`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-rankone-sg).

### 2.4, definition

Heading in `CORRESPONDENCE.md`: Definition 2.4

**Printed text.**

> A \emph{good form} for $(W,m)$ is a homogeneous $W$-invariant polynomial $P$ on $\VC$ of degree $D$ whose only critical point is $0$. Its \emph{Milnor fibre} is $\{P=1\}\subset\VC$.

**Status:** definition. **Assumptions:** none.

`MilnorFibres.Sectors.good_form`, file `MilnorFibres/ShortProofs/Sectors.lean`

```lean
theorem MilnorFibres.Sectors.good_form {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (P : MvPolynomial B ℂ) :
  MILROT.IsGood cs (m * χ.order + 2) P ↔
    P.IsHomogeneous (m * χ.order + 2) ∧
      (∀ (w : W) (x : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) x)) P = (MvPolynomial.eval x) P) ∧
        ∀ (x : B → ℂ), fderiv ℂ (fun (y : B → ℂ) ↦ (MvPolynomial.eval y) P) x = 0 ↔ x = 0
```

```text
'MilnorFibres.Sectors.good_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc).

### 2.5, lemma

Heading in `CORRESPONDENCE.md`: Lemma 2.5

**Printed text.**

> Let $\Gamma$ be a finite group of linear maps of $\C^N$, let $P$ be a $\Gamma$-invariant polynomial whose only critical point is $0$, and let $E=(\C^N)^\Gamma$. Then the only critical point of $P|_E$ is $0$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.GoodForms.restrict`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.restrict {N : ℕ} (Γ : Subgroup ((Fin N → ℂ) ≃ₗ[ℂ] Fin N → ℂ)) [Finite ↥Γ]
  (P : MvPolynomial (Fin N) ℂ)
  (hinv : ∀ g ∈ Γ, ∀ (x : Fin N → ℂ), (MvPolynomial.eval (g x)) P = (MvPolynomial.eval x) P)
  (hcrit : ∀ (x : Fin N → ℂ), fderiv ℂ (fun (z : Fin N → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0)
  (x : ↥(MilnorFibres.GoodForms.fixE Γ)) :
  fderiv ℂ (fun (z : ↥(MilnorFibres.GoodForms.fixE Γ)) ↦ (MvPolynomial.eval ↑z) P) x = 0 ↔ x = 0
```

```text
'MilnorFibres.GoodForms.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite ↥Γ` (instance)
  - `∀ g ∈ Γ, ∀ (x : Fin N → ℂ), (MvPolynomial.eval (g x)) P = (MvPolynomial.eval x) P` (named `hinv`)
  - `∀ (x : Fin N → ℂ), fderiv ℂ (fun (z : Fin N → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0` (named `hcrit`)

Definitions of the project in these statements: [`MilnorFibres.GoodForms.fixE`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-goodforms-fixe).

### 2.6, lemma

Heading in `CORRESPONDENCE.md`: Lemma 2.6

**Printed text.**

> Let $\Gamma$ be a finite group of unitary maps of $\C^N$, and let $P$ and $Q$ be $\Gamma$-invariant homogeneous polynomials of degree $D\geq2$ whose only critical point is $0$. Then $P+z(Q-P)$ has this property for all but finitely many $z\in\C$, and $\{P=1\}$ and $\{Q=1\}$ are $\Gamma$-equivariantly diffeomorphic.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Sectors.pencil`, file `MilnorFibres/ShortProofs/Sectors.lean`

```lean
theorem MilnorFibres.Sectors.pencil {N D : ℕ} (hD : 2 ≤ D)
  (Γ : Subgroup (EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))) [Finite ↥Γ] {P Q : MvPolynomial (Fin N) ℂ}
  (hP : P.IsHomogeneous D) (hQ : Q.IsHomogeneous D)
  (iP : ∀ g ∈ Γ, ∀ (x : EuclideanSpace ℂ (Fin N)), (MvPolynomial.eval (g x).ofLp) P = (MvPolynomial.eval x.ofLp) P)
  (iQ : ∀ g ∈ Γ, ∀ (x : EuclideanSpace ℂ (Fin N)), (MvPolynomial.eval (g x).ofLp) Q = (MvPolynomial.eval x.ofLp) Q)
  (cP :
    ∀ (x : EuclideanSpace ℂ (Fin N)),
      fderiv ℂ (fun (y : EuclideanSpace ℂ (Fin N)) ↦ (MvPolynomial.eval y.ofLp) P) x = 0 ↔ x = 0)
  (cQ :
    ∀ (x : EuclideanSpace ℂ (Fin N)),
      fderiv ℂ (fun (y : EuclideanSpace ℂ (Fin N)) ↦ (MvPolynomial.eval y.ofLp) Q) x = 0 ↔ x = 0) :
  {z : ℂ |
        ¬∀ (x : EuclideanSpace ℂ (Fin N)),
            fderiv ℂ
                  (fun (y : EuclideanSpace ℂ (Fin N)) ↦ (MvPolynomial.eval y.ofLp) (P + MvPolynomial.C z * (Q - P)))
                  x =
                0 ↔
              x = 0}.Finite ∧
    ∃ (φ : EuclideanSpace ℂ (Fin N) ≃ₜ EuclideanSpace ℂ (Fin N)),
      φ 0 = 0 ∧
        ContDiffOn ℝ ⊤ ⇑φ {0}ᶜ ∧
          ContDiffOn ℝ ⊤ ⇑φ.symm {0}ᶜ ∧
            (∀ g ∈ Γ, ∀ (x : EuclideanSpace ℂ (Fin N)), φ (g x) = g (φ x)) ∧
              (∀ (x : EuclideanSpace ℂ (Fin N)), (MvPolynomial.eval (φ x).ofLp) Q = (MvPolynomial.eval x.ofLp) P) ∧
                ⇑φ '' {x : EuclideanSpace ℂ (Fin N) | (MvPolynomial.eval x.ofLp) P = 1} =
                  {x : EuclideanSpace ℂ (Fin N) | (MvPolynomial.eval x.ofLp) Q = 1}
```

```text
'MilnorFibres.Sectors.pencil' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ D` (named `hD`)
  - `Finite ↥Γ` (instance)
  - `P.IsHomogeneous D` (named `hP`)
  - `Q.IsHomogeneous D` (named `hQ`)
  - `∀ g ∈ Γ, ∀ (x : EuclideanSpace ℂ (Fin N)), (MvPolynomial.eval (g x).ofLp) P = (MvPolynomial.eval x.ofLp) P` (named `iP`)
  - `∀ g ∈ Γ, ∀ (x : EuclideanSpace ℂ (Fin N)), (MvPolynomial.eval (g x).ofLp) Q = (MvPolynomial.eval x.ofLp) Q` (named `iQ`)
  - `∀ (x : EuclideanSpace ℂ (Fin N)), fderiv ℂ (fun (y : EuclideanSpace ℂ (Fin N)) ↦ (MvPolynomial.eval y.ofLp) P) x = 0 ↔ x = 0` (named `cP`)
  - `∀ (x : EuclideanSpace ℂ (Fin N)), fderiv ℂ (fun (y : EuclideanSpace ℂ (Fin N)) ↦ (MvPolynomial.eval y.ofLp) Q) x = 0 ↔ x = 0` (named `cQ`)

### 2.7, remark

Heading in `CORRESPONDENCE.md`: Remark 2.7

**Printed text.**

> By Lemma 2.6 the Milnor fibres of all good forms for $(W,m)$ are $G$-equivariantly diffeomorphic. The gradient of a good form is a $W$-equivariant polynomial map, and in the theory of parking spaces such maps are studied through their fixed points. These fixed points, however, depend on the form. We show this with two good forms for one group and one level, whose gradients have different numbers of fixed points. As $\nabla P$ is taken for the bilinear form $\ip\cdot\cdot$, its fixed points are the critical points of $P(x)-\frac12\ip xx$. Let $W$ be the group of type $B_2$ of the signed permutations of the coordinates $x,y$, with $\ip\cdot\cdot$ the standard form, and let $m=2$, so $D=10$. Put $s=x^2+y^2$ and
> \[
> P=x^{10}+y^{10},\qquad Q=s^5+sx^4y^4 .
> \]
> Both are good forms. Call a fixed point \emph{simple} if the differential there does not have the eigenvalue $1$. Then $\nabla P$ has $81$ fixed points, and all of them are simple, while $\nabla Q$ has only $49$, and not all of them are simple. In the terms of [the paper on the Strong Parking Conjecture], both gradients are systems of $(W,2)$, that is, equivariant homogeneous maps of the degree considered there that are zero only at the origin. A system is reduced if all its fixed points are simple, and so only the first is reduced. So the $G$-equivariant diffeomorphism type of the Milnor fibre does not determine whether the gradient system is reduced.
>
> To count the fixed points, note that a fixed point of the gradient of a form $f$ is a zero of $x\,\partial_yf-y\,\partial_xf$ [Abo, Seigal and Sturmfels 2017, Section 2]. This polynomial is
> \[
> 10xy(y^8-x^8)\quad\text{for }f=P,\qquad 4sx^3y^3(x^2-y^2)\quad\text{for }f=Q .
> \]
> It vanishes on ten lines for $P$ and on six lines for $Q$. On each of them $\nabla f(v)=\lambda(v)v$ with $\lambda(v)\ne0$ for $v\ne0$, because $f$ is good, and $\lambda$ is homogeneous of degree $8$. So each line contains $8$ fixed points $\ne0$. With the origin this gives $1+8\cdot10=81$ and $1+8\cdot6=49$. The differential of $\nabla P$ at a fixed point is diagonal, and its entries are $0$ or $9$. So all fixed points of $\nabla P$ are simple. The differential of $\nabla Q$ at the fixed points $(t,0)$, $10t^8=1$, is diagonal with the entries $9$ and $1$, so these points are not simple.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Gradients.good_diffeo`, file `MilnorFibres/ShortProofs/Gradients.lean`

```lean
theorem MilnorFibres.Gradients.good_diffeo {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} (hD : 2 ≤ D) {P Q : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P)
  (hQ : MILROT.IsGood cs D Q) :
  ∃ (φ : (B → ℂ) ≃ₜ (B → ℂ)),
    φ 0 = 0 ∧
      ContDiffOn ℝ ⊤ ⇑φ {0}ᶜ ∧
        ContDiffOn ℝ ⊤ ⇑φ.symm {0}ᶜ ∧
          (∀ (g : MILROT.GG cs D) (x : B → ℂ), φ (g • x) = g • φ x) ∧
            ⇑φ '' {x : B → ℂ | (MvPolynomial.eval x) P = 1} = {x : B → ℂ | (MvPolynomial.eval x) Q = 1}
```

```text
'MilnorFibres.Gradients.good_diffeo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `2 ≤ D` (named `hD`)
  - `MILROT.IsGood cs D P` (named `hP`)
  - `MILROT.IsGood cs D Q` (named `hQ`)

`MilnorFibres.Gradients.fix_crit`, file `MilnorFibres/ShortProofs/Gradients.lean`

```lean
theorem MilnorFibres.Gradients.fix_crit {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (x : Fin N → ℂ) :
  (∀ (i : Fin N), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) = x i) ↔
    fderiv ℂ (fun (z : Fin N → ℂ) ↦ (MvPolynomial.eval z) P - 1 / 2 * ∑ i : Fin N, z i * z i) x = 0
```

```text
'MilnorFibres.Gradients.fix_crit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.Gradients.gradient_remark`, file `MilnorFibres/ShortProofs/Gradients.lean`

```lean
theorem MilnorFibres.Gradients.gradient_remark :
  (MilnorFibres.Gradients.F.IsHomogeneous 10 ∧
      (∀ g ∈ MilnorFibres.Gradients.G,
          ∀ (x : MilnorFibres.Gradients.E2),
            Z2PENCIL.fn MilnorFibres.Gradients.F (g x) = Z2PENCIL.fn MilnorFibres.Gradients.F x) ∧
        Z2PENCIL.OnlyCrit MilnorFibres.Gradients.F) ∧
    (MilnorFibres.Gradients.Q.IsHomogeneous 10 ∧
        (∀ g ∈ MilnorFibres.Gradients.G,
            ∀ (x : MilnorFibres.Gradients.E2),
              Z2PENCIL.fn MilnorFibres.Gradients.Q (g x) = Z2PENCIL.fn MilnorFibres.Gradients.Q x) ∧
          Z2PENCIL.OnlyCrit MilnorFibres.Gradients.Q) ∧
      (∃ (φ : MilnorFibres.Gradients.E2 ≃ₜ MilnorFibres.Gradients.E2),
          φ 0 = 0 ∧
            ContDiffOn ℝ ⊤ ⇑φ {0}ᶜ ∧
              ContDiffOn ℝ ⊤ ⇑φ.symm {0}ᶜ ∧
                (∀ g ∈ MilnorFibres.Gradients.G, ∀ (x : MilnorFibres.Gradients.E2), φ (g x) = g (φ x)) ∧
                  ⇑φ '' {x : MilnorFibres.Gradients.E2 | Z2PENCIL.fn MilnorFibres.Gradients.F x = 1} =
                    {x : EuclideanSpace ℂ (Fin 2) | Z2PENCIL.fn MilnorFibres.Gradients.Q x = 1}) ∧
        ({x : MilnorFibres.Gradients.V2 | MilnorFibres.Gradients.grad MilnorFibres.Gradients.F x = x}.ncard = 81 ∧
            {x : MilnorFibres.Gradients.V2 | MilnorFibres.Gradients.grad MilnorFibres.Gradients.Q x = x}.ncard = 49) ∧
          (∀ (x : MilnorFibres.Gradients.V2),
              MilnorFibres.Gradients.grad MilnorFibres.Gradients.F x = x →
                MilnorFibres.Gradients.Simple (MilnorFibres.Gradients.grad MilnorFibres.Gradients.F) x) ∧
            (∃ (x : MilnorFibres.Gradients.V2),
                MilnorFibres.Gradients.grad MilnorFibres.Gradients.Q x = x ∧
                  ¬MilnorFibres.Gradients.Simple (MilnorFibres.Gradients.grad MilnorFibres.Gradients.Q) x) ∧
              MilnorFibres.Gradients.IsSystem (MilnorFibres.Gradients.grad MilnorFibres.Gradients.F) ∧
                MilnorFibres.Gradients.IsSystem (MilnorFibres.Gradients.grad MilnorFibres.Gradients.Q) ∧
                  (∀ (f : MvPolynomial (Fin 2) ℂ) (x : MilnorFibres.Gradients.V2),
                      MilnorFibres.Gradients.grad f x = x →
                        (MvPolynomial.eval x)
                            (MvPolynomial.X 0 * (MvPolynomial.pderiv 1) f -
                              MvPolynomial.X 1 * (MvPolynomial.pderiv 0) f) =
                          0) ∧
                    MvPolynomial.X 0 * (MvPolynomial.pderiv 1) MilnorFibres.Gradients.F -
                          MvPolynomial.X 1 * (MvPolynomial.pderiv 0) MilnorFibres.Gradients.F =
                        10 * MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 0 ^ 8) ∧
                      MvPolynomial.X 0 * (MvPolynomial.pderiv 1) MilnorFibres.Gradients.Q -
                            MvPolynomial.X 1 * (MvPolynomial.pderiv 0) MilnorFibres.Gradients.Q =
                          4 * MilnorFibres.Gradients.s * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 *
                            (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ∧
                        ((MilnorFibres.Gradients.dirs (MilnorFibres.Gradients.ang MilnorFibres.Gradients.F)).ncard =
                              10 ∧
                            (MilnorFibres.Gradients.dirs
                                  (MilnorFibres.Gradients.ang MilnorFibres.Gradients.Q)).ncard =
                              6) ∧
                          (∀ (f : MvPolynomial (Fin 2) ℂ),
                              f = MilnorFibres.Gradients.F ∨ f = MilnorFibres.Gradients.Q →
                                ∀ (v : MilnorFibres.Gradients.V2),
                                  v ≠ 0 →
                                    (MvPolynomial.eval v) (MilnorFibres.Gradients.ang f) = 0 →
                                      ∃ (l : ℂ),
                                        l ≠ 0 ∧
                                          MilnorFibres.Gradients.grad f v = l • v ∧
                                            (∀ (t : ℂ), MilnorFibres.Gradients.grad f (t • v) = (t ^ 8 * l) • t • v) ∧
                                              {x : MilnorFibres.Gradients.V2 |
                                                    MilnorFibres.Gradients.grad f x = x ∧
                                                      x ≠ 0 ∧ ∃ (t : ℂ), x = t • v}.ncard =
                                                8) ∧
                            (∀ (x : MilnorFibres.Gradients.V2),
                                MilnorFibres.Gradients.grad MilnorFibres.Gradients.F x = x →
                                  ∃ (a : MilnorFibres.Gradients.V2),
                                    (∀ (i : Fin 2), a i = 0 ∨ a i = 9) ∧
                                      ∀ (v : MilnorFibres.Gradients.V2) (i : Fin 2),
                                        (fderiv ℂ (MilnorFibres.Gradients.grad MilnorFibres.Gradients.F) x) v i =
                                          a i * v i) ∧
                              ∀ (t : ℂ),
                                10 * t ^ 8 = 1 →
                                  MilnorFibres.Gradients.grad MilnorFibres.Gradients.Q ![t, 0] = ![t, 0] ∧
                                    ∀ (v : MilnorFibres.Gradients.V2),
                                      (fderiv ℂ (MilnorFibres.Gradients.grad MilnorFibres.Gradients.Q) ![t, 0]) v =
                                        ![9 * v 0, 1 * v 1]
```

```text
'MilnorFibres.Gradients.gradient_remark' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.GradientMap.gradient_map`, file `MilnorFibres/ShortProofs/GradientMap.lean`

```lean
theorem MilnorFibres.GradientMap.gradient_map {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) {D : ℕ} (hD : 2 ≤ D) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
  ∃ (g : B → MvPolynomial B ℂ),
    (∀ (x v : B → ℂ),
        MilnorFibres.GradientMap.bl M (fun (i : B) ↦ (MvPolynomial.eval x) (g i)) v =
          (fderiv ℂ (fun (z : B → ℂ) ↦ (MvPolynomial.eval z) P) x) v) ∧
      (∀ (f : (B → ℂ) → B → ℂ),
          (∀ (x v : B → ℂ),
              MilnorFibres.GradientMap.bl M (f x) v = (fderiv ℂ (fun (z : B → ℂ) ↦ (MvPolynomial.eval z) P) x) v) →
            f = fun (x : B → ℂ) (i : B) ↦ (MvPolynomial.eval x) (g i)) ∧
        (∀ (i : B), (g i).IsHomogeneous (D - 1)) ∧
          (∀ (w : W) (x : B → ℂ),
              (fun (i : B) ↦ (MvPolynomial.eval ((LINEZ.gC cs w) x)) (g i)) =
                (LINEZ.gC cs w) fun (i : B) ↦ (MvPolynomial.eval x) (g i)) ∧
            (∀ (x : B → ℂ), (∀ (i : B), (MvPolynomial.eval x) (g i) = 0) ↔ x = 0) ∧
              ∀ (x : B → ℂ),
                (fun (i : B) ↦ (MvPolynomial.eval x) (g i)) = x ↔
                  fderiv ℂ (fun (z : B → ℂ) ↦ (MvPolynomial.eval z) P - 1 / 2 * MilnorFibres.GradientMap.bl M z z) x =
                    0
```

```text
'MilnorFibres.GradientMap.gradient_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `2 ≤ D` (named `hD`)
  - `MILROT.IsGood cs D P` (named `hP`)

Definitions of the project in these statements: [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MilnorFibres.Gradients.F`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-f), [`MilnorFibres.Gradients.E2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-e2), [`MilnorFibres.Gradients.G`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-g), [`Z2PENCIL.fn`](VERIFY-DEFINITIONS.md#def-z2pencil-fn), [`Z2PENCIL.OnlyCrit`](VERIFY-DEFINITIONS.md#def-z2pencil-onlycrit), [`MilnorFibres.Gradients.Q`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-q), [`MilnorFibres.Gradients.V2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-v2), [`MilnorFibres.Gradients.grad`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-grad), [`MilnorFibres.Gradients.Simple`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-simple), [`MilnorFibres.Gradients.IsSystem`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-issystem), [`MilnorFibres.Gradients.s`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-s), [`MilnorFibres.Gradients.dirs`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-dirs), [`MilnorFibres.Gradients.ang`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradients-ang), [`MilnorFibres.GradientMap.bl`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-gradientmap-bl), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc).

### 2.8, proposition

Heading in `CORRESPONDENCE.md`: Proposition 2.8

**Printed text.**

> Let $P$ be a homogeneous polynomial of degree $D\ge2$ on $\C^s$, $s\ge1$, whose only critical point is $0$. Then $\{P=1\}$ is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$. In particular, for a good form $P$ and $H\le G$ the fixed set $\{P=1\}^H$ is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$ with $s=\dim_\C E_H$, and it is empty for $s=0$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.GoodForms.wedge`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.wedge {s D : ℕ} (hs : 1 ≤ s) (hD : 2 ≤ D) (P : MvPolynomial (Fin s) ℂ) (h1 : P.IsHomogeneous D)
  (hcrit : ∀ (x : Fin s → ℂ), fderiv ℂ (fun (z : Fin s → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0) :
  Nonempty
    (ContinuousMap.HomotopyEquiv { z : Fin s → ℂ // (MvPolynomial.eval z) P = 1 } (N3REC.Wdg ((D - 1) ^ s) (s - 1)))
```

```text
'MilnorFibres.GoodForms.wedge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ s` (named `hs`)
  - `2 ≤ D` (named `hD`)
  - `P.IsHomogeneous D` (named `h1`)
  - `∀ (x : Fin s → ℂ), fderiv ℂ (fun (z : Fin s → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0` (named `hcrit`)

`MilnorFibres.GoodForms.wedge_fix`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.wedge_fix {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} (hD : 2 ≤ D) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P)
  (H : Subgroup (MILROT.GG cs D)) :
  (Module.finrank ℂ ↥(MILROT.fxS H) = 0 → IsEmpty ↑(N3REC.Fx H ↥hP.Lev)) ∧
    (0 < Module.finrank ℂ ↥(MILROT.fxS H) →
      Nonempty
        (ContinuousMap.HomotopyEquiv (↑(N3REC.Fx H ↥hP.Lev))
          (N3REC.Wdg ((D - 1) ^ Module.finrank ℂ ↥(MILROT.fxS H)) (Module.finrank ℂ ↥(MILROT.fxS H) - 1))))
```

```text
'MilnorFibres.GoodForms.wedge_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `2 ≤ D` (named `hD`)
  - `MILROT.IsGood cs D P` (named `hP`)

Definitions of the project in these statements: [`N3REC.Wdg`](VERIFY.md#def-n3rec-wdg), [`TopCat.sphereWedge`](VERIFY.md#def-topcat-spherewedge), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.fxS`](VERIFY.md#def-milrot-fxs), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx).

### 2.9, remark

Heading in `CORRESPONDENCE.md`: Remark 2.9

**Printed text.**

> Proposition 2.8 and Lemma 2.5 do not use that the group is real. Let $\Gamma\subset\GL_N(\C)$ be any finite group, $P$ a $\Gamma$-invariant form of degree $D\geq2$ whose only critical point is $0$, $w\in\Gamma$, $z^D=1$ and $d=\dim\ker(w-z)$. Then the set of the points $x$ with $P(x)=1$ and $wx=zx$ is homotopy equivalent to a wedge of $(D-1)^d$ spheres of dimension $d-1$ if $d>0$, and it is empty if $d=0$. Section 9 says more on complex reflection groups.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.GoodForms.complex_group`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.complex_group {N D : ℕ} (hD : 2 ≤ D) (Γ : Subgroup ((Fin N → ℂ) ≃ₗ[ℂ] Fin N → ℂ)) [Finite ↥Γ]
  (P : MvPolynomial (Fin N) ℂ) (h1 : P.IsHomogeneous D)
  (hinv : ∀ g ∈ Γ, ∀ (x : Fin N → ℂ), (MvPolynomial.eval (g x)) P = (MvPolynomial.eval x) P)
  (hcrit : ∀ (x : Fin N → ℂ), fderiv ℂ (fun (z : Fin N → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0)
  (w : (Fin N → ℂ) ≃ₗ[ℂ] Fin N → ℂ) (hw : w ∈ Γ) (z : ℂ) (hz : z ^ D = 1) :
  (Module.finrank ℂ ↥(↑w - z • LinearMap.id).ker = 0 →
      IsEmpty { x : Fin N → ℂ // (MvPolynomial.eval x) P = 1 ∧ w x = z • x }) ∧
    (0 < Module.finrank ℂ ↥(↑w - z • LinearMap.id).ker →
      Nonempty
        (ContinuousMap.HomotopyEquiv { x : Fin N → ℂ // (MvPolynomial.eval x) P = 1 ∧ w x = z • x }
          (N3REC.Wdg ((D - 1) ^ Module.finrank ℂ ↥(↑w - z • LinearMap.id).ker)
            (Module.finrank ℂ ↥(↑w - z • LinearMap.id).ker - 1))))
```

```text
'MilnorFibres.GoodForms.complex_group' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ D` (named `hD`)
  - `Finite ↥Γ` (instance)
  - `P.IsHomogeneous D` (named `h1`)
  - `∀ g ∈ Γ, ∀ (x : Fin N → ℂ), (MvPolynomial.eval (g x)) P = (MvPolynomial.eval x) P` (named `hinv`)
  - `∀ (x : Fin N → ℂ), fderiv ℂ (fun (z : Fin N → ℂ) ↦ (MvPolynomial.eval z) P) x = 0 ↔ x = 0` (named `hcrit`)
  - `w ∈ Γ` (named `hw`)
  - `z ^ D = 1` (named `hz`)

Definitions of the project in these statements: [`N3REC.Wdg`](VERIFY.md#def-n3rec-wdg), [`TopCat.sphereWedge`](VERIFY.md#def-topcat-spherewedge).

### 2.10, lemma

Heading in `CORRESPONDENCE.md`: Lemma 2.10

**Printed text.**

> Let $P$ be a good form and $U=\{x\in\VC:\Re P(x)>0\}$. The map $\lambda(x)=P(x)^{-1/D}x$, with the principal root, is a $G$-homotopy equivalence $U\to\{P=1\}$, inverse to the inclusion. The space $\{P=1\}$ has the $G$-homotopy type of a finite $G$-CW complex.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.GoodForms.halfspace`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.halfspace {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
  ∃ (U : SubMulAction (MILROT.GG cs D) (B → ℂ)) (_ : ∀ (z : B → ℂ), z ∈ U ↔ 0 < ((MvPolynomial.eval z) P).re) (i :
    C(↥hP.Lev, ↥U)) (l : C(↥U, ↥hP.Lev)),
    (∀ (x : ↥hP.Lev), ↑(i x) = ↑x) ∧
      (∀ (x : ↥U), ↑(l x) = (MvPolynomial.eval ↑x) P ^ (-(1 / ↑D)) • ↑x) ∧
        N3REC.Eqv (MILROT.GG cs D) i ∧
          N3REC.Eqv (MILROT.GG cs D) l ∧
            l.comp i = ContinuousMap.id ↥hP.Lev ∧ N3REC.GHo (MILROT.GG cs D) (i.comp l) (ContinuousMap.id ↥U)
```

```text
'MilnorFibres.GoodForms.halfspace' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `D ≠ 0` (named `hD`)
  - `MILROT.IsGood cs D P` (named `hP`)

`MilnorFibres.FiniteType.level_cw`, file `MilnorFibres/ShortProofs/FiniteType.lean`

```lean
theorem MilnorFibres.FiniteType.level_cw {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} (hD : D ≠ 0) {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) :
  ∃ (X : Type) (x : TopologicalSpace X) (_ : T2Space X) (x_2 : MulAction (MILROT.GG cs D) X) (_ :
    ContinuousConstSMul (MILROT.GG cs D) X) (x_4 : Topology.CWComplex Set.univ) (_ :
    Topology.RelCWComplex.Finite Set.univ) (x_6 : N3LAT.NCW (MILROT.GG cs D) X),
    N3REC.GEquiv (MILROT.GG cs D) (↥hP.Lev) X
```

```text
'MilnorFibres.FiniteType.level_cw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `D ≠ 0` (named `hD`)
  - `MILROT.IsGood cs D P` (named `hP`)

Definitions of the project in these statements: [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`N3REC.Eqv`](VERIFY.md#def-n3rec-eqv), [`N3REC.GHo`](VERIFY.md#def-n3rec-gho), [`N3LAT.NCW`](VERIFY-DEFINITIONS-2.md#def-n3lat-ncw), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv).

### 3.1, lemma

Heading in `CORRESPONDENCE.md`: Lemma 3.1

**Printed text.**

> Let $Y$ be the smallest flat with $z\in Y_\C$, and let $W_Y$ be its pointwise stabiliser. Each flat function on a sector at $z$ extends continuously to the closure of the sector. Its values on $Y_\C$ near $z$ do not change if we continue it along a path near $z$ in $\Vreg$ to the same sector or to another one. The restrictions of the flat functions to $Y_\C$ are the functions $\ip x{w(x)}/\kappa$ for the solutions $w$ of the system
> $dw=m\sum_{b|_Y\neq0}d\log(b|_Y)\,\pi_b w$ with values in $Y_\C$. (The sum commutes with $W_Y$, so it maps $Y_\C$ into itself.) The flat functions that vanish on $Y_\C$ near $z$ form a space of dimension $\codim Y$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Sectors.sector`, file `MilnorFibres/ShortProofs/Sectors.lean`

```lean
theorem MilnorFibres.Sectors.sector {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm : 1 ≤ m) {z : B → ℂ}
  {S : Set (B → ℂ)} (hS : Z3Flat.IsSector cs z S) :
  (∀ (f : (B → ℂ) → ℂ),
      (∀ x ∈ S, SOLM.IsSolm cs χ m f x) → ∃ (F : (B → ℂ) → ℂ), ContinuousOn F (closure S) ∧ Set.EqOn F f S) ∧
    ∃ ρ > 0,
      (∀ y ∈ Z3Sec.YC cs z, y ∈ Metric.ball z ρ → y ∈ closure S) ∧
        (∀ (S' : Set (B → ℂ)),
            Z3Flat.IsSector cs z S' →
              ∃ r > 0,
                ∀ (γ : ℝ → B → ℂ) (G : ℝ → (B → ℂ) → ℂ),
                  ContinuousOn γ (Set.Icc 0 1) →
                    (∀ t ∈ Set.Icc 0 1, γ t ∈ Metric.ball z r ∧ ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) (γ t) ≠ 0) →
                      Z3Flat.IsCont cs χ m γ G →
                        γ 0 ∈ S →
                          γ 1 ∈ S' →
                            ∀ (f f' : (B → ℂ) → ℂ),
                              (∀ x ∈ S, SOLM.IsSolm cs χ m f x) →
                                (∀ x ∈ S', SOLM.IsSolm cs χ m f' x) →
                                  f =ᶠ[nhds (γ 0)] G 0 →
                                    f' =ᶠ[nhds (γ 1)] G 1 →
                                      ∀ y ∈ Z3Sec.YC cs z,
                                        y ∈ Metric.ball z r →
                                          ∃ (c : ℂ),
                                            Filter.Tendsto f (nhdsWithin y S) (nhds c) ∧
                                              Filter.Tendsto f' (nhdsWithin y S') (nhds c)) ∧
          (∀ y ∈ Z3Sec.YC cs z,
              (∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) z ≠ 0 → (CLFOLDOPP.pr M b) y ≠ 0) →
                ∀ x ∈ Z3Sec.YC cs z,
                  ∀ ξ ∈ Z3Sec.YC cs z,
                    ∑ b ∈ Z3Sec.Nz cs z,
                        (↑m * ((CLFOLDOPP.pr M b) x / (CLFOLDOPP.pr M b) y)) • (CLFOLDOPP.pr M b) ξ • CLFOLDOPP.cv b ∈
                      Z3Sec.YC cs z) ∧
            (∀ (f : (B → ℂ) → ℂ),
                (∀ x ∈ S, SOLM.IsSolm cs χ m f x) →
                  ∃ (w : ↥(Z3Sec.YC cs z) → B → ℂ),
                    Z3Sec.IsFlatY cs m z w (Z3Sec.BY cs z ρ) ∧
                      ∀ y ∈ Z3Sec.BY cs z ρ,
                        Filter.Tendsto f (nhdsWithin (↑y) S)
                          (nhds (2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M ↑y) (w y)))) ∧
              (∀ (r : ℝ),
                  0 < r →
                    r ≤ ρ →
                      ∀ (w : ↥(Z3Sec.YC cs z) → B → ℂ),
                        Z3Sec.IsFlatY cs m z w (Z3Sec.BY cs z r) →
                          ∃ (f : (B → ℂ) → ℂ),
                            (∀ x ∈ S, SOLM.IsSolm cs χ m f x) ∧
                              ∀ y ∈ Z3Sec.BY cs z r,
                                Filter.Tendsto f (nhdsWithin (↑y) S)
                                  (nhds (2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M ↑y) (w y)))) ∧
                Module.finrank ℂ ↥(Z3Sec.Kz cs χ m z S) + Module.finrank ℂ ↥(Z3Sec.YC cs z) = Fintype.card B
```

```text
'MilnorFibres.Sectors.sector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Z3Flat.IsSector cs z S` (named `hS`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Z3Flat.IsSector`](VERIFY.md#def-z3flat-issector), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`Z3Sec.YC`](VERIFY-DEFINITIONS.md#def-z3sec-yc), [`F16.roots`](VERIFY.md#def-f16-roots), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`Z3Flat.IsCont`](VERIFY-DEFINITIONS.md#def-z3flat-iscont), [`Z3Sec.Nz`](VERIFY-DEFINITIONS.md#def-z3sec-nz), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv), [`Z3Sec.IsFlatY`](VERIFY-DEFINITIONS.md#def-z3sec-isflaty), [`Z3Sec.BY`](VERIFY-DEFINITIONS.md#def-z3sec-by), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`LOC6Z.bil`](VERIFY-DEFINITIONS.md#def-loc6z-bil), [`SOLM.Sol`](VERIFY-DEFINITIONS.md#def-solm-sol), [`Z3Sec.Kz`](VERIFY-DEFINITIONS.md#def-z3sec-kz).

### Section 3.1, text of the section: the system, (3.1) and (3.2)

Heading in `CORRESPONDENCE.md`: Section 3.1: the system and the flat functions

**Printed text.**

> It is integrable: for a flat $X$ of codimension two the sum of the $\pi_b$ over the roots $b$ that vanish on $X$ is a scalar on each irreducible component of $X^\perp$ and $0$ on $X$, so it commutes with each of these $\pi_b$.
>
> As $\sum_b\pi_b$ commutes with $W$ and has trace $nh/2$, it is $h/2$ times the identity. For a flat vector $w$ let $f(x)=\ip x{w(x)}/\kappa$. Then
> \[\tag{3.2}
> df=\ip w{dx},\qquad f(e^tx)=e^{\kappa t}f(x)\quad(t\in\C),
> \]
> where the second equation is meant along the path $e^{ut}x$, $0\le u\le1$. Indeed $d\ip xw=\ip w{dx}+m\sum_b db\,\ip bw/2=(1+mh/2)\ip w{dx}$. We call $f$ a *flat function of level $m$*. The flat functions form a local system $\cS=\cS^{(m)}(W)$ on $\Vreg$ of dimension $n$. For a product of irreducible groups we take the product of the systems. In rank one $w=x^m$ and $f=x^{m+1}/(m+1)$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Integrable.integrable`, file `MilnorFibres/ShortProofs/Integrable.lean`

```lean
theorem MilnorFibres.Integrable.integrable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {z : B → ℂ}
  (hz : ∀ b ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M b) z ≠ 0) :
  (∀ (ξ η x : B → ℂ),
      DifferentiableAt ℂ (fun (y : B → ℂ) ↦ BOUNDM.Omm cs m y η x) z ∧
        (fderiv ℂ (fun (y : B → ℂ) ↦ BOUNDM.Omm cs m y η x) z) ξ =
          (fderiv ℂ (fun (y : B → ℂ) ↦ BOUNDM.Omm cs m y ξ x) z) η) ∧
    (∀ (ξ η x : B → ℂ), BOUNDM.Omm cs m z ξ (BOUNDM.Omm cs m z η x) = BOUNDM.Omm cs m z η (BOUNDM.Omm cs m z ξ x)) ∧
      ∀ (w₀ : B → ℂ), ∃ (U : Set (B → ℂ)) (w : (B → ℂ) → B → ℂ), IsOpen U ∧ z ∈ U ∧ BOUNDM.IsFlatm cs m w U ∧ w z = w₀
```

```text
'MilnorFibres.Integrable.integrable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ b ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M b) z ≠ 0` (named `hz`)

`MilnorFibres.Integrable.scalar_on_component`, file `MilnorFibres/ShortProofs/Integrable.lean`

```lean
theorem MilnorFibres.Integrable.scalar_on_component {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) (U : Submodule ℝ (B →₀ ℝ)) (hU0 : U ≠ ⊥)
  (hU : ∀ b ∈ MilnorFibres.Integrable.Van cs X, ∀ u ∈ U, MilnorFibres.Integrable.rfl' M b u ∈ U)
  (irr :
    ∀ U' ≤ U,
      (∀ b ∈ MilnorFibres.Integrable.Van cs X, ∀ u ∈ U', MilnorFibres.Integrable.rfl' M b u ∈ U') → U' = ⊥ ∨ U' = U) :
  ∃ (c : ℝ), ∀ u ∈ U, ∑ b ∈ MilnorFibres.Integrable.Van cs X, ((F16.CoxeterMatrix.geometricForm M) b) u • b = c • u
```

```text
'MilnorFibres.Integrable.scalar_on_component' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `U ≠ ⊥` (named `hU0`)
  - `∀ b ∈ MilnorFibres.Integrable.Van cs X, ∀ u ∈ U, MilnorFibres.Integrable.rfl' M b u ∈ U` (named `hU`)
  - `∀ U' ≤ U, (∀ b ∈ MilnorFibres.Integrable.Van cs X, ∀ u ∈ U', MilnorFibres.Integrable.rfl' M b u ∈ U') → U' = ⊥ ∨ U' = U` (named `irr`)

`MilnorFibres.Integrable.commutes`, file `MilnorFibres/ShortProofs/Integrable.lean`

```lean
theorem MilnorFibres.Integrable.commutes {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) :
  (∀ b ∈ MilnorFibres.Integrable.Van cs X,
      ∀ (x : B → ℂ),
        ∑ c ∈ MilnorFibres.Integrable.Van cs X,
            (CLFOLDOPP.pr M c) ((CLFOLDOPP.pr M b) x • CLFOLDOPP.cv b) • CLFOLDOPP.cv c =
          (CLFOLDOPP.pr M b) (∑ c ∈ MilnorFibres.Integrable.Van cs X, (CLFOLDOPP.pr M c) x • CLFOLDOPP.cv c) •
            CLFOLDOPP.cv b) ∧
    ∀ v ∈ X, ∑ c ∈ MilnorFibres.Integrable.Van cs X, (CLFOLDOPP.pr M c) (CLFOLDOPP.cv v) • CLFOLDOPP.cv c = 0
```

```text
'MilnorFibres.Integrable.commutes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)

`MilnorFibres.Integrable.sum_projections`, file `MilnorFibres/ShortProofs/Integrable.lean`

```lean
theorem MilnorFibres.Integrable.sum_projections {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (x : B → ℂ) :
  ∑ b ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M b) x • CLFOLDOPP.cv b = (↑χ.order / 2) • x
```

```text
'MilnorFibres.Integrable.sum_projections' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`MilnorFibres.Integrable.flat_function`, file `MilnorFibres/ShortProofs/Integrable.lean`

```lean
theorem MilnorFibres.Integrable.flat_function {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)}
  (hU : IsOpen U) (hN : CLSOL.NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : BOUNDM.IsFlatm cs m w U) (z : B → ℂ) :
  z ∈ U → HasFDerivAt (fun (x : B → ℂ) ↦ 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M x) (w x)) (LOC6Z.bil M (w z)) z
```

```text
'MilnorFibres.Integrable.flat_function' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `IsOpen U` (named `hU`)
  - `CLSOL.NoMirror cs U` (named `hN`)
  - `BOUNDM.IsFlatm cs m w U` (named `H`)
  - `z ∈ U`

`MilnorFibres.Integrable.homogeneous`, file `MilnorFibres/ShortProofs/Integrable.lean`

```lean
theorem MilnorFibres.Integrable.homogeneous {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (x : B → ℂ) (t : ℂ) (G : ℝ → (B → ℂ) → ℂ)
  (hG : Z3Flat.IsCont cs χ m (fun (u : ℝ) ↦ Complex.exp (↑u * t) • x) G) :
  G 1 (Complex.exp t • x) = Complex.exp ((↑m * ↑χ.order + 2) / 2 * t) * G 0 x
```

```text
'MilnorFibres.Integrable.homogeneous' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Z3Flat.IsCont cs χ m (fun (u : ℝ) ↦ Complex.exp (↑u * t) • x) G` (named `hG`)

`MilnorFibres.FlatVectors.flat_iff`, file `MilnorFibres/ShortProofs/FlatVectors.lean`

```lean
theorem MilnorFibres.FlatVectors.flat_iff {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)}
  (hU : IsOpen U) (hN : CLSOL.NoMirror cs U) (f : (B → ℂ) → ℂ) :
  (∀ z ∈ U, SOLM.IsSolm cs χ m f z) ↔
    ∃ (w : (B → ℂ) → B → ℂ), BOUNDM.IsFlatm cs m w U ∧ ∀ z ∈ U, f z = 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M z) (w z)
```

```text
'MilnorFibres.FlatVectors.flat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `IsOpen U` (named `hU`)
  - `CLSOL.NoMirror cs U` (named `hN`)

`MilnorFibres.FlatVectors.flat_solution`, file `MilnorFibres/ShortProofs/FlatVectors.lean`

```lean
theorem MilnorFibres.FlatVectors.flat_solution {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)}
  (hU : IsOpen U) (hN : CLSOL.NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : BOUNDM.IsFlatm cs m w U) (z : B → ℂ) :
  z ∈ U →
    SOLM.IsSolm cs χ m (fun (x : B → ℂ) ↦ 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M x) (w x)) z ∧
      HasFDerivAt (fun (x : B → ℂ) ↦ 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M x) (w x)) (LOC6Z.bil M (w z)) z
```

```text
'MilnorFibres.FlatVectors.flat_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `IsOpen U` (named `hU`)
  - `CLSOL.NoMirror cs U` (named `hN`)
  - `BOUNDM.IsFlatm cs m w U` (named `H`)
  - `z ∈ U`

`BOUNDM.of_flat`, file `Library/MilnorTools/OmmNonneg.lean`

```lean
theorem BOUNDM.of_flat {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (hM : F16.IsIrreducible M) {U : Set (B → ℂ)}
  (hU : IsOpen U) (hN : CLSOL.NoMirror cs U) {f : (B → ℂ) → ℂ} {w : (B → ℂ) → B → ℂ} (H : BOUNDM.IsFlatm cs m w U)
  (Hf : ∀ z ∈ U, f z = 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M z) (w z)) (z : B → ℂ) :
  z ∈ U → SOLM.IsSolm cs χ m f z ∧ HasFDerivAt f (LOC6Z.bil M (w z)) z
```

```text
'BOUNDM.of_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `IsOpen U` (named `hU`)
  - `CLSOL.NoMirror cs U` (named `hN`)
  - `BOUNDM.IsFlatm cs m w U` (named `H`)
  - `∀ z ∈ U, f z = 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M z) (w z)` (named `Hf`)
  - `z ∈ U`

`PLZ5.euler_at`, file `Library/MilnorSteps/SolEmpty.lean`

```lean
theorem PLZ5.euler_at {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} {f : (B → ℂ) → ℂ} {z : B → ℂ}
  (h : SOLM.IsSolm cs χ m f z) :
  ∀ᶠ (w : B → ℂ) in nhds z, AnalyticAt ℂ f w ∧ (fderiv ℂ f w) w = (↑m * ↑χ.order + 2) / 2 * f w
```

```text
'PLZ5.euler_at' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `SOLM.IsSolm cs χ m f z` (named `h`)

`PLZ5.sol_one`, file `Library/MilnorSteps/SolEmpty.lean`

```lean
theorem PLZ5.sol_one {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} [Subsingleton B] (l : B) {f : (B → ℂ) → ℂ} {z : B → ℂ}
  (h : SOLM.IsSolm cs χ m f z) {b : B →₀ ℝ} (hb : (CLFOLDOPP.pr M b) z ≠ 0) :
  ∃ (a : ℂ), f =ᶠ[nhds z] fun (w : B → ℂ) ↦ a * (CLFOLDOPP.pr M b) w ^ (m + 1)
```

```text
'PLZ5.sol_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Subsingleton B` (instance)
  - `SOLM.IsSolm cs χ m f z` (named `h`)
  - `(CLFOLDOPP.pr M b) z ≠ 0` (named `hb`)

`MilnorFibres.FlatScaling.scaling`, file `MilnorFibres/ShortProofs/FlatScaling.lean`

```lean
theorem MilnorFibres.FlatScaling.scaling {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (x : B → ℂ) (t : ℂ)
  {O : ℝ → Set (B → ℂ)} {w : ℝ → (B → ℂ) → B → ℂ} (h : MilnorFibres.FlatScaling.IsBranch cs m x t O w) :
  (∀ u ∈ Set.Icc 0 1, ∀ z ∈ O u, HasFDerivAt (MilnorFibres.FlatScaling.fl χ m (w u)) (LOC6Z.bil M (w u z)) z) ∧
    MilnorFibres.FlatScaling.fl χ m (w 1) (Complex.exp t • x) =
      Complex.exp ((↑m * ↑χ.order + 2) / 2 * t) * MilnorFibres.FlatScaling.fl χ m (w 0) x
```

```text
'MilnorFibres.FlatScaling.scaling' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `MilnorFibres.FlatScaling.IsBranch cs m x t O w` (named `h`)

`MilnorFibres.FlatScaling.branch_ex`, file `MilnorFibres/ShortProofs/FlatScaling.lean`

```lean
theorem MilnorFibres.FlatScaling.branch_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) {U : Set (B → ℂ)}
  (hU : IsOpen U) (hN : CLSOL.NoMirror cs U) {w : (B → ℂ) → B → ℂ} (H : BOUNDM.IsFlatm cs m w U) {x : B → ℂ}
  (hx : x ∈ U) (t : ℂ) :
  ∃ (O : ℝ → Set (B → ℂ)) (v : ℝ → (B → ℂ) → B → ℂ),
    MilnorFibres.FlatScaling.IsBranch cs m x t O v ∧ O 0 = U ∧ v 0 = w
```

```text
'MilnorFibres.FlatScaling.branch_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `IsOpen U` (named `hU`)
  - `CLSOL.NoMirror cs U` (named `hN`)
  - `BOUNDM.IsFlatm cs m w U` (named `H`)
  - `x ∈ U` (named `hx`)

`MilnorFibres.RankOneFlat.rank_one_flat`, file `MilnorFibres/ShortProofs/RankOneFlat.lean`

```lean
theorem MilnorFibres.RankOneFlat.rank_one_flat {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) [Subsingleton B] (l : B) (χ : F16.Bicolouring cs) (m : ℕ) :
  have x := fun (z : B → ℂ) ↦ (CLFOLDOPP.pr M (F16.simpleRoot l)) z;
  have w := fun (z : B → ℂ) ↦ x z ^ m • CLFOLDOPP.cv (F16.simpleRoot l);
  χ.order = 2 ∧
    (∀ (z : B → ℂ), x z = z l) ∧
      BOUNDM.IsFlatm cs m w {z : B → ℂ | x z ≠ 0} ∧
        (∀ (z : B → ℂ), HasFDerivAt (fun (y : B → ℂ) ↦ x y ^ (m + 1) / (↑m + 1)) (LOC6Z.bil M (w z)) z) ∧
          (∀ (z : B → ℂ), 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M z) (w z) = x z ^ (m + 1) / (↑m + 1)) ∧
            ∀ (f : (B → ℂ) → ℂ) (z : B → ℂ),
              x z ≠ 0 → SOLM.IsSolm cs χ m f z → ∃ (a : ℂ), f =ᶠ[nhds z] fun (y : B → ℂ) ↦ a * x y ^ (m + 1)
```

```text
'MilnorFibres.RankOneFlat.rank_one_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Subsingleton B` (instance)

`MilnorFibres.LocalSystem.local_system`, file `MilnorFibres/ShortProofs/LocalSystem.lean`

```lean
theorem MilnorFibres.LocalSystem.local_system {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) :
  (∀ (ι : Type) (V : ι → Set (B → ℂ)),
      (∀ (i : ι), IsOpen (V i)) →
        CLSOL.NoMirror cs (⋃ (i : ι), V i) →
          ∀ (f : ↑(⋃ (i : ι), V i) → ℂ),
            f ∈ MilnorFibres.LocalSystem.FlatFn cs χ m (⋃ (i : ι), V i) ↔
              ∀ (i : ι),
                (MilnorFibres.LocalSystem.res (Set.subset_iUnion V i)) f ∈
                  MilnorFibres.LocalSystem.FlatFn cs χ m (V i)) ∧
    (∀ (z : B → ℂ),
        (∀ b ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M b) z ≠ 0) →
          ∀ O ∈ nhds z, ∃ U ⊆ O, z ∈ U ∧ IsOpen U ∧ Convex ℝ U ∧ CLSOL.NoMirror cs U) ∧
      ∀ (U : Set (B → ℂ)),
        IsOpen U →
          Convex ℝ U →
            U.Nonempty →
              CLSOL.NoMirror cs U →
                Module.Finite ℂ ↥(MilnorFibres.LocalSystem.FlatFn cs χ m U) ∧
                  Module.finrank ℂ ↥(MilnorFibres.LocalSystem.FlatFn cs χ m U) = Fintype.card B ∧
                    ∀ (V : Set (B → ℂ)) (h : V ⊆ U),
                      IsOpen V →
                        IsPreconnected V →
                          V.Nonempty →
                            (∀ f ∈ MilnorFibres.LocalSystem.FlatFn cs χ m U,
                                (MilnorFibres.LocalSystem.res h) f ∈ MilnorFibres.LocalSystem.FlatFn cs χ m V) ∧
                              ∀ g ∈ MilnorFibres.LocalSystem.FlatFn cs χ m V,
                                ∃! f : ↑U → ℂ,
                                  f ∈ MilnorFibres.LocalSystem.FlatFn cs χ m U ∧
                                    (MilnorFibres.LocalSystem.res h) f = g
```

```text
'MilnorFibres.LocalSystem.local_system' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`BOUNDM.Omm`](VERIFY-DEFINITIONS.md#def-boundm-omm), [`BOUNDM.IsFlatm`](VERIFY-DEFINITIONS.md#def-boundm-isflatm), [`MilnorFibres.Integrable.Van`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-integrable-van), [`MilnorFibres.Integrable.rfl'`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-integrable-rfl-prime), [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`CLSOL.NoMirror`](VERIFY-DEFINITIONS-2.md#def-clsol-nomirror), [`LOC6Z.bil`](VERIFY-DEFINITIONS.md#def-loc6z-bil), [`Z3Flat.IsCont`](VERIFY-DEFINITIONS.md#def-z3flat-iscont), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`MilnorFibres.FlatScaling.IsBranch`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-flatscaling-isbranch), [`MilnorFibres.FlatScaling.fl`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-flatscaling-fl), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`MilnorFibres.LocalSystem.FlatFn`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-localsystem-flatfn), [`MilnorFibres.LocalSystem.res`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-localsystem-res).

### 3.2, lemma

Heading in `CORRESPONDENCE.md`: Lemma 3.2

**Printed text.**

> For each $j$ the flat functions on $C$ that vanish on the wall $\alpha_j=0$ of $C$ form a line, and this line contains a function $p_j$ that is real and positive on $C$. Near the open wall $p_j$ is $\alpha_j^{m+1}$ times a holomorphic function without zeros. It is zero at $\omega_l$ for $l\neq j$ and positive at $\omega_j$. The $p_j$ form a basis of the flat functions on $C$. Let $T_j$ be the half turn around the wall of $\alpha_j$ followed by $s_j$. One can scale the $p_j$ by positive numbers so that the functions
> \[
> q_i=p_i\ (i\in I_0),\qquad q_k=\ii^mp_k\ (k\in I_1)
> \]
> satisfy, for $i\in I_0$ and $k\in I_1$,
> \begin{equation}
> \begin{gathered}
> T_kq_i=q_i+\Gamma_{ik}q_k,\qquad T_iq_k=q_k+(-1)^m\Gamma_{ik}q_i,\\
> T_jq_j=(-1)^{m+1}q_j,\qquad T_jq_l=q_l\ \text{ for all other }j,l .
> \end{gathered}
> \end{equation}

**Status:** proved. **Assumptions:** none.

`Z3Wall.lem_wall`, file `Library/MilnorSteps/TurnCongr.lean`

```lean
theorem Z3Wall.lem_wall {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm : 1 ≤ m) {ω : B → B →₀ ℝ}
  (hω : F8.IsFundamentalWeights M ω) :
  ∃ (p : B → (B → ℂ) → ℂ),
    (∀ (j : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p j)) ∧
      (∀ (j : B), ∀ x ∈ OBEDGE.oCh M, (p j (OBEDGE.re2c x)).im = 0 ∧ 0 < (p j (OBEDGE.re2c x)).re) ∧
        (∀ (j : B), ∀ z ∈ closure (OBEDGE.tube M), (CLFOLDOPP.pr M (F16.simpleRoot j)) z = 0 → p j z = 0) ∧
          (∀ (j l : B), l ≠ j → p j (CLFOLDOPP.cv (ω l)) = 0) ∧
            (∀ (j : B), (p j (CLFOLDOPP.cv (ω j))).im = 0 ∧ 0 < (p j (CLFOLDOPP.cv (ω j))).re) ∧
              (∀ (j : B),
                  ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ),
                    IsOpen N ∧
                      (∀ (x : B → ℝ),
                          (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                            (∀ (k : B), k ≠ j → 0 < (OBEDGE.prR M (F16.simpleRoot k)) x) → OBEDGE.re2c x ∈ N) ∧
                        AnalyticOnNhd ℂ e N ∧
                          (∀ z ∈ N, e z ≠ 0) ∧
                            ∀ z ∈ N ∩ OBEDGE.tube M, p j z = (CLFOLDOPP.pr M (F16.simpleRoot j)) z ^ (m + 1) * e z) ∧
                (∀ (j : B) (f : (B → ℂ) → ℂ),
                    (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) →
                      ((∀ x ∈ OBEDGE.cCh M,
                          (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                            Filter.Tendsto f (nhdsWithin (OBEDGE.re2c x) (OBEDGE.tube M)) (nhds 0)) ↔
                        ∃ (a : ℂ), ∀ z ∈ OBEDGE.tube M, f z = a * p j z)) ∧
                  (∀ (f : (B → ℂ) → ℂ),
                      (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) →
                        ∃! a : B → ℂ, ∀ z ∈ OBEDGE.tube M, f z = ∑ i : B, a i * p i z) ∧
                    ∀ (j k : B),
                      HREALM.IsTurnm cs χ m 1 j (fun (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z)
                        (Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k)
```

```text
'Z3Wall.lem_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `F8.IsFundamentalWeights M ω` (named `hω`)

`MilnorFibres.PeriodExistence.real_form`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

```lean
theorem MilnorFibres.PeriodExistence.real_form {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm2 : 2 ≤ m) :
  ∃! R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ), Z3Flat.IsRl cs χ m R
```

```text
'MilnorFibres.PeriodExistence.real_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

`MilnorFibres.WallFunctions.wall_functions` (a second proof), file `MilnorFibres/ShortProofs/WallFunctions.lean`

```lean
theorem MilnorFibres.WallFunctions.wall_functions {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm : 1 ≤ m)
  {ω : B → B →₀ ℝ} (hω : F8.IsFundamentalWeights M ω) :
  ∃ (p : B → (B → ℂ) → ℂ),
    (∀ (j : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p j)) ∧
      (∀ (j : B), ∀ x ∈ OBEDGE.oCh M, (p j (OBEDGE.re2c x)).im = 0 ∧ 0 < (p j (OBEDGE.re2c x)).re) ∧
        (∀ (j : B), ∀ z ∈ closure (OBEDGE.tube M), (CLFOLDOPP.pr M (F16.simpleRoot j)) z = 0 → p j z = 0) ∧
          (∀ (j l : B), l ≠ j → p j (CLFOLDOPP.cv (ω l)) = 0) ∧
            (∀ (j : B), (p j (CLFOLDOPP.cv (ω j))).im = 0 ∧ 0 < (p j (CLFOLDOPP.cv (ω j))).re) ∧
              (∀ (j : B),
                  ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ),
                    IsOpen N ∧
                      (∀ (x : B → ℝ),
                          (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                            (∀ (k : B), k ≠ j → 0 < (OBEDGE.prR M (F16.simpleRoot k)) x) → OBEDGE.re2c x ∈ N) ∧
                        AnalyticOnNhd ℂ e N ∧
                          (∀ z ∈ N, e z ≠ 0) ∧
                            ∀ z ∈ N ∩ OBEDGE.tube M, p j z = (CLFOLDOPP.pr M (F16.simpleRoot j)) z ^ (m + 1) * e z) ∧
                (∀ (j : B) (f : (B → ℂ) → ℂ),
                    (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) →
                      ((∀ x ∈ OBEDGE.cCh M,
                          (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                            Filter.Tendsto f (nhdsWithin (OBEDGE.re2c x) (OBEDGE.tube M)) (nhds 0)) ↔
                        ∃ (a : ℂ), ∀ z ∈ OBEDGE.tube M, f z = a * p j z)) ∧
                  (∀ (f : (B → ℂ) → ℂ),
                      (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) →
                        ∃! a : B → ℂ, ∀ z ∈ OBEDGE.tube M, f z = ∑ i : B, a i * p i z) ∧
                    ∀ (j k : B),
                      HREALM.IsTurnm cs χ m 1 j (fun (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z)
                        (Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k)
```

```text
'MilnorFibres.WallFunctions.wall_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `F8.IsFundamentalWeights M ω` (named `hω`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F8.IsFundamentalWeights`](VERIFY.md#def-f8-isfundamentalweights), [`BOUNDM.BVm`](VERIFY.md#def-boundm-bvm), [`OBEDGE.tube`](VERIFY.md#def-obedge-tube), [`OBEDGE.oCh`](VERIFY-DEFINITIONS-2.md#def-obedge-och), [`OBEDGE.re2c`](VERIFY-DEFINITIONS-2.md#def-obedge-re2c), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv), [`OBEDGE.prR`](VERIFY-DEFINITIONS-2.md#def-obedge-prr), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`OBEDGE.cCh`](VERIFY-DEFINITIONS-2.md#def-obedge-cch), [`HREALM.IsTurnm`](VERIFY-DEFINITIONS-2.md#def-hrealm-isturnm), [`ODDPLAN.uS`](VERIFY.md#def-oddplan-us), [`Z3Wall.Tq`](VERIFY-DEFINITIONS.md#def-z3wall-tq), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl).

### 3.3, definition

Heading in `CORRESPONDENCE.md`: Definition 3.3

**Printed text.**

> Let $\Sig(W)$ be the set of the points $x\in\VC$ such that, for one sector at $x$, all real flat functions on this sector have a real limit at $x$.

**Status:** definition. **Assumptions:** none.

`MilnorFibres.Sectors.sig_sector`, file `MilnorFibres/ShortProofs/Sectors.lean`

```lean
theorem MilnorFibres.Sectors.sig_sector {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M)
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} (hR : HREALM.IsRealFormm cs χ m R) (x : B → ℂ) :
  (x ∈ Z3Flat.Sig cs χ m R ↔
      ∃ (S : Set (B → ℂ)),
        Z3Flat.IsSector cs x S ∧
          ∀ (f : (B → ℂ) → ℂ),
            ((∀ z ∈ S, SOLM.IsSolm cs χ m f z) ∧ ∀ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e ∈ S → f ∈ R e) →
              ∃ (y : ℝ), Filter.Tendsto f (nhdsWithin x S) (nhds ↑y)) ∧
    (∃ (S : Set (B → ℂ)), Z3Flat.IsSector cs x S) ∧
      ∀ (S : Set (B → ℂ)), Z3Flat.IsSector cs x S → (x ∈ Z3Flat.Sig cs χ m R ↔ Z3Flat.RLim cs χ m R x S)
```

```text
'MilnorFibres.Sectors.sig_sector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `HREALM.IsRealFormm cs χ m R` (named `hR`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`HREALM.IsRealFormm`](VERIFY.md#def-hrealm-isrealformm), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`Z3Flat.IsSector`](VERIFY.md#def-z3flat-issector), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`Z3Flat.RLim`](VERIFY.md#def-z3flat-rlim).

### 3.4, lemma

Heading in `CORRESPONDENCE.md`: Lemma 3.4

**Printed text.**

> The set $\Sig(W)$ is closed in $\VC$, stable under $W$ and under scaling by positive numbers.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RealLocus.sig_closed_stable`, file `MilnorFibres/ShortProofs/RealLocus.lean`

```lean
theorem MilnorFibres.RealLocus.sig_closed_stable {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm : 1 ≤ m) :
  (∃! R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ), Z3Flat.IsRl cs χ m R) ∧
    ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
      Z3Flat.IsRl cs χ m R →
        IsClosed (Z3Flat.Sig cs χ m R) ∧
          (∀ (g : W), ∀ x ∈ Z3Flat.Sig cs χ m R, (CLHREAL.wC cs g) x ∈ Z3Flat.Sig cs χ m R) ∧
            ∀ (r : ℝ), 0 < r → ∀ x ∈ Z3Flat.Sig cs χ m R, ↑r • x ∈ Z3Flat.Sig cs χ m R
```

```text
'MilnorFibres.RealLocus.sig_closed_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`CLHREAL.wC`](VERIFY-DEFINITIONS-2.md#def-clhreal-wc).

### 3.6, definition

Heading in `CORRESPONDENCE.md`: Definition 3.6

**Printed text.**

> The \emph{period cone} is $\Kper=\Psi(C_1)\setminus\{0\}$.

**Status:** definition. **Assumptions:** none; the theorem with the name LV1.* is for every m >= 1, the other one is for m >= 2.

`MilnorFibres.PeriodCone.period_cone`, file `MilnorFibres/ShortProofs/PeriodCone.lean`

```lean
theorem MilnorFibres.PeriodCone.period_cone {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hP : Z3Per.IsPR cs χ st m R Φ') :
  SETCMP.KC cs χ st m Φ' = CLFOLDOPP.vc cs '' ⇑Φ'.symm '' SETCMP.Cone1 cs χ st m \ {0} ∧
    (IsClosed (Subtype.val ⁻¹' SETCMP.KC cs χ st m Φ') ∧
        (∀ (g : MILROT.GG cs (m * χ.order + 2)), ∀ z ∈ SETCMP.KC cs χ st m Φ', g • z ∈ SETCMP.KC cs χ st m Φ') ∧
          ∀ (r : ℝ), 0 < r → ∀ z ∈ SETCMP.KC cs χ st m Φ', ↑r • z ∈ SETCMP.KC cs χ st m Φ') ∧
      ((∀ (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m),
            MILROT.rc χ (MILROT.vv (g • v)) = g • MILROT.rc χ (MILROT.vv v)) ∧
          N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m))
              ↥(MILROT.KK hM χ hm2 hst hP.hol) ∧
            ∃ (e : HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ MilnorFibres.PeriodCone.Ray (MILROT.KK hM χ hm2 hst hP.hol)),
              ∀ (g : MILROT.GG cs (m * χ.order + 2)) (x : HXP3T95HT.R (MILROT.Kx χ m)), e (g • x) = g • e x) ∧
        SETCMP.KC cs χ st m Φ' ⊆ Z3Flat.Sig cs χ m R
```

```text
'MilnorFibres.PeriodCone.period_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Z3Per.IsPR cs χ st m R Φ'` (named `hP`)

`LV1.MilnorFibres.PeriodCone.period_cone`: see the entry 3.7 below.

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Z3Per.IsPR`](VERIFY.md#def-z3per-ispr), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`SETCMP.Cone1`](VERIFY.md#def-setcmp-cone1), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.rc`](VERIFY-DEFINITIONS.md#def-milrot-rc), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`MILROT.vtA`](VERIFY.md#def-milrot-vta), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.KK`](VERIFY.md#def-milrot-kk), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`MilnorFibres.PeriodCone.Ray`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-ray), [`MilnorFibres.PeriodCone.instTopologicalSpaceRay`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-insttopologicalspaceray), [`MilnorFibres.PeriodCone.instMulActionRay`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-instmulactionray), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig).

### 3.7, proposition

Heading in `CORRESPONDENCE.md`: Proposition 3.7

**Printed text.**

> \begin{enumerate}
> \item $\Kper$ is closed in $\VC\setminus\{0\}$ and stable under $G$ and under scaling by positive numbers.
> \item Let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as the rotation $R$. Then $|\CPF^{(m)}(W)|$ and $\Kper$ are $G$-homotopy equivalent, and $\Kper/\R_{>0}$ is $G$-homeomorphic to $|\CPF^{(m)}(W)|$.
> \item $\Kper\subset\Sig(W)$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none; the theorems with the names LV1.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.PeriodCone.period_cone`: see its first entry in this part of the guide.

`LV1.MilnorFibres.PeriodCone.period_cone`, file `MilnorFibres/ShortProofs/AllLevelsCriterion.lean`

```lean
theorem LV1.MilnorFibres.PeriodCone.period_cone {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hP : Z3Per.IsPR cs χ st m R Φ') :
  SETCMP.KC cs χ st m Φ' = CLFOLDOPP.vc cs '' ⇑Φ'.symm '' SETCMP.Cone1 cs χ st m \ {0} ∧
    (IsClosed (Subtype.val ⁻¹' SETCMP.KC cs χ st m Φ') ∧
        (∀ (g : MILROT.GG cs (m * χ.order + 2)), ∀ z ∈ SETCMP.KC cs χ st m Φ', g • z ∈ SETCMP.KC cs χ st m Φ') ∧
          ∀ (r : ℝ), 0 < r → ∀ z ∈ SETCMP.KC cs χ st m Φ', ↑r • z ∈ SETCMP.KC cs χ st m Φ') ∧
      ((∀ (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m),
            MILROT.rc χ (MILROT.vv (g • v)) = g • MILROT.rc χ (MILROT.vv v)) ∧
          N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m))
              ↥(LV1.MILROT.KK hM χ hm2 hst hP.hol) ∧
            ∃ (e : HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ MilnorFibres.PeriodCone.Ray (LV1.MILROT.KK hM χ hm2 hst hP.hol)),
              ∀ (g : MILROT.GG cs (m * χ.order + 2)) (x : HXP3T95HT.R (MILROT.Kx χ m)), e (g • x) = g • e x) ∧
        SETCMP.KC cs χ st m Φ' ⊆ Z3Flat.Sig cs χ m R
```

```text
'LV1.MilnorFibres.PeriodCone.period_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Z3Per.IsPR cs χ st m R Φ'` (named `hP`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Z3Per.IsPR`](VERIFY.md#def-z3per-ispr), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`SETCMP.Cone1`](VERIFY.md#def-setcmp-cone1), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.rc`](VERIFY-DEFINITIONS.md#def-milrot-rc), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`MILROT.vtA`](VERIFY.md#def-milrot-vta), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.KK`](VERIFY.md#def-milrot-kk), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`MilnorFibres.PeriodCone.Ray`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-ray), [`MilnorFibres.PeriodCone.instTopologicalSpaceRay`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-insttopologicalspaceray), [`MilnorFibres.PeriodCone.instMulActionRay`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-instmulactionray), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`LV1.MILROT.vtA`](VERIFY-DEFINITIONS-2.md#def-lv1-milrot-vta), [`LV1.MILROT.KK`](VERIFY-DEFINITIONS-2.md#def-lv1-milrot-kk).

### 3.7, part (3) of the proposition, for every m >= 1

Heading in `CORRESPONDENCE.md`: Proposition 3.7

**Printed text.**

> \begin{enumerate}
> \item $\Kper$ is closed in $\VC\setminus\{0\}$ and stable under $G$ and under scaling by positive numbers.
> \item Let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as the rotation $R$. Then $|\CPF^{(m)}(W)|$ and $\Kper$ are $G$-homotopy equivalent, and $\Kper/\R_{>0}$ is $G$-homeomorphic to $|\CPF^{(m)}(W)|$.
> \item $\Kper\subset\Sig(W)$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`K1.LevelOneForms.cone_sig`, file `MilnorFibres/ShortProofs/LevelOneTypes.lean`

```lean
theorem K1.LevelOneForms.cone_sig {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hP : Z3Per.IsPR cs χ st m R Φ') :
  SETCMP.KC cs χ st m Φ' ⊆ Z3Flat.Sig cs χ m R
```

```text
'K1.LevelOneForms.cone_sig' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Z3Per.IsPR cs χ st m R Φ'` (named `hP`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Z3Per.IsPR`](VERIFY.md#def-z3per-ispr), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig).

### Section 4.1, text of the section: (4.1), (4.2) and the same relation for the cone C_1

Heading in `CORRESPONDENCE.md`: Section 4.1: the relations (4.1) and (4.2)

**Printed text.**

> Let $z\in C_1$ and $0\le t\le\pi/2$. For each facet $A$ the $\rho_1(v)$ and the $\rho_2(v)$, $v\in A$, together span a cone of the fan (Section 2.2). So $\cos t\,z+\sin t\,\zeta z$ is in the cone for a pair $(A,A)$, with the first part $\cos t\,z$ and the second part $\sin t\,\zeta z$, and
> \[\tag{4.1}
> \Psi(\cos t\,z+\sin t\,\zeta z)=e^{\ii t/\kappa}\,\Psi(z)\qquad(z\in C_1,\ 0\le t\le\pi/2).
> \]
> This is shown at the end of Appendix A.10. It has the following consequence, which we use in Section 7. Let $x$ and $ux$ be in $\Kper$ with $|u|=1$. Then
> \[\tag{4.2}
> u^D=1 .
> \]
>
> The relation (4.2) also holds for the cone $C_1\setminus\{0\}$ of the fan in the place of $\Kper$, and there it does not need $\Psi$. We give this second proof for Remark 9.3, where the identity takes the place of $\Psi$ and where its formula is used again. Let $z\ne0$ be in the cone of a facet $A$ in $C_1$. For $0<\beta\le\pi/D$ we have
> \[
> e^{\ii\beta}z=\frac{\sin(\pi/D-\beta)}{\sin(\pi/D)}\,z+\frac{\sin\beta}{\sin(\pi/D)}\,\zeta z
> \]
> with coefficients $\ge0$ and $>0$. So this point is in the cone for the pair $(A,A)$ and its second part is not $0$, and it is not in $C_1$. As $C_1$ is stable under $\mu_D$, (4.2) follows as before.

**Status:** proved. **Assumptions:** none; the theorems of RotationAllLevels, TwoTermAllLevels, rot_split and RotationArcs.arc are for every m >= 1, the others are for m >= 2.

`MILROT.arc`, file `Library/MilnorTools/HopfGeTwo.lean`

```lean
theorem MILROT.arc {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {z : B → ℂ}
  (hz : z ∈ SETCMP.KC cs χ st m Φ') {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
  (MILROT.kap cs).symm ((MILROT.Ps Φ') (Complex.exp (↑(t / EXTENDM.ka χ m) * Complex.I) • z)) =
    Real.cos t • (MILROT.kap cs).symm ((MILROT.Ps Φ') z) +
      Real.sin t • (VIII11M.ze χ m) ((MILROT.kap cs).symm ((MILROT.Ps Φ') z))
```

```text
'MILROT.arc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `z ∈ SETCMP.KC cs χ st m Φ'` (named `hz`)
  - `t ∈ Set.Icc 0 (Real.pi / 2)` (named `ht`)

`MILROT.circ`, file `Library/MilnorTools/HopfGeTwo.lean`

```lean
theorem MILROT.circ {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {z : B → ℂ}
  (hz : z ∈ SETCMP.KC cs χ st m Φ') {u : ℂ} (hu : ‖u‖ = 1) (h : u • z ∈ SETCMP.KC cs χ st m Φ') :
  u ^ (m * χ.order + 2) = 1
```

```text
'MILROT.circ' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `z ∈ SETCMP.KC cs χ st m Φ'` (named `hz`)
  - `‖u‖ = 1` (named `hu`)
  - `u • z ∈ SETCMP.KC cs χ st m Φ'` (named `h`)

`CONESEP.separation`, file `MilnorFibres/ShortProofs/ConeSeparation.lean`

```lean
theorem CONESEP.separation {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) (hx0 : x ≠ 0) {u : ℂ} (hu : ‖u‖ = 1)
  (h : u • x ∈ CONESEP.C1 cs χ st m) : u ^ (m * χ.order + 2) = 1
```

```text
'CONESEP.separation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `x ∈ CONESEP.C1 cs χ st m` (named `hx`)
  - `x ≠ 0` (named `hx0`)
  - `‖u‖ = 1` (named `hu`)
  - `u • x ∈ CONESEP.C1 cs χ st m` (named `h`)

`CONESEP.fp_rot`, file `MilnorFibres/ShortProofs/ConeSeparation.lean`

```lean
theorem CONESEP.fp_rot {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ CONESEP.al χ m) :
  CONESEP.fp χ st m (Complex.exp (↑β * Complex.I) • x) =
    ↑(Real.sin (CONESEP.al χ m - β) / Real.sin (CONESEP.al χ m)) • x
```

```text
'CONESEP.fp_rot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `x ∈ CONESEP.C1 cs χ st m` (named `hx`)
  - `0 ≤ β` (named `h0`)
  - `β ≤ CONESEP.al χ m` (named `h1`)

`CONESEP.rot_split`, file `MilnorFibres/ShortProofs/ConeSeparation.lean`

```lean
theorem CONESEP.rot_split {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (z : (B →₀ ℝ) × (B →₀ ℝ)) (β : ℝ) :
  (ROTCM.rotL B β) z =
    (Real.sin (CONESEP.al χ m - β) / Real.sin (CONESEP.al χ m)) • z +
      (Real.sin β / Real.sin (CONESEP.al χ m)) • (VIII11M.ze χ m) z
```

```text
'CONESEP.rot_split' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)

`CONESEP.two_term`, file `MilnorFibres/ShortProofs/TwoTerm.lean`

```lean
theorem CONESEP.two_term {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) :
  (∀ (β : ℝ),
      0 ≤ β →
        β ≤ CONESEP.al χ m →
          ∃ (a : ℝ) (b : ℝ),
            a = Real.sin (CONESEP.al χ m - β) / Real.sin (CONESEP.al χ m) ∧
              b = Real.sin β / Real.sin (CONESEP.al χ m) ∧
                0 ≤ a ∧
                  0 ≤ b ∧
                    (0 < β → 0 < b) ∧
                      Complex.exp (↑β * Complex.I) • x =
                          ↑a • x + ↑b • Complex.exp (↑(CONESEP.al χ m) * Complex.I) • x ∧
                        CONESEP.fp χ st m (Complex.exp (↑β * Complex.I) • x) = ↑a • x ∧
                          (0 < β →
                            x ≠ 0 →
                              ↑b • Complex.exp (↑(CONESEP.al χ m) * Complex.I) • x ≠ 0 ∧
                                Complex.exp (↑β * Complex.I) • x ∉ CONESEP.C1 cs χ st m)) ∧
    ∀ (u : ℂ), u ^ (m * χ.order + 2) = 1 → u • x ∈ CONESEP.C1 cs χ st m
```

```text
'CONESEP.two_term' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `x ∈ CONESEP.C1 cs χ st m` (named `hx`)

`MilnorFibres.RotationAllLevels.arc_all`, file `MilnorFibres/ShortProofs/RotationAllLevels.lean`

```lean
theorem MilnorFibres.RotationAllLevels.arc_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {x : B → ℂ}
  (hx : x ∈ SETCMP.KC cs χ st m Φ') {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.pi / 2)) :
  (MILROT.kap cs).symm ((MILROT.Ps Φ') (Complex.exp (↑(t / EXTENDM.ka χ m) * Complex.I) • x)) =
    Real.cos t • (MILROT.kap cs).symm ((MILROT.Ps Φ') x) +
      Real.sin t • (VIII11M.ze χ m) ((MILROT.kap cs).symm ((MILROT.Ps Φ') x))
```

```text
'MilnorFibres.RotationAllLevels.arc_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`: `Φ'` has the properties of the inverse of the period map)
  - `x` is in the cone, `t ∈ Set.Icc 0 (Real.pi / 2)`

`MilnorFibres.RotationAllLevels.circ_all`, file `MilnorFibres/ShortProofs/RotationAllLevels.lean`

```lean
theorem MilnorFibres.RotationAllLevels.circ_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {x : B → ℂ}
  (hx : x ∈ SETCMP.KC cs χ st m Φ') {u : ℂ} (hu : ‖u‖ = 1) (h : u • x ∈ SETCMP.KC cs χ st m Φ') :
  u ^ (m * χ.order + 2) = 1
```

```text
'MilnorFibres.RotationAllLevels.circ_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`: `Φ'` has the properties of the inverse of the period map)
  - `x` and `u • x` are in the cone, `‖u‖ = 1`

`MilnorFibres.RotationAllLevels.separation_all`, file `MilnorFibres/ShortProofs/RotationAllLevels.lean`

```lean
theorem MilnorFibres.RotationAllLevels.separation_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) (hx0 : x ≠ 0) {u : ℂ} (hu : ‖u‖ = 1) (h : u • x ∈ CONESEP.C1 cs χ st m) :
  u ^ (m * χ.order + 2) = 1
```

```text
'MilnorFibres.RotationAllLevels.separation_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `x ≠ 0`, `x` and `u • x` are in `C1`, `‖u‖ = 1`

`MilnorFibres.RotationAllLevels.first_part_all`, file `MilnorFibres/ShortProofs/RotationAllLevels.lean`

```lean
theorem MilnorFibres.RotationAllLevels.first_part_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ CONESEP.al χ m) :
  CONESEP.fp χ st m (Complex.exp (↑β * Complex.I) • x) =
    ↑(Real.sin (CONESEP.al χ m - β) / Real.sin (CONESEP.al χ m)) • x
```

```text
'MilnorFibres.RotationAllLevels.first_part_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `x` is in `C1`, `0 ≤ β ≤ CONESEP.al χ m` (`= π/D`)

`MilnorFibres.TwoTermAllLevels.two_term_all`, file `MilnorFibres/ShortProofs/TwoTermAllLevels.lean`

```lean
theorem MilnorFibres.TwoTermAllLevels.two_term_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {x : B → ℂ} (hx : x ∈ CONESEP.C1 cs χ st m) :
  (∀ (β : ℝ),
      0 ≤ β →
        β ≤ CONESEP.al χ m →
          ∃ (a : ℝ) (b : ℝ),
            a = Real.sin (CONESEP.al χ m - β) / Real.sin (CONESEP.al χ m) ∧
              b = Real.sin β / Real.sin (CONESEP.al χ m) ∧
                0 ≤ a ∧
                  0 ≤ b ∧
                    (0 < β → 0 < b) ∧
                      Complex.exp (↑β * Complex.I) • x = ↑a • x + ↑b • Complex.exp (↑(CONESEP.al χ m) * Complex.I) • x ∧
                        CONESEP.fp χ st m (Complex.exp (↑β * Complex.I) • x) = ↑a • x ∧
                          (0 < β →
                            x ≠ 0 →
                              ↑b • Complex.exp (↑(CONESEP.al χ m) * Complex.I) • x ≠ 0 ∧
                                Complex.exp (↑β * Complex.I) • x ∉ CONESEP.C1 cs χ st m)) ∧
    ∀ (u : ℂ), u ^ (m * χ.order + 2) = 1 → u • x ∈ CONESEP.C1 cs χ st m
```

```text
'MilnorFibres.TwoTermAllLevels.two_term_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `x` is in `C1`

`MilnorFibres.TwoTermAllLevels.stable_all`, file `MilnorFibres/ShortProofs/TwoTermAllLevels.lean`

```lean
theorem MilnorFibres.TwoTermAllLevels.stable_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {u : ℂ} (hu : u ^ (m * χ.order + 2) = 1) (x : B → ℂ) : u • x ∈ CONESEP.C1 cs χ st m ↔ x ∈ CONESEP.C1 cs χ st m
```

```text
'MilnorFibres.TwoTermAllLevels.stable_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `u ^ (m * χ.order + 2) = 1`

`MilnorFibres.RotationArcs.arc`: see the entry 9.3 in [VERIFY-OTHER-2.md](VERIFY-OTHER-2.md).

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`MILROT.kap`](VERIFY-DEFINITIONS.md#def-milrot-kap), [`MILROT.Ps`](VERIFY-DEFINITIONS.md#def-milrot-ps), [`EXTENDM.ka`](VERIFY-DEFINITIONS.md#def-extendm-ka), [`VIII11M.ze`](VERIFY-DEFINITIONS.md#def-viii11m-ze), [`CONESEP.C1`](VERIFY-DEFINITIONS-2.md#def-conesep-c1), [`CONESEP.al`](VERIFY-DEFINITIONS-2.md#def-conesep-al), [`CONESEP.fp`](VERIFY-DEFINITIONS-2.md#def-conesep-fp), [`ROTCM.rotL`](VERIFY.md#def-rotcm-rotl).

### 4.2, lemma

Heading in `CORRESPONDENCE.md`: Lemma 4.2

**Printed text.**

> There is a continuous $G$-map $\varrho\colon\VC\to\Kper\cup\{0\}$ that is the identity on $\Kper\cup\{0\}$ and is $0$ exactly on $\zeta\Kper\cup\{0\}$.

**Status:** proved. **Assumptions:** none; the theorems with the names LV1.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.GoodForms.retract`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.retract {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  ∃ (r : C(B → ℂ, B → ℂ)),
    (∀ (g : MILROT.GG cs (m * χ.order + 2)) (z : B → ℂ), r (g • z) = g • r z) ∧
      (∀ (z : B → ℂ), r z ∈ insert 0 (SETCMP.KC cs χ st m Φ')) ∧
        (∀ z ∈ insert 0 (SETCMP.KC cs χ st m Φ'), r z = z) ∧
          ∀ (z : B → ℂ),
            r z = 0 ↔
              z = 0 ∨ ∃ y ∈ SETCMP.KC cs χ st m Φ', z = Complex.exp (↑(Real.pi / (↑m * ↑χ.order + 2)) * Complex.I) • y
```

```text
'MilnorFibres.GoodForms.retract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

`LV1.MilnorFibres.GoodForms.retract`, file `MilnorFibres/ShortProofs/AllLevelsCriterion.lean`

```lean
theorem LV1.MilnorFibres.GoodForms.retract {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  ∃ (r : C(B → ℂ, B → ℂ)),
    (∀ (g : MILROT.GG cs (m * χ.order + 2)) (z : B → ℂ), r (g • z) = g • r z) ∧
      (∀ (z : B → ℂ), r z ∈ insert 0 (SETCMP.KC cs χ st m Φ')) ∧
        (∀ z ∈ insert 0 (SETCMP.KC cs χ st m Φ'), r z = z) ∧
          ∀ (z : B → ℂ),
            r z = 0 ↔
              z = 0 ∨ ∃ y ∈ SETCMP.KC cs χ st m Φ', z = Complex.exp (↑(Real.pi / (↑m * ↑χ.order + 2)) * Complex.I) • y
```

```text
'LV1.MilnorFibres.GoodForms.retract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc).

### 4.3, lemma

Heading in `CORRESPONDENCE.md`: Lemma 4.3

**Printed text.**

> Let $X$ and $Y$ be homotopy equivalent to wedges of $N$ spheres of the same dimension $k\ge0$, and let $f\colon X\to Y$ and $r\colon Y\to X$ be maps with $rf\simeq\id_X$. Then $f$ is a homotopy equivalence.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.GoodForms.hopf`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.hopf {N k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (hX : Nonempty (ContinuousMap.HomotopyEquiv X (N3REC.Wdg N k)))
  (hY : Nonempty (ContinuousMap.HomotopyEquiv Y (N3REC.Wdg N k))) (f : C(X, Y)) (r : C(Y, X))
  (h : (r.comp f).Homotopic (ContinuousMap.id X)) : ∃ (e : ContinuousMap.HomotopyEquiv X Y), e.toFun = f
```

```text
'MilnorFibres.GoodForms.hopf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Nonempty (ContinuousMap.HomotopyEquiv X (N3REC.Wdg N k))` (named `hX`)
  - `Nonempty (ContinuousMap.HomotopyEquiv Y (N3REC.Wdg N k))` (named `hY`)
  - `(r.comp f).Homotopic (ContinuousMap.id X)` (named `h`)

Definitions of the project in these statements: [`N3REC.Wdg`](VERIFY.md#def-n3rec-wdg), [`TopCat.sphereWedge`](VERIFY.md#def-topcat-spherewedge).

### 4.4, lemma

Heading in `CORRESPONDENCE.md`: Lemma 4.4

**Printed text.**

> Let $P_0$ be a homogeneous $W$-invariant polynomial of degree $D$ and $Q$ a good form. For all but finitely many $t\in\C$ the form $P_0+tQ$ is good. If $\Re P_0>0$ on $\Kper$, then $\Re(P_0+tQ)>0$ on $\Kper$ for all sufficiently small $t$.

**Status:** proved. **Assumptions:** none; near_pos_all is the second sentence for every m >= 1, near_pos is for m >= 2.

`MilnorFibres.GoodForms.near_all`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.near_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} (hD : D ≠ 0) {P Q : MvPolynomial B ℂ} (h1 : P.IsHomogeneous D)
  (h2 : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P)
  (hQ : MILROT.IsGood cs D Q) : {t : ℂ | ¬MILROT.IsGood cs D (P + MvPolynomial.C t * Q)}.Finite
```

```text
'MilnorFibres.GoodForms.near_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `D ≠ 0` (named `hD`)
  - `P.IsHomogeneous D` (named `h1`)
  - `∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P` (named `h2`)
  - `MILROT.IsGood cs D Q` (named `hQ`)

`MilnorFibres.GoodForms.near_pos`, file `MilnorFibres/ShortProofs/GoodForms.lean`

```lean
theorem MilnorFibres.GoodForms.near_pos {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {P Q : MvPolynomial B ℂ}
  (h1 : P.IsHomogeneous (m * χ.order + 2)) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q)
  (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) :
  ∃ ε > 0,
    ∀ (t : ℂ), ‖t‖ < ε → ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) (P + MvPolynomial.C t * Q)).re
```

```text
'MilnorFibres.GoodForms.near_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `P.IsHomogeneous (m * χ.order + 2)` (named `h1`)
  - `MILROT.IsGood cs (m * χ.order + 2) Q` (named `hQ`)
  - `∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re` (named `hpos`)

`MilnorFibres.NearPosAllLevels.near_pos_all`, file `MilnorFibres/ShortProofs/NearPosAllLevels.lean`

```lean
theorem MilnorFibres.NearPosAllLevels.near_pos_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {P Q : MvPolynomial B ℂ}
  (hP : P.IsHomogeneous (m * χ.order + 2)) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q)
  (hpos : ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) :
  ∃ ε > 0, ∀ (t : ℂ), ‖t‖ < ε → ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) (P + MvPolynomial.C t * Q)).re
```

```text
'MilnorFibres.NearPosAllLevels.near_pos_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`: `Φ'` has the properties of the inverse of the period map)
  - `P.IsHomogeneous (m * χ.order + 2)`, `MILROT.IsGood cs (m * χ.order + 2) Q`, and the real part of `P` is positive on the cone

Definitions of the project in these statements: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc).

### 5.3, example

Heading in `CORRESPONDENCE.md`: Example 5.3

**Printed text.**

> (1) For $W=\mathfrak S_N$ acting on the vectors with sum $0$, take the coefficient of $T^{mN+2}$ in $\prod_{i=1}^N(1-x_iT)^{(mN+1)/N}$. (2) In the types $B_n$ and $D_n$ the number $D$ is even, and $\sum x_i^D$ is good. (3) In type $I_2(k)$ choose coordinates $u,v$ of $\VC$ such that the reflections are $(u,v)\mapsto(\xi v,\xi^{-1}u)$ with $\xi^k=1$. Then $uv(u^{mk}+v^{mk})$ is good. At a critical point $v((mk+1)u^{mk}+v^{mk})=0$ and $u(u^{mk}+(mk+1)v^{mk})=0$, and this gives $u=v=0$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.ClassicalForms.classical_forms`, file `MilnorFibres/ShortProofs/ClassicalForms.lean`

```lean
theorem MilnorFibres.ClassicalForms.classical_forms :
  (∀ (N m : ℕ),
      MilnorFibres.ClassicalForms.IsGoodOn (MilnorFibres.ClassicalForms.sumZero N)
        {g : (Fin N → ℂ) → Fin N → ℂ | ∃ (σ : Equiv.Perm (Fin N)), g = fun (x : Fin N → ℂ) ↦ x ∘ ⇑σ} (m * N + 2)
        (MilnorFibres.ClassicalForms.symForm N m)) ∧
    (∀ (n m : ℕ),
        1 ≤ n →
          Even (m * (2 * n) + 2) ∧
            MilnorFibres.ClassicalForms.IsGoodOn ⊤
              {g : (Fin n → ℂ) → Fin n → ℂ |
                ∃ (σ : Equiv.Perm (Fin n)) (e : Fin n → ℂ),
                  (∀ (i : Fin n), e i = 1 ∨ e i = -1) ∧ g = fun (x : Fin n → ℂ) (i : Fin n) ↦ e i * x (σ i)}
              (m * (2 * n) + 2) (MilnorFibres.ClassicalForms.powerForm n (m * (2 * n) + 2))) ∧
      (∀ (n m : ℕ),
          2 ≤ n →
            Even (m * (2 * (n - 1)) + 2) ∧
              MilnorFibres.ClassicalForms.IsGoodOn ⊤
                {g : (Fin n → ℂ) → Fin n → ℂ |
                  ∃ (σ : Equiv.Perm (Fin n)) (e : Fin n → ℂ),
                    (∀ (i : Fin n), e i = 1 ∨ e i = -1) ∧
                      ∏ i : Fin n, e i = 1 ∧ g = fun (x : Fin n → ℂ) (i : Fin n) ↦ e i * x (σ i)}
                (m * (2 * (n - 1)) + 2) (MilnorFibres.ClassicalForms.powerForm n (m * (2 * (n - 1)) + 2))) ∧
        ∀ (k m : ℕ),
          1 ≤ k →
            1 ≤ m →
              MilnorFibres.ClassicalForms.IsGoodOn ⊤
                  {g : (Fin (Nat.succ 0).succ → ℂ) → Fin (Nat.succ 0).succ → ℂ |
                    ∃ (ξ : ℂ), ξ ^ k = 1 ∧ g = fun (x : Fin (Nat.succ 0).succ → ℂ) ↦ ![ξ * x 1, ξ⁻¹ * x 0]}
                  (m * k + 2) (MilnorFibres.ClassicalForms.dihForm (m * k)) ∧
                ∀ (x : Fin 2 → ℂ),
                  (MvPolynomial.eval x) ((MvPolynomial.pderiv 0) (MilnorFibres.ClassicalForms.dihForm (m * k))) =
                      x 1 * ((↑(m * k) + 1) * x 0 ^ (m * k) + x 1 ^ (m * k)) ∧
                    (MvPolynomial.eval x) ((MvPolynomial.pderiv 1) (MilnorFibres.ClassicalForms.dihForm (m * k))) =
                      x 0 * (x 0 ^ (m * k) + (↑(m * k) + 1) * x 1 ^ (m * k))
```

```text
'MilnorFibres.ClassicalForms.classical_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

Definitions of the project in these statements: [`MilnorFibres.ClassicalForms.IsGoodOn`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-classicalforms-isgoodon), [`MilnorFibres.ClassicalForms.sumZero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-classicalforms-sumzero), [`MilnorFibres.ClassicalForms.symForm`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-classicalforms-symform), [`MilnorFibres.ClassicalForms.powerForm`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-classicalforms-powerform), [`MilnorFibres.ClassicalForms.dihForm`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-classicalforms-dihform).

### 6.1, proposition

Heading in `CORRESPONDENCE.md`: Proposition 6.1

**Printed text.**

> Let $m\ge2$ be even, $\kappa=mh/2+1$. There is a $W$-equivariant polynomial map $q\colon\VC\to\VC$, homogeneous of degree $\kappa$ and real on $V$, such that the real flat functions of level $m$ are the functions $\ip a{q(x)}$, $a\in V$. For each root $b$ the polynomial $b^{m+1}$ divides $b\circ q$, and $\det(dq)$ is a nonzero constant times $\prod_bb^m$. Moreover
> \[
> \Kper=\{x\in\VC\setminus\{0\}:q(x)\in V\},\qquad q(x)=0\ \text{ only for }x=0 .
> \]

**Status:** proved. **Assumptions:** none.

`MilnorFibres.EvenMap.qmap_new`, file `MilnorFibres/ShortProofs/EvenMap.lean`

```lean
theorem MilnorFibres.EvenMap.qmap_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (he : Even m) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) (q : B → MvPolynomial B ℂ),
    EXTENDM.IsHolForm cs χ st m Φ' ∧
      (∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)) ∧
        (∀ (w : W) (z : B → ℂ),
            (fun (i : B) ↦ (MvPolynomial.eval ((LINEZ.gC cs w) z)) (q i)) =
              (LINEZ.gC cs w) fun (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
          (∀ (v : B → ℝ) (i : B), ((MvPolynomial.eval fun (j : B) ↦ ↑(v j)) (q i)).im = 0) ∧
            (∀ z₀ ∈ EVEN.Rg cs,
                ∀ (f : (B → ℂ) → ℂ),
                  SOLM.IsSolm cs χ m f z₀ ↔
                    ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, f z = ∑ i : B, c i * (MvPolynomial.eval z) (q i)) ∧
              (∀ (v₀ : B → ℝ),
                  EVEN.rc v₀ ∈ EVEN.Rg cs →
                    ∀ (f : (B → ℂ) → ℂ),
                      (SOLM.IsSolm cs χ m f (EVEN.rc v₀) ∧ ∀ᶠ (v : B → ℝ) in nhds v₀, (f (EVEN.rc v)).im = 0) ↔
                        ∃ (u : B →₀ ℝ),
                          ∀ᶠ (z : B → ℂ) in nhds (EVEN.rc v₀),
                            f z = (CLFOLDOPP.pr M u) fun (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
                (∀ z ∈ EVEN.Cham M,
                    ∀ (j : B),
                      0 <
                        EVEN.ep χ m j *
                          ((CLFOLDOPP.pr M (F16.simpleRoot j)) fun (i : B) ↦ (MvPolynomial.eval z) (q i)).re) ∧
                  (∀ u ∈ F16.roots cs,
                      NFEXP.lf (CLFOLDOPP.pr M u) ^ (m + 1) ∣
                        ∑ i : B, MvPolynomial.C ((CLFOLDOPP.pr M u) (Pi.single i 1)) * q i) ∧
                    (∃ (c : ℂ),
                        c ≠ 0 ∧
                          (Matrix.of fun (i j : B) ↦ (MvPolynomial.pderiv j) (q i)).det =
                            MvPolynomial.C c * ∏ u ∈ CLHREAL.PR cs, NFEXP.lf (CLFOLDOPP.pr M u) ^ m) ∧
                      (∀ (z : B → ℂ),
                          z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0) ∧
                        (∀ (z : B → ℂ), (∀ (i : B), (MvPolynomial.eval z) (q i) = 0) ↔ z = 0) ∧
                          EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)
```

```text
'MilnorFibres.EvenMap.qmap_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Even m` (named `he`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`EVEN.Rg`](VERIFY.md#def-even-rg), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`EVEN.rc`](VERIFY.md#def-even-rc), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`EVEN.Cham`](VERIFY.md#def-even-cham), [`EVEN.ep`](VERIFY.md#def-even-ep), [`F16.roots`](VERIFY.md#def-f16-roots), [`NFEXP.lf`](VERIFY-DEFINITIONS.md#def-nfexp-lf), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`EVEN.IsQ`](VERIFY.md#def-even-isq).

### 6.3, remark

Heading in `CORRESPONDENCE.md`: Remark 6.3

**Printed text.**

> For each subgroup $H\le G$ the homotopy $h_t$ preserves $\{P=1\}\cap E_H$. For even $m$ we did not use the homology of the fixed complexes in (3). [...]

**Status:** proved. **Assumptions:** none.

`MilnorFibres.EvenLevels.retraction_fixed`, file `MilnorFibres/ShortProofs/EvenLevels.lean`

```lean
theorem MilnorFibres.EvenLevels.retraction_fixed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') (he : Even m) {q : B → MvPolynomial B ℂ}
  (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))
  (hK : ∀ (z : B → ℂ), z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0)
  (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (h : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev))
  (h0 : ∀ (x : ↥hP.Lev), h (0, x) = x) (h1 : Z2EVEN.IsRay hP h) (H : Subgroup (MILROT.GG cs (m * χ.order + 2)))
  (t : ↑unitInterval) (x : ↥hP.Lev) (hx : ∀ g ∈ H, g • ↑x = ↑x) (g : MILROT.GG cs (m * χ.order + 2)) :
  g ∈ H → g • ↑(h (t, x)) = ↑(h (t, x))
```

```text
'MilnorFibres.EvenLevels.retraction_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)
  - `∀ (z : B → ℂ), z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0` (named `hK`)
  - `MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)` (named `hP`)
  - `∀ (x : ↥hP.Lev), h (0, x) = x` (named `h0`)
  - `Z2EVEN.IsRay hP h` (named `h1`)
  - `∀ g ∈ H, g • ↑x = ↑x` (named `hx`)
  - `g ∈ H`

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`Z2EVEN.IsRay`](VERIFY.md#def-z2even-isray).

### 6.4, remark

Heading in `CORRESPONDENCE.md`: Remark 6.4

**Printed text.**

> Let $m=2k$ with $k\ge1$, so that $\kappa=kh+1$. By Proposition 6.1 the map $q$ is $W$-equivariant and homogeneous of degree $kh+1$, and $q(x)=0$ only for $x=0$. So $q$ is a system of degree $kh+1$ in the sense of [the paper on the Strong Parking Conjecture], and its fixed points are related to the noncrossing parking functions. Let $c$ be a Coxeter element, and let $\mathrm{Park}_c(k)$ be the set of the $k$-noncrossing parking functions of Rhoades, with its actions of $W$ and of a cyclic group of order $kh$. By [the paper on the Strong Parking Conjecture, Theorem 1.2(2)] there is an equivariant surjective map from $\mathrm{Park}_c(k)$ to the finite set $\{x\in\VC:q(x)=x\}$, where the generator of the cyclic group acts on this set as $e^{2\pi\ii/(kh)}$. The number of the elements over a point is its multiplicity as a solution of $q(x)=x$. So there is an equivariant bijection if and only if all solutions are simple. The two theorems of [the paper on the Strong Parking Conjecture] that we use differ in this point: Theorem 1.2(2) of that paper holds for every system and gives only a surjective map, while Theorem 1.1(2) of that paper assumes that all fixed points are simple and gives a bijection. For $q$ all solutions are simple, for all $W$ and $k$, by Theorem 6.8 below. For the gradient of a good form the corresponding statement can fail (Remark 2.7). So the proof that the solutions are simple has to use more than the equivariance and the degree of $q$. It uses that $dq$ is singular only on the mirrors and that $q$ maps each mirror to itself.
>
> Thus one map $q$ is related to both kinds of parking functions: to the noncrossing ones by the equation $q(x)=x$, and to the complex $\CPF^{(2k)}(W)$ by the conditions $q(x)\in V$ and $\ip{q(x)}{q(x)}=1$ (Theorem 6.2). The two sets are different, and so are the cyclic groups that act on them: their orders are $kh$ and $D=2(kh+1)$.

**Status:** proved. **Assumptions:** none.

`QLINK.unitProof_QLINK`, file `Library/MilnorSteps/ParkingSystem.lean`

```lean
theorem QLINK.unitProof_QLINK : QLINK.UNIT_QLINK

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

```text
'QLINK.unitProof_QLINK' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`

`QLINK.iso_iff_reduced`, file `Library/MilnorSteps/ParkingSystem.lean`

```lean
theorem QLINK.iso_iff_reduced {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} {c : ↥W}
  (hW : NCCount.IsFinIrrRefl W) (hc : NCCount.IsCoxeterElt W c) (j : ℕ) {T : Fin n → MvPolynomial (Fin n) ℂ}
  (hT : PaperP.IsSys W ((j + 1) * orderOf c + 1) T) : PaperP.IsoR c j T ↔ PaperP.Reduced T
```

```text
'QLINK.iso_iff_reduced' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `NCCount.IsFinIrrRefl W` (named `hW`)
  - `NCCount.IsCoxeterElt W c` (named `hc`)
  - `PaperP.IsSys W ((j + 1) * orderOf c + 1) T` (named `hT`)

`MilnorFibres.EvenLevels.two_sets`, file `MilnorFibres/ShortProofs/EvenLevels.lean`

```lean
theorem MilnorFibres.EvenLevels.two_sets {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {k : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ χ.order) {q : B → MvPolynomial B ℂ}
  (hq : ∀ (i : B), (q i).IsHomogeneous (k * χ.order + 1)) :
  have S := {x : B → ℂ | (fun (i : B) ↦ (MvPolynomial.eval x) (q i)) = x};
  have Z :=
    {x : B → ℂ | (∀ (i : B), ((MvPolynomial.eval x) (q i)).im = 0) ∧ (MvPolynomial.eval x) (EVMIL.sqQ M q) = 1};
  (0 ∈ S ∧ 0 ∉ Z ∧ S ≠ Z) ∧
    (∀ (ω : ℂ), ω ^ (k * χ.order) = 1 → ∀ x ∈ S, ω • x ∈ S) ∧
      (∀ (ζ : ℂ), ζ ^ (2 * k * χ.order + 2) = 1 → ∀ x ∈ Z, ζ • x ∈ Z) ∧
        2 * k * χ.order + 2 = 2 * (k * χ.order + 1) ∧ k * χ.order ≠ 2 * (k * χ.order + 1)
```

```text
'MilnorFibres.EvenLevels.two_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `1 ≤ k` (named `hk`)
  - `1 ≤ χ.order` (named `hh`)
  - `∀ (i : B), (q i).IsHomogeneous (k * χ.order + 1)` (named `hq`)

`MilnorFibres.PeriodicPoints.periodic_points`: see its first entry in `VERIFY.md`.

`MilnorFibres.ParkingRemark.gradient_can_fail`, file `MilnorFibres/ShortProofs/ParkingRemark.lean`

```lean
theorem MilnorFibres.ParkingRemark.gradient_can_fail :
  ∃ (W : Subgroup (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))) (c : ↥W) (P : MvPolynomial (Fin 2) ℂ),
    NCCount.IsFinIrrRefl W ∧
      NCCount.IsCoxeterElt W c ∧
        orderOf c = 4 ∧
          P.IsHomogeneous (2 * orderOf c + 2) ∧
            (∀ (w : ↥W) (x : Fin 2 → ℂ), (MvPolynomial.eval ((C86.cM W w).mulVec x)) P = (MvPolynomial.eval x) P) ∧
              (∀ (x : Fin 2 → ℂ), (∀ (i : Fin 2), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) = 0) ↔ x = 0) ∧
                (PaperP.IsSys W ((1 + 1) * orderOf c + 1) fun (i : Fin 2) ↦ (MvPolynomial.pderiv i) P) ∧
                  (¬PaperP.Reduced fun (i : Fin 2) ↦ (MvPolynomial.pderiv i) P) ∧
                    ¬PaperP.IsoR c 1 fun (i : Fin 2) ↦ (MvPolynomial.pderiv i) P
```

```text
'MilnorFibres.ParkingRemark.gradient_can_fail' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.ParkingRemark.mirrors_and_complex`, file `MilnorFibres/ShortProofs/ParkingRemark.lean`

```lean
theorem MilnorFibres.ParkingRemark.mirrors_and_complex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (j : ℕ) :
  (∃ (q : B → MvPolynomial B ℂ),
      (∀ (i : B), (q i).IsHomogeneous ((j + 1) * χ.order + 1)) ∧
        EVEN.IsQ cs χ (2 * (j + 1)) (MilnorFibres.ParkingRemark.Qf q)) ∧
    ∀ (q : B → MvPolynomial B ℂ),
      EVEN.IsQ cs χ (2 * (j + 1)) (MilnorFibres.ParkingRemark.Qf q) →
        (∀ (x : B → ℂ),
            (fderiv ℂ (MilnorFibres.ParkingRemark.Qf q) x).IsInvertible ↔
              ∀ u ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M u) x ≠ 0) ∧
          (∀ u ∈ CLHREAL.PR cs,
              ∀ (x : B → ℂ), (CLFOLDOPP.pr M u) x = 0 → (CLFOLDOPP.pr M u) (MilnorFibres.ParkingRemark.Qf q x) = 0) ∧
            MilnorFibres.EvenLevels.Properties cs χ (2 * (j + 1)) q
```

```text
'MilnorFibres.ParkingRemark.mirrors_and_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

Definitions of the project in these statements: [`QLINK.UNIT_QLINK`](VERIFY-DEFINITIONS.md#def-qlink-unit-qlink), [`NCCount.IsFinIrrRefl`](VERIFY.md#def-nccount-isfinirrrefl), [`NCCount.IsCoxeterElt`](VERIFY.md#def-nccount-iscoxeterelt), [`PaperP.IsSys`](VERIFY.md#def-paperp-issys), [`PaperP.IsoR`](VERIFY.md#def-paperp-isor), [`PaperP.Reduced`](VERIFY.md#def-paperp-reduced), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`MilnorFibres.PeriodicPoints.pmap`](VERIFY.md#def-milnorfibres-periodicpoints-pmap), [`C86.Rlz`](VERIFY.md#def-c86-rlz), [`C86.EV`](VERIFY.md#def-c86-ev), [`C86.Rlz.G`](VERIFY.md#def-c86-rlz-g), [`EVMIL.T`](VERIFY.md#def-evmil-t), [`EVRETRACT.val`](VERIFY.md#def-evretract-val), [`MilnorFibres.PeriodicPoints.iter`](VERIFY.md#def-milnorfibres-periodicpoints-iter), [`C86.cM`](VERIFY.md#def-c86-cm), [`MilnorFibres.ParkingRemark.Qf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-parkingremark-qf), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`MilnorFibres.EvenLevels.Properties`](VERIFY.md#def-milnorfibres-evenlevels-properties).

### 6.5, example

Heading in `CORRESPONDENCE.md`: Example 6.5

**Printed text.**

> Let $n=1$ and $m=2$. Then $h=2$, $D=6$, $q(x)=cx^3$, $P=c^2x^6$ and $\Kper=\{x\ne0:x^3\in\R\}$ for real $c\ne0$. These are six rays, one for each vertex of $\Delta$. There is no such map for $m=1$: the same formula with $q(x)=cx^2$ would give $P=c^2x^4$ and the four rays with $x^2\in\R$. But $x^2$ is invariant under $W$, so $q$ is not equivariant. For $n\ge2$ and odd $m$ the local system of the flat functions has a nontrivial monodromy on $\Vreg$. So for odd $m$ we use another argument in the next section.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.EvenLevels.rank_one_level_two`, file `MilnorFibres/ShortProofs/EvenLevels.lean`

```lean
theorem MilnorFibres.EvenLevels.rank_one_level_two {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (b : B)
  (hb : ∀ (j : B), j = b) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st 2 Φ') {q : B → MvPolynomial B ℂ}
  (hq : ∀ (i : B), (q i).IsHomogeneous (2 / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ 2 fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))
  (hK : ∀ (z : B → ℂ), z ∈ SETCMP.KC cs χ st 2 Φ' ↔ z ≠ 0 ∧ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0) :
  χ.order = 2 ∧
    2 * χ.order + 2 = 6 ∧
      (∃ (c : ℝ),
          c ≠ 0 ∧
            (∀ (z : B → ℂ), (MvPolynomial.eval z) (q b) = ↑c * z b ^ 3) ∧
              ∀ (z : B → ℂ), (MvPolynomial.eval z) (EVMIL.sqQ M q) = ↑c ^ 2 * z b ^ 6) ∧
        (∀ (z : B → ℂ), z ∈ SETCMP.KC cs χ st 2 Φ' ↔ z ≠ 0 ∧ (z b ^ 3).im = 0) ∧
          Fintype.card (MILROT.VT χ 2) = 6 ∧
            ∃ (e : MILROT.VT χ 2 ≃ { ζ : ℂ // ζ ^ 6 = 1 }),
              ∀ (v : MILROT.VT χ 2) (z : B → ℂ),
                (∃ (r : ℝ), 0 < r ∧ z = r • (MILROT.Ps Φ').symm (MILROT.rc χ (MILROT.vv v))) ↔
                  ∃ (r : ℝ), 0 < r ∧ z b = ↑r * ↑(e v)
```

```text
'MilnorFibres.EvenLevels.rank_one_level_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `∀ (j : B), j = b` (named `hb`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st 2 Φ'` (named `hH`)
  - `∀ (i : B), (q i).IsHomogeneous (2 / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ 2 fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)
  - `∀ (z : B → ℂ), z ∈ SETCMP.KC cs χ st 2 Φ' ↔ z ≠ 0 ∧ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0` (named `hK`)

`MilnorFibres.EvenLevels.rank_one_level_one`, file `MilnorFibres/ShortProofs/EvenLevels.lean`

```lean
theorem MilnorFibres.EvenLevels.rank_one_level_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (b : B) (hb : ∀ (j : B), j = b) {c : ℝ} (hc : c ≠ 0) :
  (∀ (z : ℂ), ↑c * z ^ 2 * (↑c * z ^ 2) = ↑c ^ 2 * z ^ 4) ∧
    (∀ (z : ℂ), z ≠ 0 ∧ (↑c * z ^ 2).im = 0 ↔ ∃! ζ : ℂ, ζ ^ 4 = 1 ∧ ∃ (r : ℝ), 0 < r ∧ z = ↑r * ζ) ∧
      Nat.card { ζ : ℂ // ζ ^ 4 = 1 } = 4 ∧
        (∀ (w : W) (z : B → ℂ), (LINEZ.gC cs w) z b ^ 2 = z b ^ 2) ∧
          ¬∀ (w : W) (z : B → ℂ),
              (fun (i : B) ↦ ↑c * (LINEZ.gC cs w) z i ^ 2) = (LINEZ.gC cs w) fun (i : B) ↦ ↑c * z i ^ 2
```

```text
'MilnorFibres.EvenLevels.rank_one_level_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (j : B), j = b` (named `hb`)
  - `c ≠ 0` (named `hc`)

`MilnorFibres.EvenLevels.monodromy_odd`, file `MilnorFibres/ShortProofs/EvenLevels.lean`

```lean
theorem MilnorFibres.EvenLevels.monodromy_odd {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hn : 2 ≤ Fintype.card B)
  {m : ℕ} (ho : Odd m) :
  ∃ (f : (B → ℂ) → ℂ),
    (∀ z ∈ OBEDGE.tube M, SOLM.IsSolm cs χ m f z) ∧
      ¬∃ (F : (B → ℂ) → ℂ), (∀ z ∈ EVEN.Rg cs, SOLM.IsSolm cs χ m F z) ∧ ∀ z ∈ OBEDGE.tube M, F z = f z
```

```text
'MilnorFibres.EvenLevels.monodromy_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ Fintype.card B` (named `hn`)
  - `Odd m` (named `ho`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.Ps`](VERIFY-DEFINITIONS.md#def-milrot-ps), [`MILROT.rc`](VERIFY-DEFINITIONS.md#def-milrot-rc), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`OBEDGE.tube`](VERIFY.md#def-obedge-tube), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`EVEN.Rg`](VERIFY.md#def-even-rg).

### 6.6, proposition

Heading in `CORRESPONDENCE.md`: Proposition 6.6

**Printed text.**

> Let $m\ge2$, and let $W\times\Dih$ act on $\Delta$ as in Section 2.2.
> \begin{enumerate}
> \item The period cone $\Kper$ is stable under $W\times\Dih$.
> \item If there is a homogeneous $W$-invariant polynomial $P_0$ of degree $D$ with $\Re P_0>0$ on $\Kper$, then there is a good form $P$ with real coefficients and $\Re P>0$ on $\Kper$.
> \item For each good form $P$ with real coefficients and $\Re P>0$ on $\Kper$ there is a $W\times\Dih$-map $|\Delta|\to\{P=1\}$ that is a $W\times\mu_D$-homotopy equivalence.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`PLDIH.dihall`, file `Library/MilnorSteps/ConjugationActions.lean`

```lean
theorem PLDIH.dihall : PLDIH.UNIT_DIHALL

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

```text
'PLDIH.dihall' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `PLDIH.IsCj cs (m * χ.order + 2) AC`

`MilnorFibres.PeriodExistence.conj_exists`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

```lean
theorem MilnorFibres.PeriodExistence.conj_exists {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    EXTENDM.IsHolForm cs χ st m Φ' ∧
      ∀ (AC : MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
        PLDIH.IsCj cs (m * χ.order + 2) AC →
          (∀ (g : PLDIH.DG cs (m * χ.order + 2)),
              ∀ z ∈ SETCMP.KC cs χ st m Φ', SMul.smul g z ∈ SETCMP.KC cs χ st m Φ') ∧
            (∀ (P₀ : MvPolynomial B ℂ),
                P₀.IsHomogeneous (m * χ.order + 2) →
                  (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀) →
                    (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P₀).re) →
                      ∃ (P : MvPolynomial B ℂ),
                        MILROT.IsGood cs (m * χ.order + 2) P ∧
                          (∀ (z : B → ℂ),
                              (MvPolynomial.eval (MILROT.cjv z)) P = (starRingEnd ℂ) ((MvPolynomial.eval z) P)) ∧
                            ∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) ∧
              ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P),
                (∀ (z : B → ℂ), (MvPolynomial.eval (MILROT.cjv z)) P = (starRingEnd ℂ) ((MvPolynomial.eval z) P)) →
                  (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) →
                    ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m))
                      (h : PLDIH.IsDih χ m s a),
                      ∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hP.Lev)),
                        (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                            ↑(f (g • t)) = SMul.smul g ↑(f t)) ∧
                          ∃ (f' : C(↥hP.Lev, HXP3T95HT.R (MILROT.Kx χ m))),
                            (∀ (w : W) (i : ZMod (m * χ.order + 2)) (x y : ↥hP.Lev),
                                ↑y = SMul.smul (w, DihedralGroup.r i) ↑x → f' y = (w, DihedralGroup.r i) • f' x) ∧
                              (∃ (H : C(↑unitInterval × HXP3T95HT.R (MILROT.Kx χ m), HXP3T95HT.R (MILROT.Kx χ m))),
                                  (∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), H (0, t) = f' (f t)) ∧
                                    (∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), H (1, t) = t) ∧
                                      ∀ (u : ↑unitInterval) (w : W) (i : ZMod (m * χ.order + 2))
                                        (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                        H (u, (w, DihedralGroup.r i) • t) = (w, DihedralGroup.r i) • H (u, t)) ∧
                                ∃ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                                  (∀ (x : ↥hP.Lev), H (0, x) = f (f' x)) ∧
                                    (∀ (x : ↥hP.Lev), H (1, x) = x) ∧
                                      ∀ (u : ↑unitInterval) (w : W) (i : ZMod (m * χ.order + 2)) (x y : ↥hP.Lev),
                                        ↑y = SMul.smul (w, DihedralGroup.r i) ↑x →
                                          ↑(H (u, y)) = SMul.smul (w, DihedralGroup.r i) ↑(H (u, x))
```

```text
'MilnorFibres.PeriodExistence.conj_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.PeriodStages.stages`, file `MilnorFibres/ShortProofs/PeriodStages.lean`

```lean
theorem MilnorFibres.PeriodStages.stages {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
  ∃ (st : B → B),
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ∧
      (∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ) ∧
        MilnorFibres.PeriodStages.Models cs χ st m ∧
          ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
            MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ →
              MilnorFibres.PeriodStages.Conj cs χ st m Ψ.symm ∧
                MilnorFibres.PeriodStages.OneZero cs χ st m Ψ.symm ∧
                  MilnorFibres.PeriodStages.Special cs χ st m Ψ.symm ∧
                    MilnorFibres.PeriodStages.PlaneStage cs χ st m Ψ.symm
```

```text
'MilnorFibres.PeriodStages.stages' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

Definitions of the project in these statements: [`PLDIH.UNIT_DIHALL`](VERIFY-DEFINITIONS.md#def-pldih-unit-dihall), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`PLDIH.DG`](VERIFY.md#def-pldih-dg), [`PLDIH.IsCj`](VERIFY.md#def-pldih-iscj), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`PLDIH.IsDih`](VERIFY.md#def-pldih-isdih), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`MilnorFibres.PeriodStages.IsPeriodMap`](VERIFY.md#def-milnorfibres-periodstages-isperiodmap), [`MilnorFibres.PeriodStages.Models`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-models), [`MilnorFibres.PeriodStages.Conj`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-conj), [`MilnorFibres.PeriodStages.OneZero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-onezero), [`MilnorFibres.PeriodStages.Special`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-special), [`MilnorFibres.PeriodStages.PlaneStage`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-planestage).

### 6.6 (after), text

Heading in `CORRESPONDENCE.md`: Text after Proposition 6.6

**Printed text.**

> If $m$ is even and $P$ is the form of Theorem 6.2, then it is a homeomorphism onto $Z$ followed by the inclusion, so by Theorem 1.2 it is a $W\times\Dih$-homotopy equivalence. For $n=1$ it is, at every level, a bijection of finite sets.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RankOneMap.rank_one_map`, file `MilnorFibres/ShortProofs/RankOneMap.lean`

```lean
theorem MilnorFibres.RankOneMap.rank_one_map {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} [Subsingleton B] (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm2 : 2 ≤ m) [Nonempty B] {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    EXTENDM.IsHolForm cs χ st m Φ' ∧
      ∀ (AC : MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
        PLDIH.IsCj cs (m * χ.order + 2) AC →
          ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P),
            (∀ (z : B → ℂ), (MvPolynomial.eval (MILROT.cjv z)) P = (starRingEnd ℂ) ((MvPolynomial.eval z) P)) →
              (∀ z ∈ SETCMP.KC cs χ st m Φ', 0 < ((MvPolynomial.eval z) P).re) →
                ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m))
                  (h : PLDIH.IsDih χ m s a),
                  Finite (HXP3T95HT.R (MILROT.Kx χ m)) ∧
                    Finite ↥hP.Lev ∧
                      ∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hP.Lev)),
                        (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                            ↑(f (g • t)) = SMul.smul g ↑(f t)) ∧
                          Function.Bijective ⇑f
```

```text
'MilnorFibres.RankOneMap.rank_one_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Subsingleton B` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `Nonempty B` (instance)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.RankOneMap.rank_one`, file `MilnorFibres/ShortProofs/RankOneMap.lean`

```lean
theorem MilnorFibres.RankOneMap.rank_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} [Subsingleton B] (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  [Nonempty B] {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs (m * χ.order + 2) P) :
  Finite (HXP3T95HT.R (MILROT.Kx χ m)) ∧
    Finite ↥hP.Lev ∧
      ∀ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hP.Lev)) (f' : C(↥hP.Lev, HXP3T95HT.R (MILROT.Kx χ m))),
        (∃ (H : C(↑unitInterval × HXP3T95HT.R (MILROT.Kx χ m), HXP3T95HT.R (MILROT.Kx χ m))),
            (∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), H (0, t) = f' (f t)) ∧
              ∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), H (1, t) = t) →
          (∃ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
              (∀ (x : ↥hP.Lev), H (0, x) = f (f' x)) ∧ ∀ (x : ↥hP.Lev), H (1, x) = x) →
            Function.Bijective ⇑f
```

```text
'MilnorFibres.RankOneMap.rank_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Subsingleton B` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Nonempty B` (instance)
  - `MILROT.IsGood cs (m * χ.order + 2) P` (named `hP`)

`MilnorFibres.EvenConj.even_conj`, file `MilnorFibres/ShortProofs/EvenConj.lean`

```lean
theorem MilnorFibres.EvenConj.even_conj {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (he : Even m) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} {Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hPR : Z3Per.IsPR cs χ st m R Ψ.symm) {q : B → MvPolynomial B ℂ}
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm,
      ((MvPolynomial.eval z) (EVMIL.sqQ M q)).im = 0 ∧ 0 < ((MvPolynomial.eval z) (EVMIL.sqQ M q)).re) ∧
    (∀ (z : B → ℂ),
        z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ ((MvPolynomial.eval z) (EVMIL.sqQ M q)).re = 1 ↔
          (MvPolynomial.eval z) (EVMIL.sqQ M q) = 1 ∧ MilnorFibres.EvenLevels.RealAt q z) ∧
      ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (AC :
        MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
        PLDIH.IsCj cs (m * χ.order + 2) AC ∧
          ∃ (AY : MulAction (PLDIH.DG cs (m * χ.order + 2)) ↥hP.Lev),
            (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev), ↑(SMul.smul g x) = SMul.smul g ↑x) ∧
              ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : PLDIH.IsDih χ m s a),
                (∃ (σ :
                    HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ
                      { z : B → ℂ //
                        z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ ((MvPolynomial.eval z) (EVMIL.sqQ M q)).re = 1 }),
                    ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                      ↑(σ (g • t)) = SMul.smul g ↑(σ t)) ∧
                  ∀
                    (σ :
                      HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ
                        { z : B → ℂ //
                          z ∈ SETCMP.KC cs χ st m Ψ.symm ∧ ((MvPolynomial.eval z) (EVMIL.sqQ M q)).re = 1 }),
                    (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                        ↑(σ (g • t)) = SMul.smul g ↑(σ t)) →
                      ∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hP.Lev)),
                        (∀ (t : HXP3T95HT.R (MILROT.Kx χ m)),
                            ↑(f t) =
                              (MvPolynomial.eval ↑(σ t)) (EVMIL.sqQ M q) ^ (-(1 / ↑(m * χ.order + 2))) • ↑(σ t)) ∧
                          (∃ (e :
                              HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ { x : ↥hP.Lev // MilnorFibres.EvenLevels.RealAt q ↑x }),
                              ∀ (t : HXP3T95HT.R (MILROT.Kx χ m)), ↑(e t) = f t) ∧
                            MILROT.IsGHE (PLDIH.DG cs (m * χ.order + 2)) f
```

```text
'MilnorFibres.EvenConj.even_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `Even m` (named `he`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Z3Per.IsPR cs χ st m R Ψ.symm` (named `hPR`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`PLDIH.DG`](VERIFY.md#def-pldih-dg), [`PLDIH.IsCj`](VERIFY.md#def-pldih-iscj), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`PLDIH.IsDih`](VERIFY.md#def-pldih-isdih), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Per.IsPR`](VERIFY.md#def-z3per-ispr), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MilnorFibres.EvenLevels.RealAt`](VERIFY.md#def-milnorfibres-evenlevels-realat), [`MILROT.IsGHE`](VERIFY.md#def-milrot-isghe).

### 6.7, remark

Heading in `CORRESPONDENCE.md`: Remark 6.7

**Printed text.**

> In Theorem 1.1 we cannot replace $W\times\mu_D$ by $W\times\Dih$ for all good forms with real coefficients. This remains so if we choose another action of conjugation on the complex, the same one for all forms. Indeed, if the complex with one action of $W\times\Dih$ were $W\times\Dih$-homotopy equivalent to two Milnor fibres, then their real level sets would be homotopy equivalent.
>
> Let $m$ be even and $P=\ip qq$ as in Theorem 6.2. Then $-P$ is also a good form with real coefficients. As $P>0$ on $V\setminus\{0\}$, the set $\{-P=1\}\cap V$ is empty and $\{P=1\}\cap V$ is not.
>
> There are also examples for odd $m$. Let $W=\mathfrak S_3$ and $m=3$, so $D=11$. In the coordinates of Example 1.3 let
> \[
> Q_c=z_1z_2(z_1^3+z_2^3)(z_1^6+c\,z_1^3z_2^3+z_2^6),\qquad c\in\R,\ c\ne\pm2 .
> \]
> This is a good form with real coefficients, because its $11$ linear factors are pairwise nonproportional. At $z_1=\overline{z_2}=re^{\ii\theta}$ it has the value $2r^{11}\cos3\theta\,(2\cos6\theta+c)$. So $\{Q_c=1\}\cap V$ consists of disjoint open arcs, one for each sector of $V$ in which $Q_c>0$. There are $3$ of them for $|c|>2$ and $9$ for $|c|<2$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.ConjugationExamples.real_level_sets`, file `MilnorFibres/ShortProofs/ConjugationExamples.lean`

```lean
theorem MilnorFibres.ConjugationExamples.real_level_sets {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ} {P Q : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P)
  (hQ : MILROT.IsGood cs D Q) (A : MulAction (W × DihedralGroup D) ↥hP.Lev)
  (hA : MilnorFibres.ConjugationExamples.IsLevelAction hP A) (A' : MulAction (W × DihedralGroup D) ↥hQ.Lev)
  (hA' : MilnorFibres.ConjugationExamples.IsLevelAction hQ A') (Y : Type) [TopologicalSpace Y]
  [MulAction (W × DihedralGroup D) Y] (h1 : N3REC.GEquiv (W × DihedralGroup D) Y ↥hP.Lev)
  (h2 : N3REC.GEquiv (W × DihedralGroup D) Y ↥hQ.Lev) :
  Nonempty
    (ContinuousMap.HomotopyEquiv ↑(MilnorFibres.ConjugationExamples.RealLevel P)
      ↑(MilnorFibres.ConjugationExamples.RealLevel Q))
```

```text
'MilnorFibres.ConjugationExamples.real_level_sets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `MILROT.IsGood cs D P` (named `hP`)
  - `MILROT.IsGood cs D Q` (named `hQ`)
  - `MilnorFibres.ConjugationExamples.IsLevelAction hP A` (named `hA`)
  - `MilnorFibres.ConjugationExamples.IsLevelAction hQ A'` (named `hA'`)
  - `N3REC.GEquiv (W × DihedralGroup D) Y ↥hP.Lev` (named `h1`)
  - `N3REC.GEquiv (W × DihedralGroup D) Y ↥hQ.Lev` (named `h2`)

`MilnorFibres.ConjugationExamples.even_example`, file `MilnorFibres/ShortProofs/ConjugationExamples.lean`

```lean
theorem MilnorFibres.ConjugationExamples.even_example {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (hN :
    MILROT.IsGood cs (m * χ.order + 2) (-EVMIL.sqQ M q)),
    (∀ (z : B → ℂ),
        (MvPolynomial.eval (MILROT.cjv z)) (EVMIL.sqQ M q) =
          (starRingEnd ℂ) ((MvPolynomial.eval z) (EVMIL.sqQ M q))) ∧
      (∀ (z : B → ℂ),
          (MvPolynomial.eval (MILROT.cjv z)) (-EVMIL.sqQ M q) =
            (starRingEnd ℂ) ((MvPolynomial.eval z) (-EVMIL.sqQ M q))) ∧
        (∀ (v : B → ℝ),
            v ≠ 0 →
              ((MvPolynomial.eval fun (i : B) ↦ ↑(v i)) (EVMIL.sqQ M q)).im = 0 ∧
                0 < ((MvPolynomial.eval fun (i : B) ↦ ↑(v i)) (EVMIL.sqQ M q)).re) ∧
          (MilnorFibres.ConjugationExamples.RealLevel (EVMIL.sqQ M q)).Nonempty ∧
            MilnorFibres.ConjugationExamples.RealLevel (-EVMIL.sqQ M q) = ∅ ∧
              ∀ (A : MulAction (W × DihedralGroup (m * χ.order + 2)) ↥hP.Lev),
                MilnorFibres.ConjugationExamples.IsLevelAction hP A →
                  ∀ (A' : MulAction (W × DihedralGroup (m * χ.order + 2)) ↥hN.Lev),
                    MilnorFibres.ConjugationExamples.IsLevelAction hN A' →
                      ∀ (Y : Type) [inst : TopologicalSpace Y]
                        [inst_1 : MulAction (W × DihedralGroup (m * χ.order + 2)) Y],
                        ¬(N3REC.GEquiv (W × DihedralGroup (m * χ.order + 2)) Y ↥hP.Lev ∧
                            N3REC.GEquiv (W × DihedralGroup (m * χ.order + 2)) Y ↥hN.Lev)
```

```text
'MilnorFibres.ConjugationExamples.even_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.ConjugationExamples.odd_example`, file `MilnorFibres/ShortProofs/ConjugationExamples.lean`

```lean
theorem MilnorFibres.ConjugationExamples.odd_example {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {i j : B} (hij : i ≠ j)
  (hB : ∀ (b : B), b = i ∨ b = j) (hM3 : M.M i j = 3) :
  3 * χ.order + 2 = 11 ∧
    (∀ (c : ℝ),
        c ≠ 2 →
          c ≠ -2 →
            MILROT.IsGood cs 11 (MilnorFibres.ConjugationExamples.Qc i j c) ∧
              ∀ (z : B → ℂ),
                (MvPolynomial.eval (MILROT.cjv z)) (MilnorFibres.ConjugationExamples.Qc i j c) =
                  (starRingEnd ℂ) ((MvPolynomial.eval z) (MilnorFibres.ConjugationExamples.Qc i j c))) ∧
      (∀ (c r θ : ℝ) (v : B → ℝ),
          (MilnorFibres.ConjugationExamples.z1 i j fun (b : B) ↦ ↑(v b)) = ↑r * Complex.exp (↑θ * Complex.I) →
            (MilnorFibres.ConjugationExamples.z2 i j fun (b : B) ↦ ↑(v b)) =
                (starRingEnd ℂ) (MilnorFibres.ConjugationExamples.z1 i j fun (b : B) ↦ ↑(v b)) ∧
              (MvPolynomial.eval fun (b : B) ↦ ↑(v b)) (MilnorFibres.ConjugationExamples.Qc i j c) =
                ↑(2 * r ^ 11 * Real.cos (3 * θ) * (2 * Real.cos (6 * θ) + c))) ∧
        (∀ (c : ℝ),
            2 < |c| →
              Nonempty
                (↑(MilnorFibres.ConjugationExamples.RealLevel (MilnorFibres.ConjugationExamples.Qc i j c)) ≃ₜ
                  Fin 3 × ℝ)) ∧
          (∀ (c : ℝ),
              |c| < 2 →
                Nonempty
                  (↑(MilnorFibres.ConjugationExamples.RealLevel (MilnorFibres.ConjugationExamples.Qc i j c)) ≃ₜ
                    Fin 9 × ℝ)) ∧
            ∀ (c c' : ℝ),
              2 < |c| →
                |c'| < 2 →
                  ∀ (hP : MILROT.IsGood cs 11 (MilnorFibres.ConjugationExamples.Qc i j c))
                    (hP' : MILROT.IsGood cs 11 (MilnorFibres.ConjugationExamples.Qc i j c'))
                    (A : MulAction (W × DihedralGroup 11) ↥hP.Lev),
                    MilnorFibres.ConjugationExamples.IsLevelAction hP A →
                      ∀ (A' : MulAction (W × DihedralGroup 11) ↥hP'.Lev),
                        MilnorFibres.ConjugationExamples.IsLevelAction hP' A' →
                          ∀ (Y : Type) [inst : TopologicalSpace Y] [inst_1 : MulAction (W × DihedralGroup 11) Y],
                            ¬(N3REC.GEquiv (W × DihedralGroup 11) Y ↥hP.Lev ∧
                                N3REC.GEquiv (W × DihedralGroup 11) Y ↥hP'.Lev)
```

```text
'MilnorFibres.ConjugationExamples.odd_example' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `i ≠ j` (named `hij`)
  - `∀ (b : B), b = i ∨ b = j` (named `hB`)
  - `M.M i j = 3` (named `hM3`)

`PLDIH.dihev`: see its first entry in `VERIFY.md`.

Definitions of the project in these statements: [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.ConjugationExamples.IsLevelAction`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-conjugationexamples-islevelaction), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`MilnorFibres.ConjugationExamples.RealLevel`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-conjugationexamples-reallevel), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv), [`MilnorFibres.ConjugationExamples.Qc`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-conjugationexamples-qc), [`MilnorFibres.ConjugationExamples.z1`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-conjugationexamples-z1), [`MilnorFibres.ConjugationExamples.z2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-conjugationexamples-z2), [`PLDIH.UNIT_DIHEV`](VERIFY.md#def-pldih-unit-dihev).

### 6.9, remark

Heading in `CORRESPONDENCE.md`: Remark 6.9

**Printed text.**

> The map $q$ induces a holomorphic map of $\PP(\VC)$. By Proposition 6.1 the points at which its differential is singular are on the mirrors, and it maps each mirror to itself. So it is a post-critically finite map, and the periodic points of such maps have a general theory. The proof of Theorem 6.8(1) above is direct and treats all cycles in the same way. The statement itself also follows from the general theory, by theorems of Le. They differ in the cycles and in the dimensions that they cover. The first result is for the cycles off the mirrors, and for all cycles if $n=3$ [Le2022, Theorems 1 and 2]. The second one is for all cycles and $n\ge3$ [Le2023, Theorem 1.1]. Its hypothesis holds by a theorem of Astorg [Astorg2020, Theorem A], because the postcritical set is a union of hyperplanes. The third one, for all cycles and all $n$, is the recent preprint [Le2026]. These results say that each eigenvalue of the differential along the cycle is zero or has an absolute value greater than one, and $dq^r_p(p)=\kappa^rp$ at a fixed point $p$ of $q^r$. The use of bounded inverse branches in this theory goes back to Ueda [Ueda1998].
>
> For type $A$ and $m=2$ the map itself was known. For $\mathfrak S_N$ acting on the vectors with sum $0$, Crass [Crass2005, Theorems 4.1 to 4.3] constructed an equivariant map of degree $N+1$ of $\PP^{N-2}$ that maps each mirror to itself and is doubly critical on it, and he proved that it is the only one. By Remark 6.10 this is the map that $q$ induces for $m=2$. For type $A$ and all even levels the maps occur in [BuffEpsteinKoch2012, Section 3]. There a point $x$ with sum $0$ goes to the vector of the values $f(x_1),\dots,f(x_N)$ of the polynomial $f$ that has the critical points $x_i$ and for which these values have the sum $0$. Such maps preserve the subspaces on which the coordinates in given blocks are equal, and the restrictions are post-critically finite [BuffEpsteinKoch2012, Proposition 3]. The differentials at their fixed points are described in [BuffEpsteinKoch2012, Proposition 4]. If there are $N$ blocks of $k$ points, then the restriction has the degree $kN+1$, and the difference of two components is divisible by $(x_i-x_j)^{2k+1}$. So it is $q$ for $\mathfrak S_N$ and $m=2k$, up to a constant factor, again by Remark 6.10. What we add for these maps is the relation with the clusters and with the other types.

**Status:** proved relative to a cited hypothesis. **Assumptions:** none, but cycles, which has one hypothesis for each of the three printed cases: Le 2022, Theorem 2 of arXiv:1906.04097v2, for the cycles off the mirrors (LeOutside); Theorem 1 of the same paper for n = 3 (LePlane); and the Main Theorem of the preprint Le 2026, arXiv:2611.35828v1, which is not refereed, for all cycles and all n (LeAll).

`MilnorFibres.EvenMapRemarks.projective_map`, file `MilnorFibres/ShortProofs/EvenMapRemarks.lean`

```lean
theorem MilnorFibres.EvenMapRemarks.projective_map {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 1 ≤ m)
  (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  (∃ (F : Projectivization ℂ (B → ℂ) → Projectivization ℂ (B → ℂ)),
      ∀ (x : B → ℂ) (hx : x ≠ 0),
        ∃ (hq0 : MilnorFibres.EvenMapRemarks.Qf q x ≠ 0),
          F (Projectivization.mk ℂ x hx) = Projectivization.mk ℂ (MilnorFibres.EvenMapRemarks.Qf q x) hq0) ∧
    (∀ (x : B → ℂ),
        x ≠ 0 →
          ∃ (j : B),
            (MvPolynomial.eval x) (q j) ≠ 0 ∧
              AnalyticAt ℂ (fun (y : B → ℂ) (i : B) ↦ (MvPolynomial.eval y) (q i) / (MvPolynomial.eval y) (q j)) x) ∧
      (∀ (x : B → ℂ),
          (∀ u ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M u) x ≠ 0) →
            Function.Bijective ⇑(MilnorFibres.EvenMapRemarks.Dq hq x)) ∧
        (∀ u ∈ CLHREAL.PR cs,
            ∀ (x : B → ℂ), (CLFOLDOPP.pr M u) x = 0 → (CLFOLDOPP.pr M u) (MilnorFibres.EvenMapRemarks.Qf q x) = 0) ∧
          ∀ (x : B → ℂ),
            ¬Function.Bijective ⇑(MilnorFibres.EvenMapRemarks.Dq hq x) →
              ∃ u ∈ CLHREAL.PR cs, ∀ (r : ℕ), (CLFOLDOPP.pr M u) ((MilnorFibres.EvenMapRemarks.Qf q)^[r] x) = 0
```

```text
'MilnorFibres.EvenMapRemarks.projective_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.EvenMapRemarks.iterate_euler`, file `MilnorFibres/ShortProofs/EvenMapRemarks.lean`

```lean
theorem MilnorFibres.EvenMapRemarks.iterate_euler {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 2 ≤ m)
  {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)) {r : ℕ} (hr : 1 ≤ r)
  {p : B → ℂ} (hp : (MilnorFibres.EvenMapRemarks.Qf q)^[r] p = p) :
  (fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p) p = ↑((m / 2 * χ.order + 1) ^ r) • p ∧
    ∃ (hle : ℂ ∙ p ≤ Submodule.comap (↑(fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p)) (ℂ ∙ p)),
      p ≠ 0 →
        (∀ (v : (B → ℂ) ⧸ ℂ ∙ p),
            ((ℂ ∙ p).mapQ (ℂ ∙ p) (↑(fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p)) hle) v = v → v = 0) →
          ∀ (v : B → ℂ), (fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p) v = v → v = 0
```

```text
'MilnorFibres.EvenMapRemarks.iterate_euler' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `1 ≤ r` (named `hr`)
  - `(MilnorFibres.EvenMapRemarks.Qf q)^[r] p = p` (named `hp`)

`MilnorFibres.TypeAMap.type_a`, file `MilnorFibres/ShortProofs/TypeAMap.lean`

```lean
theorem MilnorFibres.TypeAMap.type_a {n : ℕ} (hn : 1 ≤ n) {W : Type} [Group W] [Finite W]
  (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : F16.Bicolouring cs) :
  ∃ (q : Fin n → MvPolynomial (Fin n) ℂ),
    (∀ (i : Fin n), (q i).IsHomogeneous (n + 1 + 1)) ∧
      (EVEN.IsQ cs χ 2 fun (z : Fin n → ℂ) (i : Fin n) ↦ (MvPolynomial.eval z) (q i)) ∧
        (∀ b ∈ F16.roots cs,
            ∃ (r : MvPolynomial (Fin n) ℂ),
              ∑ i : Fin n, MvPolynomial.C ((CLFOLDOPP.pr (CoxeterMatrix.A n) b) (Pi.single i 1)) * q i =
                  NFEXP.lf (CLFOLDOPP.pr (CoxeterMatrix.A n) b) ^ 3 * r ∧
                ¬NFEXP.lf (CLFOLDOPP.pr (CoxeterMatrix.A n) b) ∣ r) ∧
          ∀ (θ : Fin n → MvPolynomial (Fin n) ℂ),
            (∃ (i : Fin n), θ i ≠ 0) →
              (∀ (i : Fin n), (θ i).IsHomogeneous (n + 1 + 1)) →
                (∀ b ∈ F16.roots cs,
                    NFEXP.lf (CLFOLDOPP.pr (CoxeterMatrix.A n) b) ^ 3 ∣
                      ∑ i : Fin n, MvPolynomial.C ((CLFOLDOPP.pr (CoxeterMatrix.A n) b) (Pi.single i 1)) * θ i) →
                  ∃ (c : ℂ),
                    c ≠ 0 ∧
                      (∀ (i : Fin n), θ i = MvPolynomial.C c * q i) ∧
                        ∀ (x : Fin n → ℂ),
                          x ≠ 0 →
                            ∃ (h1 : (fun (i : Fin n) ↦ (MvPolynomial.eval x) (θ i)) ≠ 0) (h2 :
                              (fun (i : Fin n) ↦ (MvPolynomial.eval x) (q i)) ≠ 0),
                              Projectivization.mk ℂ (fun (i : Fin n) ↦ (MvPolynomial.eval x) (θ i)) h1 =
                                Projectivization.mk ℂ (fun (i : Fin n) ↦ (MvPolynomial.eval x) (q i)) h2
```

```text
'MilnorFibres.TypeAMap.type_a' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)
  - `Finite W` (instance)

`MilnorFibres.CrassMap.crass_map`, file `MilnorFibres/ShortProofs/CrassMap.lean`

```lean
theorem MilnorFibres.CrassMap.crass_map {n : ℕ} (hn : 1 ≤ n) {W : Type} [Group W] [Finite W]
  (cs : CoxeterSystem (CoxeterMatrix.A n) W) (χ : F16.Bicolouring cs) :
  (∀ (l : Fin n), (MilnorFibres.CrassMap.crass n l).IsHomogeneous (n + 1 + 1)) ∧
    (∀ (l : Fin n), MvPolynomial.X l ^ 3 ∣ MilnorFibres.CrassMap.crass n l) ∧
      (∀ (k l : Fin n),
          (MvPolynomial.X k - MvPolynomial.X l) ^ 3 ∣
            MilnorFibres.CrassMap.crass n k - MilnorFibres.CrassMap.crass n l) ∧
        Function.Bijective ⇑(MilnorFibres.CrassMap.uc n) ∧
          (∀ b ∈ F16.roots cs,
              (∃ (l : Fin n),
                  (∀ (z : Fin n → ℂ), (CLFOLDOPP.pr (CoxeterMatrix.A n) b) z = (MilnorFibres.CrassMap.uc n) z l) ∨
                    ∀ (z : Fin n → ℂ), (CLFOLDOPP.pr (CoxeterMatrix.A n) b) z = -(MilnorFibres.CrassMap.uc n) z l) ∨
                ∃ (k : Fin n) (l : Fin n),
                  k ≠ l ∧
                    ∀ (z : Fin n → ℂ),
                      (CLFOLDOPP.pr (CoxeterMatrix.A n) b) z =
                        (MilnorFibres.CrassMap.uc n) z k - (MilnorFibres.CrassMap.uc n) z l) ∧
            ∀ (q : (Fin n → ℂ) → Fin n → ℂ),
              EVEN.IsQ cs χ 2 q →
                ∃ (c : ℂ),
                  c ≠ 0 ∧
                    (∀ (z : Fin n → ℂ) (l : Fin n),
                        (MvPolynomial.eval ((MilnorFibres.CrassMap.uc n) z)) (MilnorFibres.CrassMap.crass n l) =
                          c * (MilnorFibres.CrassMap.uc n) (q z) l) ∧
                      ∀ (z : Fin n → ℂ),
                        z ≠ 0 →
                          ∃ (h1 :
                            (fun (l : Fin n) ↦
                                (MvPolynomial.eval ((MilnorFibres.CrassMap.uc n) z))
                                  (MilnorFibres.CrassMap.crass n l)) ≠
                              0)
                            (h2 : (MilnorFibres.CrassMap.uc n) (q z) ≠ 0),
                            Projectivization.mk ℂ
                                (fun (l : Fin n) ↦
                                  (MvPolynomial.eval ((MilnorFibres.CrassMap.uc n) z))
                                    (MilnorFibres.CrassMap.crass n l))
                                h1 =
                              Projectivization.mk ℂ ((MilnorFibres.CrassMap.uc n) (q z)) h2
```

```text
'MilnorFibres.CrassMap.crass_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)
  - `Finite W` (instance)

`MilnorFibres.QuotedCycles.cycles`, file `MilnorFibres/ShortProofs/QuotedCycles.lean`

```lean
theorem MilnorFibres.QuotedCycles.cycles {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 2 ≤ m) (he : Even m)
  {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) {r : ℕ} (hr : 1 ≤ r) {p : B → ℂ}
  (hp0 : p ≠ 0) (hp : (MilnorFibres.EvenMapRemarks.Qf q)^[r] p = p) :
  (MilnorFibres.QuotedCycles.LeOutside →
      (∀ u ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M u) p ≠ 0) →
        (∀ (μ : ℂ), (MilnorFibres.QuotedCycles.Dcyc hq hp).HasEigenvalue μ → 1 < ‖μ‖) ∧
          ∀ (v : B → ℂ), (fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p) v = v → v = 0) ∧
    (MilnorFibres.QuotedCycles.LePlane →
        Fintype.card B = 3 →
          (∀ (μ : ℂ), (MilnorFibres.QuotedCycles.Dcyc hq hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖) ∧
            ∀ (v : B → ℂ), (fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p) v = v → v = 0) ∧
      (MilnorFibres.QuotedCycles.LeAll →
        (∀ (μ : ℂ), (MilnorFibres.QuotedCycles.Dcyc hq hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖) ∧
          ∀ (v : B → ℂ), (fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q)^[r] p) v = v → v = 0)
```

```text
'MilnorFibres.QuotedCycles.cycles' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `MilnorFibres.QuotedCycles.LeOutside`. Source: V. T. Le (2022), Theorem 2 of arXiv:1906.04097v2.
- **Published theorem, assumed and not proved here:** `MilnorFibres.QuotedCycles.LePlane`. Source: V. T. Le (2022), Theorem 1 of arXiv:1906.04097v2.
- **Published theorem, assumed and not proved here:** `MilnorFibres.QuotedCycles.LeAll`. Source: V. T. Le (2026), Main Theorem of arXiv:2611.35828v1, a preprint that is not refereed.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)
  - `1 ≤ r` (named `hr`)
  - `p ≠ 0` (named `hp0`)
  - `(MilnorFibres.EvenMapRemarks.Qf q)^[r] p = p` (named `hp`)

`MilnorFibres.QuotedCycles.induced_pcf`, file `MilnorFibres/ShortProofs/QuotedCycles.lean`

```lean
theorem MilnorFibres.QuotedCycles.induced_pcf {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 1 ≤ m)
  (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) : MilnorFibres.QuotedCycles.PCF hq
```

```text
'MilnorFibres.QuotedCycles.induced_pcf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.QuotedCycles.postcrit_eq`, file `MilnorFibres/ShortProofs/QuotedCycles.lean`

```lean
theorem MilnorFibres.QuotedCycles.postcrit_eq {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 1 ≤ m)
  (he : Even m) {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  MilnorFibres.QuotedCycles.PostCrit hq = {x : B → ℂ | x ≠ 0 ∧ ∃ u ∈ CLHREAL.PR cs, (CLFOLDOPP.pr M u) x = 0}
```

```text
'MilnorFibres.QuotedCycles.postcrit_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.QuotedCycles.lift_periodic`, file `MilnorFibres/ShortProofs/QuotedCycles.lean`

```lean
theorem MilnorFibres.QuotedCycles.lift_periodic {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι ℂ} {d : ℕ}
  (hf : ∀ (i : ι), (f i).IsHomogeneous d) (hd : 2 ≤ d)
  (h0 : ∀ (x : ι → ℂ), MilnorFibres.EvenMapRemarks.Qf f x = 0 → x = 0) {a : ℕ} (ha : 1 ≤ a) {x : ι → ℂ} (hx : x ≠ 0)
  {c : ℂ} (h : (MilnorFibres.EvenMapRemarks.Qf f)^[a] x = c • x) :
  ∃ (t : ℂ), t ≠ 0 ∧ (MilnorFibres.EvenMapRemarks.Qf f)^[a] (t • x) = t • x
```

```text
'MilnorFibres.QuotedCycles.lift_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `∀ (i : ι), (f i).IsHomogeneous d` (named `hf`)
  - `2 ≤ d` (named `hd`)
  - `∀ (x : ι → ℂ), MilnorFibres.EvenMapRemarks.Qf f x = 0 → x = 0` (named `h0`)
  - `1 ≤ a` (named `ha`)
  - `x ≠ 0` (named `hx`)
  - `(MilnorFibres.EvenMapRemarks.Qf f)^[a] x = c • x` (named `h`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`MilnorFibres.EvenMapRemarks.Qf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-evenmapremarks-qf), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`MilnorFibres.EvenMapRemarks.Dq`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-evenmapremarks-dq), [`F16.roots`](VERIFY.md#def-f16-roots), [`NFEXP.lf`](VERIFY-DEFINITIONS.md#def-nfexp-lf), [`MilnorFibres.CrassMap.crass`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-crassmap-crass), [`MilnorFibres.CrassMap.uc`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-crassmap-uc), [`MilnorFibres.QuotedCycles.LeOutside`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotedcycles-leoutside), [`MilnorFibres.QuotedCycles.Dcyc`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotedcycles-dcyc), [`MilnorFibres.QuotedCycles.LePlane`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotedcycles-leplane), [`MilnorFibres.QuotedCycles.LeAll`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotedcycles-leall), [`MilnorFibres.QuotedCycles.PCF`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotedcycles-pcf), [`MilnorFibres.QuotedCycles.PostCrit`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotedcycles-postcrit).

### 6.10, remark

Heading in `CORRESPONDENCE.md`: Remark 6.10

**Printed text.**

> The degree and the divisibility in Proposition 6.1 determine $q$ up to a constant factor, by a theorem of Terao on multiarrangements that we recall here. What we add is the set on which $q$ is real: it is $\Kper\cup\{0\}$, the period cone with the point $0$, and this gives the relation with the cluster parking functions. Let $n\ge2$, $m=2k$, and let $D^{(m+1)}$ be the module of the polynomial vector fields $\theta$ on $\VC$ such that $\theta(b)$ is divisible by $b^{m+1}$ for each root $b$. Terao proved that it is free with a basis of degrees $kh+m_1,\dots,kh+m_n$, where $m_1,\dots,m_n$ are the exponents of $W$ [Terao2002, Theorem 1.1]. The smallest exponent is $1$, and it occurs once. Therefore the vector fields of degree $kh+1$ in $D^{(m+1)}$ form a line. As $b^{m+1}$ divides $b\circ q$, this line is spanned by $\sum_jq_j\partial_j$, where the $q_j$ are the coordinates of $q$. So the degree and the divisibility determine $q$ up to a constant factor. Yoshinaga [Yoshinaga2002, Theorem 7] constructs a basis of such modules from the primitive derivation. Integral formulas for a basis are known for type $A$ [SuyamaYoshinaga2021] and for the groups $G(r,p,\ell)$ [FeiginWangYoshinaga2025, Section 3], which include the types $B$ and $D$. Such modules for complex reflection groups are studied in [HogeManoRohrleStump2019,AbeRohrleStumpYoshinaga2024].
>
> The map also occurs in the theory of quasi-invariants. By $\ip a{q(x)}-\ip a{q(s_bx)}=\ip ab\,b(q(x))$ the components of $q$ are invariant under $s_b$ up to a multiple of $b^{2k+1}$. So they are quasi-invariants of multiplicity $k$ in the sense of Chalykh and Veselov [ChalykhVeselov1990,FeiginVeselov2002]. This relation is known: the $W$-invariant vector fields in the modules above correspond to the copies of the reflection representation in the quasi-invariants [AbeEnomotoFeiginYoshinaga2024, Theorem 3.4]. Quasi-invariants are related to rational Cherednik algebras in [BerestEtingofGinzburg2003].

**Status:** proved. **Assumptions:** none.

`MilnorFibres.EvenMapRemarks.line`, file `MilnorFibres/ShortProofs/EvenMapRemarks.lean`

```lean
theorem MilnorFibres.EvenMapRemarks.line {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 1 ≤ m) (he : Even m)
  {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  (∃ (i : B), q i ≠ 0) ∧
    ∀ (θ : B → MvPolynomial B ℂ),
      ((∀ (i : B), (θ i).IsHomogeneous (m / 2 * χ.order + 1)) ∧
          ∀ u ∈ F16.roots cs,
            NFEXP.lf (CLFOLDOPP.pr M u) ^ (m + 1) ∣
              ∑ i : B, MvPolynomial.C ((CLFOLDOPP.pr M u) (Pi.single i 1)) * θ i) ↔
        ∃ (c : ℂ), ∀ (i : B), θ i = MvPolynomial.C c * q i
```

```text
'MilnorFibres.EvenMapRemarks.line' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.EvenMapRemarks.quasi_invariant`, file `MilnorFibres/ShortProofs/EvenMapRemarks.lean`

```lean
theorem MilnorFibres.EvenMapRemarks.quasi_invariant {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} (hM : F16.IsIrreducible M) (hm : 1 ≤ m)
  (he : Even m) {q : B → MvPolynomial B ℂ}
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) {u : B →₀ ℝ} (hu : u ∈ CLHREAL.PR cs)
  (a : B →₀ ℝ) :
  (∀ (x : B → ℂ),
      (CLFOLDOPP.pr M a) (MilnorFibres.EvenMapRemarks.Qf q x) -
          (CLFOLDOPP.pr M a) (MilnorFibres.EvenMapRemarks.Qf q ((CLHREAL.wC cs (F16.rootRefl cs u)) x)) =
        2 * ↑(((F16.CoxeterMatrix.geometricForm M) a) u) * (CLFOLDOPP.pr M u) (MilnorFibres.EvenMapRemarks.Qf q x)) ∧
    ∃ (r : MvPolynomial B ℂ),
      ∀ (x : B → ℂ),
        (CLFOLDOPP.pr M a) (MilnorFibres.EvenMapRemarks.Qf q x) -
            (CLFOLDOPP.pr M a) (MilnorFibres.EvenMapRemarks.Qf q ((CLHREAL.wC cs (F16.rootRefl cs u)) x)) =
          (CLFOLDOPP.pr M u) x ^ (m + 1) * (MvPolynomial.eval x) r
```

```text
'MilnorFibres.EvenMapRemarks.quasi_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)
  - `u ∈ CLHREAL.PR cs` (named `hu`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`F16.roots`](VERIFY.md#def-f16-roots), [`NFEXP.lf`](VERIFY-DEFINITIONS.md#def-nfexp-lf), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`CLHREAL.PR`](VERIFY-DEFINITIONS-2.md#def-clhreal-pr), [`MilnorFibres.EvenMapRemarks.Qf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-evenmapremarks-qf), [`CLHREAL.wC`](VERIFY-DEFINITIONS-2.md#def-clhreal-wc), [`F16.rootRefl`](VERIFY-DEFINITIONS.md#def-f16-rootrefl), [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform).

### 6.12 (before), text

Heading in `CORRESPONDENCE.md`: Text before Lemma 6.12

**Printed text.**

> We call a continuous map $T\colon[0,1]\times\VC\to\VC$, $T_t=T(t,\cdot)$, a *reversible family* if $T_0=\id$, all $T_t$ commute with $W$, and for each $s<1$ there is a continuous map $T'\colon[0,1]\times\VC\to\VC$ with
>
> $$T'_0=\id,\qquad T'_u\circ T_s=T_{(1-u)s},\qquad T_s\circ T'_1=\id .\tag{6.2}$$
>
> For $u=1$ we get $T'_1\circ T_s=\id$, so $T_s$ is a bijection that commutes with $W$, and it maps $\Vreg$ onto itself. By (6.2) each $T'_u$ also maps $\Vreg$ onto itself. The maps $\sigma_t$ are a reversible family, where $T'_u$ multiplies $b$ by $(1-(1-u)s)/(1-s)$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.ReversibleFamilies.family_regular`, file `MilnorFibres/ShortProofs/ReversibleFamilies.lean`

```lean
theorem MilnorFibres.ReversibleFamilies.family_regular {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)}
  {T : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ} (hT : ITRETRACT.Fam W T) {s : ↑unitInterval} (hs : s ≠ 1) :
  ((Function.Bijective fun (y : Fin n → ℂ) ↦ T (s, y)) ∧
      (∀ g ∈ W, ∀ (y : Fin n → ℂ), T (s, (NCL.cmat g).mulVec y) = (NCL.cmat g).mulVec (T (s, y))) ∧
        (fun (y : Fin n → ℂ) ↦ T (s, y)) '' EVRETRACT.Reg W = EVRETRACT.Reg W) ∧
    ∀ (R : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
      Continuous R →
        (∀ (y : Fin n → ℂ), R (0, y) = y) →
          (∀ (u : ↑unitInterval) (y : Fin n → ℂ), R (u, T (s, y)) = T (unitInterval.symm u * s, y)) →
            (∀ (y : Fin n → ℂ), T (s, R (1, y)) = y) →
              (∀ (y : Fin n → ℂ), R (1, T (s, y)) = y) ∧
                ∀ (u : ↑unitInterval),
                  (Function.Bijective fun (y : Fin n → ℂ) ↦ R (u, y)) ∧
                    (fun (y : Fin n → ℂ) ↦ R (u, y)) '' EVRETRACT.Reg W = EVRETRACT.Reg W
```

```text
'MilnorFibres.ReversibleFamilies.family_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `ITRETRACT.Fam W T` (named `hT`)
  - `s ≠ 1` (named `hs`)

`MilnorFibres.ReversibleFamilies.sigma_family`, file `MilnorFibres/ShortProofs/ReversibleFamilies.lean`

```lean
theorem MilnorFibres.ReversibleFamilies.sigma_family {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) :
  ∃ (T : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
    ITRETRACT.Fam W T ∧
      (∀ (t : ↑unitInterval) (a b : Fin n → ℝ),
          T (t, fun (j : Fin n) ↦ ↑(a j) + ↑(b j) * Complex.I) = fun (j : Fin n) ↦
            ↑(a j) + ↑((1 - ↑t) * b j) * Complex.I) ∧
        ∀ (s : ↑unitInterval),
          s ≠ 1 →
            ∃ (R : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
              Continuous R ∧
                (∀ (y : Fin n → ℂ), R (0, y) = y) ∧
                  (∀ (u : ↑unitInterval) (y : Fin n → ℂ), R (u, T (s, y)) = T (unitInterval.symm u * s, y)) ∧
                    (∀ (y : Fin n → ℂ), T (s, R (1, y)) = y) ∧
                      ∀ (u : ↑unitInterval) (a b : Fin n → ℝ),
                        R (u, fun (j : Fin n) ↦ ↑(a j) + ↑(b j) * Complex.I) = fun (j : Fin n) ↦
                          ↑(a j) + ↑((1 - (1 - ↑u) * ↑s) / (1 - ↑s) * b j) * Complex.I
```

```text
'MilnorFibres.ReversibleFamilies.sigma_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

Definitions of the project in these statements: [`NCL.EV`](VERIFY.md#def-ncl-ev), [`ITRETRACT.Fam`](VERIFY-DEFINITIONS-2.md#def-itretract-fam), [`NCL.cmat`](VERIFY.md#def-ncl-cmat), [`EVRETRACT.Reg`](VERIFY-DEFINITIONS.md#def-evretract-reg).

### 6.12, lemma

Heading in `CORRESPONDENCE.md`: Lemma 6.12

**Printed text.**

> Let $T$ be a reversible family. There is a continuous map $S\colon[0,1]\times\VC\to\VC$ with $S_0=\id$ and $q\circ S_t=T_t\circ q$ for all $t$, and $S$ is a reversible family.

**Status:** proved. **Assumptions:** none.

`ITRETRACT.gen_lift`, file `MilnorFibres/ShortProofs/IterateRetraction.lean`

```lean
theorem ITRETRACT.gen_lift {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
  [Finite ↥W] (hf : FLATMAP.Flat W h k f) (hd : FLATMAP.DetF W k f) {T : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ}
  (hT : Continuous T) (hT0 : ∀ (y : Fin n → ℂ), T (0, y) = y)
  (hTr : ∀ (t : ↑unitInterval), t ≠ 1 → ∀ y ∈ EVRETRACT.Reg W, T (t, y) ∈ EVRETRACT.Reg W) :
  ∃ (S : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
    Continuous S ∧
      (∀ (x : Fin n → ℂ), S (0, x) = x) ∧
        ∀ (t : ↑unitInterval) (x : Fin n → ℂ), EVRETRACT.val f (S (t, x)) = T (t, EVRETRACT.val f x)
```

```text
'ITRETRACT.gen_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite ↥W` (instance)
  - `FLATMAP.Flat W h k f` (named `hf`)
  - `FLATMAP.DetF W k f` (named `hd`)
  - `Continuous T` (named `hT`)
  - `∀ (y : Fin n → ℂ), T (0, y) = y` (named `hT0`)
  - `∀ (t : ↑unitInterval), t ≠ 1 → ∀ y ∈ EVRETRACT.Reg W, T (t, y) ∈ EVRETRACT.Reg W` (named `hTr`)

`ITRETRACT.Fam.lift`, file `MilnorFibres/ShortProofs/IterateRetraction.lean`

```lean
theorem ITRETRACT.Fam.lift {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
  [Finite ↥W] (hf : FLATMAP.Flat W h k f) (hd : FLATMAP.DetF W k f) {T S : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ}
  (hT : ITRETRACT.Fam W T) (hS : Continuous S) (hS0 : ∀ (x : Fin n → ℂ), S (0, x) = x)
  (hSv : ∀ (t : ↑unitInterval) (x : Fin n → ℂ), EVRETRACT.val f (S (t, x)) = T (t, EVRETRACT.val f x)) :
  ITRETRACT.Fam W S
```

```text
'ITRETRACT.Fam.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite ↥W` (instance)
  - `FLATMAP.Flat W h k f` (named `hf`)
  - `FLATMAP.DetF W k f` (named `hd`)
  - `ITRETRACT.Fam W T` (named `hT`)
  - `Continuous S` (named `hS`)
  - `∀ (x : Fin n → ℂ), S (0, x) = x` (named `hS0`)
  - `∀ (t : ↑unitInterval) (x : Fin n → ℂ), EVRETRACT.val f (S (t, x)) = T (t, EVRETRACT.val f x)` (named `hSv`)

`ITRETRACT.family_lift_unique`, file `MilnorFibres/ShortProofs/UniqueLift.lean`

```lean
theorem ITRETRACT.family_lift_unique {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ}
  {f : Fin n → MvPolynomial (Fin n) ℂ} [Finite ↥W] (hf : FLATMAP.Flat W h k f) (hd : FLATMAP.DetF W k f)
  {T : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ} (hT : ITRETRACT.Fam W T) :
  ∃ (S : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
    (Continuous S ∧
        (∀ (x : Fin n → ℂ), S (0, x) = x) ∧
          ∀ (t : ↑unitInterval) (x : Fin n → ℂ), EVRETRACT.val f (S (t, x)) = T (t, EVRETRACT.val f x)) ∧
      ITRETRACT.Fam W S ∧
        ∀ (S' : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
          Continuous S' →
            (∀ (x : Fin n → ℂ), S' (0, x) = x) →
              (∀ (t : ↑unitInterval) (x : Fin n → ℂ), EVRETRACT.val f (S' (t, x)) = T (t, EVRETRACT.val f x)) → S' = S
```

```text
'ITRETRACT.family_lift_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite ↥W` (instance)
  - `FLATMAP.Flat W h k f` (named `hf`)
  - `FLATMAP.DetF W k f` (named `hd`)
  - `ITRETRACT.Fam W T` (named `hT`)

Definitions of the project in these statements: [`NCL.EV`](VERIFY.md#def-ncl-ev), [`FLATMAP.Flat`](VERIFY.md#def-flatmap-flat), [`FLATMAP.DetF`](VERIFY.md#def-flatmap-detf), [`EVRETRACT.Reg`](VERIFY-DEFINITIONS.md#def-evretract-reg), [`EVRETRACT.val`](VERIFY.md#def-evretract-val), [`ITRETRACT.Fam`](VERIFY-DEFINITIONS-2.md#def-itretract-fam).

### 6.13 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 6.13

**Printed text.**

> As $m'\ge2$, part (2) and Theorem 1.1 show that the inverse image $Z_r$ of the unit sphere of $V$ under $q^r$ is $W\times\mu_{D'}$-homotopy equivalent to $|\CPF^{(m')}(W)|$. So the level $m'$ is twice the parameter $l=(\kappa^r-1)/h$ of Theorem 6.8. The fixed points of $q^r$ correspond to the parking functions $\mathrm{Park}_c(l)$, and the points at which $q^r$ is real and has length one form a space of the homotopy type of the cluster parking functions of level $2l$. For $r=1$ we have $l=k$ and $2l=m$, and $Z_1$ is even homeomorphic to $|\CPF^{(m)}(W)|$ by Theorem 1.2.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.IterateComplex.iterate_complex`, file `MilnorFibres/ShortProofs/IterateComplex.lean`

```lean
theorem MilnorFibres.IterateComplex.iterate_complex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {k : ℕ} (hk : 1 ≤ k)
  {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) (MilnorFibres.PeriodicPoints.pmap q)) {r : ℕ} (hr : 1 ≤ r) :
  ∃ (m' : ℕ),
    2 ≤ m' ∧
      Even m' ∧
        m' * χ.order + 2 = 2 * (k * χ.order + 1) ^ r ∧
          ∃ (P : MvPolynomial B ℂ) (_ : MILROT.IsGood cs (m' * χ.order + 2) P),
            (∀ (z : B → ℂ),
                (MvPolynomial.eval z) P =
                  ∑ i : B,
                    ∑ j : B,
                      ↑(((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) *
                          (MilnorFibres.PeriodicPoints.pmap q)^[r] z i *
                        (MilnorFibres.PeriodicPoints.pmap q)^[r] z j) ∧
              (∀ (z : B → ℂ),
                  (MvPolynomial.eval fun (i : B) ↦ (starRingEnd ℂ) (z i)) P =
                    (starRingEnd ℂ) ((MvPolynomial.eval z) P)) ∧
                ∃ (Z : SubMulAction (MILROT.GG cs (m' * χ.order + 2)) (B → ℂ)),
                  (∀ (z : B → ℂ),
                      z ∈ Z ↔
                        (∀ (i : B), ((MilnorFibres.PeriodicPoints.pmap q)^[r] z i).im = 0) ∧
                          (MvPolynomial.eval z) P = 1) ∧
                    ∀ (s : Bool),
                      ∃ (a : MulAction (MILROT.GG cs (m' * χ.order + 2)) (MILROT.VT χ m')) (hr :
                        MILROT.IsRot χ m' s a),
                        N3REC.GEquiv (MILROT.GG cs (m' * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m')) ↥Z
```

```text
'MilnorFibres.IterateComplex.iterate_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ k` (named `hk`)
  - `EVEN.IsQ cs χ (k + k) (MilnorFibres.PeriodicPoints.pmap q)` (named `hQ`)
  - `1 ≤ r` (named `hr`)

`MilnorFibres.IteratesJoint.iterates_joint`, file `MilnorFibres/ShortProofs/IteratesJoint.lean`

```lean
theorem MilnorFibres.IteratesJoint.iterates_joint {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {k : ℕ} (hk : 1 ≤ k)
  {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))
  {r : ℕ} (hr : 1 ≤ r) :
  ∃ (l : ℕ),
    l * χ.order = (k * χ.order + 1) ^ r - 1 ∧
      2 ≤ 2 * l ∧
        2 * l * χ.order + 2 = 2 * (k * χ.order + 1) ^ r ∧
          ∃ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (2 * l * χ.order + 2) P) (Z :
            SubMulAction (MILROT.GG cs (2 * l * χ.order + 2)) (B → ℂ)),
            (∀ (z : B → ℂ),
                (MvPolynomial.eval z) P =
                  ∑ i : B,
                    ∑ j : B,
                      ↑(((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) *
                          (fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))^[r] z i *
                        (fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))^[r] z j) ∧
              ↑Z =
                  {z : B → ℂ |
                    (∀ (i : B), ((fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))^[r] z i).im = 0) ∧
                      (MvPolynomial.eval z) P = 1} ∧
                (∃ (sg : C(↥hP.Lev, ↥hP.Lev)),
                    (∀ (y : ↥hP.Lev), ↑(sg y) ∈ Z) ∧
                      MilnorFibres.StrongRetraction.IsSDR (MILROT.GG cs (2 * l * χ.order + 2)) {y : ↥hP.Lev | ↑y ∈ Z}
                        sg) ∧
                  ∀ (s : Bool) (a : MulAction (MILROT.GG cs (2 * l * χ.order + 2)) (MILROT.VT χ (2 * l)))
                    (h : MILROT.IsRot χ (2 * l) s a), MILROT.CpfEquiv χ (2 * l) a h.inv ↥Z
```

```text
'MilnorFibres.IteratesJoint.iterates_joint' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ k` (named `hk`)
  - `EVEN.IsQ cs χ (k + k) fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)
  - `1 ≤ r` (named `hr`)

`MilnorFibres.PreimageOfSphere.preimage_one`, file `MilnorFibres/ShortProofs/PreimageOfSphere.lean`

```lean
theorem MilnorFibres.PreimageOfSphere.preimage_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {k : ℕ} (hk : 1 ≤ k)
  {q : B → MvPolynomial B ℂ} (hQ : EVEN.IsQ cs χ (k + k) fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  (∀ (l : ℕ), l * χ.order = (k * χ.order + 1) ^ 1 - 1 → l = k ∧ 2 * l = k + k) ∧
    ∃ (AC : MulAction (PLDIH.DG cs ((k + k) * χ.order + 2)) (B → ℂ)),
      PLDIH.IsCj cs ((k + k) * χ.order + 2) AC ∧
        (∀ (g : PLDIH.DG cs ((k + k) * χ.order + 2)),
            ∀ z ∈ MilnorFibres.PreimageOfSphere.Zr M q 1, SMul.smul g z ∈ MilnorFibres.PreimageOfSphere.Zr M q 1) ∧
          ∀ (s : Bool),
            ∃ (a : MulAction (PLDIH.DG cs ((k + k) * χ.order + 2)) (MILROT.VT χ (k + k))) (h :
              PLDIH.IsDih χ (k + k) s a) (e :
              HXP3T95HT.R (MILROT.Kx χ (k + k)) ≃ₜ ↑(MilnorFibres.PreimageOfSphere.Zr M q 1)),
              ∀ (g : PLDIH.DG cs ((k + k) * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ (k + k))),
                ↑(e (g • t)) = SMul.smul g ↑(e t)
```

```text
'MilnorFibres.PreimageOfSphere.preimage_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ k` (named `hk`)
  - `EVEN.IsQ cs χ (k + k) fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.PeriodicPoints.periodic_points`: see its first entry in `VERIFY.md`.

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`MilnorFibres.PeriodicPoints.pmap`](VERIFY.md#def-milnorfibres-periodicpoints-pmap), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.StrongRetraction.IsSDR`](VERIFY.md#def-milnorfibres-strongretraction-issdr), [`MILROT.CpfEquiv`](VERIFY.md#def-milrot-cpfequiv), [`PLDIH.DG`](VERIFY.md#def-pldih-dg), [`PLDIH.IsCj`](VERIFY.md#def-pldih-iscj), [`MilnorFibres.PreimageOfSphere.Zr`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-preimageofsphere-zr), [`PLDIH.IsDih`](VERIFY.md#def-pldih-isdih), [`C86.Rlz`](VERIFY.md#def-c86-rlz), [`NCCount.IsFinIrrRefl`](VERIFY.md#def-nccount-isfinirrrefl), [`C86.EV`](VERIFY.md#def-c86-ev), [`C86.Rlz.G`](VERIFY.md#def-c86-rlz-g), [`NCCount.IsCoxeterElt`](VERIFY.md#def-nccount-iscoxeterelt), [`EVMIL.T`](VERIFY.md#def-evmil-t), [`EVRETRACT.val`](VERIFY.md#def-evretract-val), [`MilnorFibres.PeriodicPoints.iter`](VERIFY.md#def-milnorfibres-periodicpoints-iter), [`PaperP.IsSys`](VERIFY.md#def-paperp-issys), [`PaperP.Reduced`](VERIFY.md#def-paperp-reduced), [`PaperP.IsoR`](VERIFY.md#def-paperp-isor).

### 7.2, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.2

**Printed text.**

> Suppose that for each closed $H$ with $s\ge1$ the following holds. Let $\varphi'\colon X'_E\to Y'_E$ be a $\Gamma$-map that restricts to a homotopy equivalence $X_{E'}\to Y_{E'}$ for each closed $H'\supsetneq H$ that is generated, up to closure, by $H$ and elements of $N_G(H)$, where $E'=E_{H'}$. Then $\varphi'$ extends to a $\Gamma$-map $X_E\to Y_E$ that is a homotopy equivalence. Under this condition $|\Delta|$ and $Y$ are $G$-homotopy equivalent.

**Status:** proved. **Assumptions:** none.

`Z3Stage.lem_stages`, file `Library/MilnorSteps/StageLemma.lean`

```lean
theorem Z3Stage.lem_stages {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hA : Fr1G3.IsFull A) (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L)
  {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f] (hf : N3RATL.PolF (m * χ.order + 2) f)
  (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0)
  (hs :
    ∀ (H : Subgroup (Fr1G3.GD χ m)),
      Fr1G3.Closed E H → 1 ≤ Fr1G3.dm E H → Z3Stage.StP E (Fr1G3.Xc A) (N3RATL.Lv f) H) :
  N3REC.GEquiv (Fr1G3.GD χ m) (HXP3T95HT.R (Fr1G3.KA A)) (N3RATL.Lv f)
```

```text
'Z3Stage.lem_stages' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)
  - `Fr1G3.IsFull A` (named `hA`)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)
  - `∀ (H : Subgroup (Fr1G3.GD χ m)), Fr1G3.Closed E H → 1 ≤ Fr1G3.dm E H → Z3Stage.StP E (Fr1G3.Xc A) (N3RATL.Lv f) H` (named `hs`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`Fr1G3.dm`](VERIFY-DEFINITIONS-2.md#def-fr1g3-dm), [`Z3Stage.StP`](VERIFY-DEFINITIONS.md#def-z3stage-stp), [`Fr1G3.Xc`](VERIFY-DEFINITIONS-2.md#def-fr1g3-xc), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr).

### Section 7.1, text of the section: the embedding of the complex, closed subgroups, the scalars, and the case s = 1

Heading in `CORRESPONDENCE.md`: Section 7.1: the fixed spaces, and the case s = 1

**Printed text.**

> We embed $|\Delta|$ in $\Kper$ by $\sum t_vv\mapsto\Psi(\sum t_v\rho_1(v))$. It meets each ray of $\Kper$ in one point. Fix a good form $f$ and let $Y=\{f=1\}$. We subdivide $\Delta$ such that all fixed sets are subcomplexes. [...] A subgroup $H\le G$ is *closed* if it contains every element of $G$ that is the identity on $E_H$. For a subgroup $L$ with closure $H$ we have $E_L=E_H$, $|\Delta|^L=|\Delta|^H$ and $Y^L=Y^H$.
>
> The group $\Gamma$ acts faithfully on $E$, and it contains $\mu_D$ as central scalars. By Theorem 2.2 and Proposition 2.8 $X_E$ and $Y_E$ are both homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$, and $\dim X_E\le s-1$. In particular $\Kper\cap E$ is not empty. It is stable under $\Gamma$, so by (4.2) the scalars in $\Gamma$ are the elements of $\mu_D$.
>
> If $s=1$, then $X'_E=\emptyset$, and $\Gamma$ acts on $E$ by scalars. So $\Gamma=\mu_D$, and $X_E$ and $Y_E$ are free transitive $\Gamma$-sets. This is the case $s=1$ of the condition.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.FixedLine.cone_meets`, file `MilnorFibres/ShortProofs/FixedLine.lean`

```lean
theorem MilnorFibres.FixedLine.cone_meets {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
  (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hE : MilnorFibres.FixedLine.Fixd H ≠ ⊥) :
  ∃ z ∈ SETCMP.KC cs χ st m Φ', z ∈ MilnorFibres.FixedLine.Fixd H
```

```text
'MilnorFibres.FixedLine.cone_meets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `MilnorFibres.FixedLine.Fixd H ≠ ⊥` (named `hE`)

`MilnorFibres.FixedLine.scalars`, file `MilnorFibres/ShortProofs/FixedLine.lean`

```lean
theorem MilnorFibres.FixedLine.scalars {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
  (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hE : MilnorFibres.FixedLine.Fixd H ≠ ⊥) :
  (∀ g ∈ Subgroup.normalizer ↑H,
      ∀ (u : ℂ), (∀ z ∈ MilnorFibres.FixedLine.Fixd H, g • z = u • z) → u ^ (m * χ.order + 2) = 1) ∧
    ∀ (u : ℂ),
      u ^ (m * χ.order + 2) = 1 →
        ∃ g ∈ Subgroup.center (MILROT.GG cs (m * χ.order + 2)),
          g ∈ Subgroup.normalizer ↑H ∧ ∀ (z : B → ℂ), g • z = u • z
```

```text
'MilnorFibres.FixedLine.scalars' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `MilnorFibres.FixedLine.Fixd H ≠ ⊥` (named `hE`)

`MilnorFibres.FixedLine.line`, file `MilnorFibres/ShortProofs/FixedLine.lean`

```lean
theorem MilnorFibres.FixedLine.line {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
  (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hE : Module.finrank ℂ ↥(MilnorFibres.FixedLine.Fixd H) = 1) :
  (∀ g ∈ Subgroup.normalizer ↑H,
      ∃! u : ℂ, u ^ (m * χ.order + 2) = 1 ∧ ∀ z ∈ MilnorFibres.FixedLine.Fixd H, g • z = u • z) ∧
    ((∃ z ∈ SETCMP.KC cs χ st m Φ', z ∈ MilnorFibres.FixedLine.Fixd H) ∧
        ∀ z ∈ SETCMP.KC cs χ st m Φ',
          z ∈ MilnorFibres.FixedLine.Fixd H →
            ∀ z' ∈ SETCMP.KC cs χ st m Φ',
              z' ∈ MilnorFibres.FixedLine.Fixd H →
                ∃! u : ℂ, u ^ (m * χ.order + 2) = 1 ∧ ∃ (r : ℝ), 0 < r ∧ z' = ↑r • u • z) ∧
      ∀ (P : MvPolynomial B ℂ),
        MILROT.IsGood cs (m * χ.order + 2) P →
          (∃ z ∈ MilnorFibres.FixedLine.Fixd H, (MvPolynomial.eval z) P = 1) ∧
            ∀ z ∈ MilnorFibres.FixedLine.Fixd H,
              (MvPolynomial.eval z) P = 1 →
                ∀ z' ∈ MilnorFibres.FixedLine.Fixd H,
                  (MvPolynomial.eval z') P = 1 → ∃! u : ℂ, u ^ (m * χ.order + 2) = 1 ∧ z' = u • z
```

```text
'MilnorFibres.FixedLine.line' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `Module.finrank ℂ ↥(MilnorFibres.FixedLine.Fixd H) = 1` (named `hE`)

`MilnorFibres.FixedSetLine.fixed_rays`, file `MilnorFibres/ShortProofs/FixedSetLine.lean`

```lean
theorem MilnorFibres.FixedSetLine.fixed_rays {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) (hH : EXTENDM.IsHolForm cs χ st m Φ') (e :
    HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ MilnorFibres.PeriodCone.Ray (MILROT.KK hM χ hm2 hst hH)),
    (∀ (g : MILROT.GG cs (m * χ.order + 2)) (x : HXP3T95HT.R (MILROT.Kx χ m)), e (g • x) = g • e x) ∧
      ∀ (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (x : HXP3T95HT.R (MILROT.Kx χ m))
        (z : ↥(MILROT.KK hM χ hm2 hst hH)),
        e x = MilnorFibres.PeriodCone.Ray.mk z →
          (x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H ↔ ↑z ∈ MilnorFibres.FixedLine.Fixd H)
```

```text
'MilnorFibres.FixedSetLine.fixed_rays' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.FixedSetLine.fixed_line`, file `MilnorFibres/ShortProofs/FixedSetLine.lean`

```lean
theorem MilnorFibres.FixedSetLine.fixed_line {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hE : Module.finrank ℂ ↥(MilnorFibres.FixedLine.Fixd H) = 1) :
  (MilnorFibres.FixedSetLine.FixD χ hM hm2 H).Nonempty ∧
    (∀ g ∈ Subgroup.normalizer ↑H,
        ∀ x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H, g • x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H) ∧
      (∀ x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H,
          ∀ y ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H,
            ∃! u : ↥(rootsOfUnity (m * χ.order + 2) ℂ), y = MilnorFibres.FixedSetLine.scal u • x) ∧
        (∀ g ∈ Subgroup.normalizer ↑H,
            ∃ (u : ↥(rootsOfUnity (m * χ.order + 2) ℂ)),
              (∀ z ∈ MilnorFibres.FixedLine.Fixd H, g • z = ↑↑u • z) ∧
                ∀ x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H, g • x = MilnorFibres.FixedSetLine.scal u • x) ∧
          ((∀ (g : MILROT.GG cs (m * χ.order + 2)), (∀ z ∈ MilnorFibres.FixedLine.Fixd H, g • z = z) → g ∈ H) →
            ∀ x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H,
              (∀ y ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H, ∃ g ∈ Subgroup.normalizer ↑H, g • x = y) ∧
                ∀ g ∈ Subgroup.normalizer ↑H, g • x = x → g ∈ H)
```

```text
'MilnorFibres.FixedSetLine.fixed_line' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Module.finrank ℂ ↥(MilnorFibres.FixedLine.Fixd H) = 1` (named `hE`)

`MilnorFibres.PlaneGraph.cpf_ray`, file `MilnorFibres/ShortProofs/PlaneGraph.lean`

```lean
theorem MilnorFibres.PlaneGraph.cpf_ray {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  (hL : Fr1G3.IsVC L) (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ')
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : Fr1G3.IsFull A) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)] :
  ∃ (F : Fr1G3.Xc A → E),
    Continuous F ∧
      (∀ (x : Fr1G3.Xc A), F x ∈ Fr1M.KE hL hM hm2 hst hH) ∧
        (∀ (g : Fr1G3.GD χ m) (x : Fr1G3.Xc A), F (g • x) = g • F x) ∧
          (∀ z ∈ Fr1M.KE hL hM hm2 hst hH, ∃ (x : Fr1G3.Xc A) (r : ℝ), 0 < r ∧ z = r • F x) ∧
            ∀ (x y : Fr1G3.Xc A) (r : ℝ), 0 < r → F y = r • F x → y = x
```

```text
'MilnorFibres.PlaneGraph.cpf_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `Fr1G3.IsVC L` (named `hL`)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `Fr1G3.IsFull A` (named `hA`)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)

`MilnorFibres.PlaneGraph.sd_inj`, file `MilnorFibres/ShortProofs/GraphQuotient.lean`

```lean
theorem MilnorFibres.PlaneGraph.sd_inj {V : Type} [Fintype V] [DecidableEq V] {K : Finset (Finset V)} :
  Function.Injective ⇑(N3REC.sd K)
```

```text
'MilnorFibres.PlaneGraph.sd_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none.

`MilnorFibres.PlaneGraph.sd_surj`, file `MilnorFibres/ShortProofs/GraphQuotient.lean`

```lean
theorem MilnorFibres.PlaneGraph.sd_surj {V : Type} [Fintype V] [DecidableEq V] {K : Finset (Finset V)} (hK : F1.IsComplex K) :
  Function.Surjective ⇑(N3REC.sd K)
```

```text
'MilnorFibres.PlaneGraph.sd_surj' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `F1.IsComplex K` (named `hK`)

`MilnorFibres.StageEmbedding.embedding`, file `MilnorFibres/ShortProofs/StageEmbedding.lean`

```lean
theorem MilnorFibres.StageEmbedding.embedding {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  Topology.IsClosedEmbedding (MilnorFibres.StageEmbedding.emb χ Φ') ∧
    (∀ (x : HXP3T95HT.R (MILROT.Kx χ m)), MilnorFibres.StageEmbedding.emb χ Φ' x ∈ SETCMP.KC cs χ st m Φ') ∧
      (∀ (g : MILROT.GG cs (m * χ.order + 2)) (x : HXP3T95HT.R (MILROT.Kx χ m)),
          MilnorFibres.StageEmbedding.emb χ Φ' (g • x) = g • MilnorFibres.StageEmbedding.emb χ Φ' x) ∧
        ∀ z ∈ SETCMP.KC cs χ st m Φ',
          ∃! y : B → ℂ, y ∈ Set.range (MilnorFibres.StageEmbedding.emb χ Φ') ∧ ∃ (r : ℝ), 0 < r ∧ y = r • z
```

```text
'MilnorFibres.StageEmbedding.embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

`MilnorFibres.StageEmbedding.fixed_subcomplexes`, file `MilnorFibres/ShortProofs/StageEmbedding.lean`

```lean
theorem MilnorFibres.StageEmbedding.fixed_subcomplexes {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M)
  (hm2 : 2 ≤ m) :
  F1.IsComplex (N3REC.chK (MILROT.Kx χ m)) ∧
    ∃ (s : HXP3T95HT.R (N3REC.chK (MILROT.Kx χ m)) ≃ₜ HXP3T95HT.R (MILROT.Kx χ m)),
      (∀ (y : HXP3T95HT.R (N3REC.chK (MILROT.Kx χ m))) (v : MILROT.VT χ m),
          ↑(s y) v = ∑ q : N3REC.Fc (MILROT.Kx χ m), ↑y q * if v ∈ q.s then (↑q.s.card)⁻¹ else 0) ∧
        (∀ (g : MILROT.GG cs (m * χ.order + 2)) (y : HXP3T95HT.R (N3REC.chK (MILROT.Kx χ m))), s (g • y) = g • s y) ∧
          ∀ (H : Subgroup (MILROT.GG cs (m * χ.order + 2))),
            F1.IsComplex (MilnorFibres.StageEmbedding.FixC (MILROT.Kx χ m) H) ∧
              MilnorFibres.StageEmbedding.FixC (MILROT.Kx χ m) H ⊆ N3REC.chK (MILROT.Kx χ m) ∧
                ⇑s ''
                    {y : HXP3T95HT.R (N3REC.chK (MILROT.Kx χ m)) |
                      ↑y ∈ HXP3T95HW.Coord (MilnorFibres.StageEmbedding.FixC (MILROT.Kx χ m) H)} =
                  MilnorFibres.FixedSetLine.FixD χ hM hm2 H
```

```text
'MilnorFibres.StageEmbedding.fixed_subcomplexes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

`MilnorFibres.LineFibre.line_stage`, file `MilnorFibres/ShortProofs/LineFibre.lean`

```lean
theorem MilnorFibres.LineFibre.line_stage {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (hE : Module.finrank ℂ ↥(MilnorFibres.FixedLine.Fixd H) = 1)
  (hc : ∀ (g : MILROT.GG cs (m * χ.order + 2)), (∀ z ∈ MilnorFibres.FixedLine.Fixd H, g • z = z) → g ∈ H)
  {f : MvPolynomial B ℂ} (hf : MILROT.IsGood cs (m * χ.order + 2) f) :
  (∃ (u : ↥(Subgroup.normalizer ↑H) →* ↥(rootsOfUnity (m * χ.order + 2) ℂ)),
      Function.Surjective ⇑u ∧
        u.ker = H.subgroupOf (Subgroup.normalizer ↑H) ∧
          ∀ (g : ↥(Subgroup.normalizer ↑H)), ∀ z ∈ MilnorFibres.FixedLine.Fixd H, ↑g • z = ↑↑(u g) • z) ∧
    ((MilnorFibres.FixedSetLine.FixD χ hM hm2 H).Nonempty ∧
        ∀ x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H,
          (∀ g ∈ Subgroup.normalizer ↑H, g • x ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H) ∧
            (∀ y ∈ MilnorFibres.FixedSetLine.FixD χ hM hm2 H, ∃ g ∈ Subgroup.normalizer ↑H, g • x = y) ∧
              ∀ g ∈ Subgroup.normalizer ↑H, g • x = x → g ∈ H) ∧
      {z : B → ℂ | z ∈ MilnorFibres.FixedLine.Fixd H ∧ (MvPolynomial.eval z) f = 1}.Nonempty ∧
        ∀ x ∈ {z : B → ℂ | z ∈ MilnorFibres.FixedLine.Fixd H ∧ (MvPolynomial.eval z) f = 1},
          (∀ g ∈ Subgroup.normalizer ↑H,
              g • x ∈ {z : B → ℂ | z ∈ MilnorFibres.FixedLine.Fixd H ∧ (MvPolynomial.eval z) f = 1}) ∧
            (∀ y ∈ {z : B → ℂ | z ∈ MilnorFibres.FixedLine.Fixd H ∧ (MvPolynomial.eval z) f = 1},
                ∃ g ∈ Subgroup.normalizer ↑H, g • x = y) ∧
              ∀ g ∈ Subgroup.normalizer ↑H, g • x = x → g ∈ H
```

```text
'MilnorFibres.LineFibre.line_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Module.finrank ℂ ↥(MilnorFibres.FixedLine.Fixd H) = 1` (named `hE`)
  - `∀ (g : MILROT.GG cs (m * χ.order + 2)), (∀ z ∈ MilnorFibres.FixedLine.Fixd H, g • z = z) → g ∈ H` (named `hc`)
  - `MILROT.IsGood cs (m * χ.order + 2) f` (named `hf`)

`MilnorFibres.ClosedSubgroups.closed_subgroups`, file `MilnorFibres/ShortProofs/ClosedSubgroups.lean`

```lean
theorem MilnorFibres.ClosedSubgroups.closed_subgroups {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  (L : Subgroup (MILROT.GG cs (m * χ.order + 2))) :
  ∃ (H : Subgroup (MILROT.GG cs (m * χ.order + 2))),
    (∀ (g : MILROT.GG cs (m * χ.order + 2)), g ∈ H ↔ ∀ (x : B → ℂ), (∀ h ∈ L, h • x = x) → g • x = x) ∧
      L ≤ H ∧
        (∀ (g : MILROT.GG cs (m * χ.order + 2)), (∀ (x : B → ℂ), (∀ h ∈ H, h • x = x) → g • x = x) → g ∈ H) ∧
          (∀ (x : B → ℂ), (∀ h ∈ L, h • x = x) ↔ ∀ h ∈ H, h • x = x) ∧
            (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (y : ↥hQ.Lev),
                (∀ h ∈ L, h • y = y) ↔ ∀ h ∈ H, h • y = y) ∧
              ∀ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m false a)
                (t : HXP3T95HT.R (MILROT.Kx χ m)), (∀ h_1 ∈ L, h_1 • t = t) ↔ ∀ h_1 ∈ H, h_1 • t = t
```

```text
'MilnorFibres.ClosedSubgroups.closed_subgroups' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MilnorFibres.FixedLine.Fixd`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fixedline-fixd), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MilnorFibres.PeriodCone.Ray`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-ray), [`MILROT.KK`](VERIFY.md#def-milrot-kk), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`MilnorFibres.PeriodCone.instTopologicalSpaceRay`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-insttopologicalspaceray), [`MilnorFibres.FixedSetLine.actD`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fixedsetline-actd), [`MilnorFibres.PeriodCone.instMulActionRay`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-instmulactionray), [`MilnorFibres.PeriodCone.Ray.mk`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodcone-ray-mk), [`MilnorFibres.FixedSetLine.FixD`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fixedsetline-fixd), [`MilnorFibres.FixedSetLine.scal`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fixedsetline-scal), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`Fr1G3.Xc`](VERIFY-DEFINITIONS-2.md#def-fr1g3-xc), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`Fr1M.KE`](VERIFY-DEFINITIONS.md#def-fr1m-ke), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`N3REC.chK`](VERIFY-DEFINITIONS.md#def-n3rec-chk), [`N3REC.sd`](VERIFY-DEFINITIONS.md#def-n3rec-sd), [`F1.IsComplex`](VERIFY.md#def-f1-iscomplex), [`MilnorFibres.StageEmbedding.emb`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-stageembedding-emb), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.instFintypeFc`](VERIFY-DEFINITIONS.md#def-n3rec-instfintypefc), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.vtA`](VERIFY.md#def-milrot-vta), [`MilnorFibres.StageEmbedding.FixC`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-stageembedding-fixc), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot).

### Section 7.2, text of the section: the plane graph and its D faces

Heading in `CORRESPONDENCE.md`: Section 7.2: the plane graph and its faces

**Printed text.**

> Let $s=2$. The results up to Lemma 7.6 hold for all $m\ge2$. [...] Let $\mathcal X\subset\PP(E)$ be the set of the lines that meet $\Kper$, and let $\overline\Gamma$ be the image of $\Gamma$ in $\mathrm{PGL}(E)$. The scalars in $\Gamma$ are the elements of $\mu_D$, and by (4.2) $\mathcal X$ is the quotient of the finite graph $X_E$ by the free action of $\mu_D$. So $\mathcal X$ is a connected finite graph embedded in the sphere $\PP(E)$, with
> \[
> \chi(\mathcal X)=\tfrac1D\bigl(1-(D-1)^2\bigr)=2-D .
> \]
> By the theorem of Schoenflies an embedded finite graph in the sphere is tame [Mohar and Thomassen 2001, Chapter 2]. So the complement of $\mathcal X$ has $D$ components, the *faces*. Each face $F$ is an open disc, and there is a continuous map from the closed disc to $\overline F$ that is a homeomorphism from the interior to $F$ and maps the boundary circle to a closed walk $\partial F$ in $\mathcal X$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.PlaneGraph.plane_graph`, file `MilnorFibres/ShortProofs/PlaneGraph.lean`

```lean
theorem MilnorFibres.PlaneGraph.plane_graph {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) (H : Subgroup (Fr1G3.GD χ m))
  (hd : Fr1G3.ds H = 2) {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  IsPathConnected (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)) ∧
    ∃ (v : ℕ) (e : ℕ),
      v + (m * χ.order + 2) = e + 2 ∧
        MilnorFibres.PlaneGraph.FinGraph (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)) v e
```

```text
'MilnorFibres.PlaneGraph.plane_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.ds H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

`MilnorFibres.PlaneGraph.graph_quot`, file `MilnorFibres/ShortProofs/GraphQuotient.lean`

```lean
theorem MilnorFibres.PlaneGraph.graph_quot {C : Type} [Group C] [Finite C] {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [Topology.CWComplex Set.univ] [Topology.RelCWComplex.Finite Set.univ]
  (hd : ∀ n ≥ 2, IsEmpty (Topology.RelCWComplex.cell Set.univ n)) (tr : C → Z → Z)
  (sm : (n : ℕ) → C → Topology.RelCWComplex.cell Set.univ n → Topology.RelCWComplex.cell Set.univ n)
  (one : ∀ (n : ℕ) (c : Topology.RelCWComplex.cell Set.univ n), sm n 1 c = c)
  (mul : ∀ (n : ℕ) (g g' : C) (c : Topology.RelCWComplex.cell Set.univ n), sm n (g * g') c = sm n g (sm n g' c))
  (free : ∀ (n : ℕ) (g : C) (c : Topology.RelCWComplex.cell Set.univ n), sm n g c = c → g = 1)
  (map_sm :
    ∀ (n : ℕ) (g : C) (e : Topology.RelCWComplex.cell Set.univ n),
      ∀ y ∈ Metric.closedBall 0 1,
        ↑(Topology.RelCWComplex.map n (sm n g e)) y = tr g (↑(Topology.RelCWComplex.map n e) y))
  {D : ℕ}
  (hχ :
    Nat.card (Topology.RelCWComplex.cell Set.univ 0) + Nat.card C * D =
      Nat.card (Topology.RelCWComplex.cell Set.univ 1) + Nat.card C * 2)
  {T : Type} [TopologicalSpace T] (p : Z → T) (pc : Continuous p)
  (hp : ∀ (x y : Z), p x = p y ↔ ∃ (g : C), y = tr g x) :
  ∃ (v : ℕ) (e : ℕ), v + D = e + 2 ∧ MilnorFibres.PlaneGraph.FinGraph (Set.range p) v e
```

```text
'MilnorFibres.PlaneGraph.graph_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite C` (instance)
  - `T2Space Z` (instance)
  - `Topology.RelCWComplex.Finite Set.univ` (instance)
  - `∀ n ≥ 2, IsEmpty (Topology.RelCWComplex.cell Set.univ n)` (named `hd`)
  - `∀ (n : ℕ) (c : Topology.RelCWComplex.cell Set.univ n), sm n 1 c = c` (named `one`)
  - `∀ (n : ℕ) (g g' : C) (c : Topology.RelCWComplex.cell Set.univ n), sm n (g * g') c = sm n g (sm n g' c)` (named `mul`)
  - `∀ (n : ℕ) (g : C) (c : Topology.RelCWComplex.cell Set.univ n), sm n g c = c → g = 1` (named `free`)
  - `∀ (n : ℕ) (g : C) (e : Topology.RelCWComplex.cell Set.univ n), ∀ y ∈ Metric.closedBall 0 1, ↑(Topology.RelCWComplex.map n (sm n g e)) y = tr g (↑(Topology.RelCWComplex.map n e) y)` (named `map_sm`)
  - `Nat.card (Topology.RelCWComplex.cell Set.univ 0) + Nat.card C * D = Nat.card (Topology.RelCWComplex.cell Set.univ 1) + Nat.card C * 2` (named `hχ`)
  - `Continuous p` (named `pc`)
  - `∀ (x y : Z), p x = p y ↔ ∃ (g : C), y = tr g x` (named `hp`)

`MilnorFibres.PlaneGraph.face_card`, file `MilnorFibres/ShortProofs/PlaneFaces.lean`

```lean
theorem MilnorFibres.PlaneGraph.face_card {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) (H : Subgroup (Fr1G3.GD χ m)) (hd : Fr1G3.ds H = 2)
  {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  Nat.card ↑(MilnorFibres.PlaneGraph.PFace (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H))) =
    m * χ.order + 2
```

```text
'MilnorFibres.PlaneGraph.face_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.ds H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

`MilnorFibres.PlaneGraph.face_disc`, file `MilnorFibres/ShortProofs/PlaneFaces.lean`

```lean
theorem MilnorFibres.PlaneGraph.face_disc {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  {H : Subgroup (Fr1G3.GD χ m)} (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) (hd : Fr1G3.ds H = 2)
  {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  ∃ (v : ℕ) (e : ℕ) (a : Fin v → Projectivization ℂ ↥(N3RATL.EH E H)) (b :
    Fin e → ℝ → Projectivization ℂ ↥(N3RATL.EH E H)),
    v + (m * χ.order + 2) = e + 2 ∧
      MilnorFibres.PlaneGraph.IsGr (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)) a b ∧
        ∀ F ∈ MilnorFibres.PlaneGraph.PFace (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)),
          MilnorFibres.PlaneGraph.DiscFace F a b
```

```text
'MilnorFibres.PlaneGraph.face_disc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.ds H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

`MilnorFibres.PeriodExistence.onezero_exists`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

```lean
theorem MilnorFibres.PeriodExistence.onezero_exists {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {m : ℕ} (hI : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  (hm : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    EXTENDM.IsHolForm cs χ st m Φ' ∧
      ∀ (E : Type) [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E] [inst_2 : FiniteDimensional ℂ E]
        [inst_3 : DistribMulAction (Fr1G3.GD χ m) E] [inst_4 : N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E),
        Fr1G3.IsVC L →
          ∀ (H : Subgroup (Fr1G3.GD χ m)),
            Fr1G3.ds H = 2 →
              ∀ (z : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H) → ↥(N3RATL.EH E H)),
                (∀ (F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)), z F ∈ ↑F) →
                  ∀ (l : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H) → ↥(N3RATL.EH E H) →ₗ[ℂ] ℂ),
                    (∀ (F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)), (l F).ker = ℂ ∙ z F) →
                      ∃ (x : Fintype (Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H))),
                        Fintype.card (Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)) = m * χ.order + 2 ∧
                          (N3RATL.PolF (m * χ.order + 2) fun (x_1 : ↥(N3RATL.EH E H)) ↦
                              ∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1) ∧
                            ∃ (θ : ↥(N3RATL.EH E H) → ℝ),
                              ContinuousOn θ (Fr1Pl.Kp cs χ st m Φ' L H) ∧
                                (∀ x_1 ∈ Fr1Pl.Kp cs χ st m Φ' L H,
                                    ∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1 ≠ 0 ∧
                                      ∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1 =
                                        ↑‖∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1‖ *
                                          Complex.exp (↑(θ x_1) * Complex.I)) ∧
                                  ∀ (r : ℝ), 0 < r → ∀ x ∈ Fr1Pl.Kp cs χ st m Φ' L H, θ (↑r • x) = θ x
```

```text
'MilnorFibres.PeriodExistence.onezero_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.EvenDiscFaces.face_disc_even`, file `MilnorFibres/ShortProofs/EvenDiscFaces.lean`

```lean
theorem MilnorFibres.EvenDiscFaces.face_disc_even {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} {H : Subgroup (Fr1G3.GD χ m)} (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (he : Even m)
  (hL : Fr1G3.IsVC L) (hd : Fr1G3.ds H = 2) {st : B → B} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hP : Z3Per.IsPR cs χ st m R Φ') :
  ∃ (v : ℕ) (e : ℕ) (a : Fin v → Projectivization ℂ ↥(N3RATL.EH E H)) (b :
    Fin e → ℝ → Projectivization ℂ ↥(N3RATL.EH E H)),
    v + (m * χ.order + 2) = e + 2 ∧
      MilnorFibres.PlaneGraph.IsGr (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)) a b ∧
        ∀ F ∈ MilnorFibres.PlaneGraph.PFace (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)),
          MilnorFibres.PlaneGraph.DiscFace F a b
```

```text
'MilnorFibres.EvenDiscFaces.face_disc_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.ds H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Z3Per.IsPR cs χ st m R Φ'` (named `hP`)

`MilnorFibres.EvenDiscFaces.face_disc_even_exists`, file `MilnorFibres/ShortProofs/EvenDiscFaces.lean`

```lean
theorem MilnorFibres.EvenDiscFaces.face_disc_even_exists {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {m : ℕ} (hI : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  (hm : 2 ≤ m) (he : Even m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    Z3Per.IsPR cs χ st m R Φ' ∧
      ∀ (E : Type) [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E] [inst_2 : FiniteDimensional ℂ E]
        [inst_3 : DistribMulAction (Fr1G3.GD χ m) E] [inst_4 : N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E),
        Fr1G3.IsVC L →
          ∀ (H : Subgroup (Fr1G3.GD χ m)),
            Fr1G3.ds H = 2 →
              ∃ (v : ℕ) (e : ℕ) (a : Fin v → Projectivization ℂ ↥(N3RATL.EH E H)) (b :
                Fin e → ℝ → Projectivization ℂ ↥(N3RATL.EH E H)),
                v + (m * χ.order + 2) = e + 2 ∧
                  MilnorFibres.PlaneGraph.IsGr (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)) a b ∧
                    ∀ F ∈ MilnorFibres.PlaneGraph.PFace (MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H)),
                      MilnorFibres.PlaneGraph.DiscFace F a b
```

```text
'MilnorFibres.EvenDiscFaces.face_disc_even_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Even m` (named `he`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.PlaneGraphQuotient.lines_quotient`, file `MilnorFibres/ShortProofs/PlaneGraphQuotient.lean`

```lean
theorem MilnorFibres.PlaneGraphQuotient.lines_quotient {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) (H : Subgroup (Fr1G3.GD χ m))
  (hd : Fr1G3.ds H = 2) {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : Fr1G3.IsFull A)
  [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)] :
  (∃ (v : ℕ) (e : ℕ), v + (m * χ.order + 1) ^ 2 = e + 1 ∧ MilnorFibres.PlaneGraph.FinGraph Set.univ v e) ∧
    (∀ (k : Multiplicative (ZMod (Fr1G3.dg χ m))) (x : ↑(N3REC.Fx H (Fr1G3.Xc A))), (Fr1Pr.qh H) k • x = x → k = 1) ∧
      ∃ (F : Fr1G3.Xc A → E),
        Continuous F ∧
          (∀ (g : Fr1G3.GD χ m) (x : Fr1G3.Xc A), F (g • x) = g • F x) ∧
            (∀ (x : ↑(N3REC.Fx H (Fr1G3.Xc A))), ∃ y ∈ Fr1Pl.Kp cs χ st m Φ' L H, ↑y = F ↑x) ∧
              (∀ y ∈ Fr1Pl.Kp cs χ st m Φ' L H, ∃! x : ↑(N3REC.Fx H (Fr1G3.Xc A)), ∃ (r : ℝ), 0 < r ∧ ↑y = r • F ↑x) ∧
                ∃ (p : ↑(N3REC.Fx H (Fr1G3.Xc A)) → ↑(MilnorFibres.PlaneGraph.Lines (Fr1Pl.Kp cs χ st m Φ' L H))),
                  Topology.IsQuotientMap p ∧
                    (∀ (x : ↑(N3REC.Fx H (Fr1G3.Xc A))),
                        ∃ (y : ↥(N3RATL.EH E H)) (h : y ≠ 0), ↑y = F ↑x ∧ ↑(p x) = Projectivization.mk ℂ y h) ∧
                      ∀ (x y : ↑(N3REC.Fx H (Fr1G3.Xc A))),
                        p x = p y ↔ ∃ (k : Multiplicative (ZMod (Fr1G3.dg χ m))), y = (Fr1Pr.qh H) k • x
```

```text
'MilnorFibres.PlaneGraphQuotient.lines_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.ds H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `Fr1G3.IsFull A` (named `hA`)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)

`MilnorFibres.FixedLine.scalars`: see its first entry in this part of the guide.

`MilnorFibres.PlaneGraph.schoenflies_faces`, file `MilnorFibres/ShortProofs/GraphFaces.lean`

```lean
theorem MilnorFibres.PlaneGraph.schoenflies_faces {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (h2 : Module.finrank ℂ V = 2) (X : Set (Projectivization ℂ V)) (v e : ℕ) (a : Fin v → Projectivization ℂ V)
  (b : Fin e → ℝ → Projectivization ℂ V) (hg : MilnorFibres.PlaneGraph.IsGr X a b) (hX : IsConnected X)
  (F : Set (Projectivization ℂ V)) : F ∈ MilnorFibres.PlaneGraph.PFace X → MilnorFibres.PlaneGraph.DiscFace F a b
```

```text
'MilnorFibres.PlaneGraph.schoenflies_faces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Module.finrank ℂ V = 2` (named `h2`)
  - `MilnorFibres.PlaneGraph.IsGr X a b` (named `hg`)
  - `IsConnected X` (named `hX`)
  - `F ∈ MilnorFibres.PlaneGraph.PFace X`

`MilnorFibres.AuditSolution.faces_of_graphs`, file `AuditExtra/SolutionFaces.lean`

```lean
theorem MilnorFibres.AuditSolution.faces_of_graphs : MilnorFibres.ChallengeFaces.Faces_of_graphs
```

```text
'MilnorFibres.AuditSolution.faces_of_graphs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - those in the definition of `Faces_of_graphs` below

The definition of `AuditExtra/ChallengeFaces.lean` that `faces_of_graphs` proves:

```lean
def MilnorFibres.ChallengeFaces.Faces_of_graphs : Prop :=
∀ (E : Type) [inst : NormedAddCommGroup E] [inst_1 : NormedSpace ℂ E],
  Module.finrank ℂ E = 2 →
    ∀ (X : Set (Projectivization ℂ E)) (v e : ℕ) (a : Fin v → Projectivization ℂ E)
      (b : Fin e → ℝ → Projectivization ℂ E),
      MilnorFibres.ChallengeFaces.IsFiniteGraph X a b →
        IsConnected X →
          ∀ (F : Set (Projectivization ℂ E)),
            MilnorFibres.ChallengeFaces.IsFace X F → MilnorFibres.ChallengeFaces.IsDiscWithClosedWalk F a b
```

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`Fr1G3.ds`](VERIFY-DEFINITIONS-2.md#def-fr1g3-ds), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`MilnorFibres.PlaneGraph.Lines`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-planegraph-lines), [`Fr1Pl.Kp`](VERIFY-DEFINITIONS.md#def-fr1pl-kp), [`MilnorFibres.PlaneGraph.FinGraph`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-planegraph-fingraph), [`MilnorFibres.PlaneGraph.PFace`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-planegraph-pface), [`MilnorFibres.PlaneGraph.IsGr`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-planegraph-isgr), [`MilnorFibres.PlaneGraph.DiscFace`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-planegraph-discface), [`Z3Planes.Face`](VERIFY-DEFINITIONS.md#def-z3planes-face), [`Fr1Pl.Uc`](VERIFY-DEFINITIONS.md#def-fr1pl-uc), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Per.IsPR`](VERIFY.md#def-z3per-ispr), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`Fr1G3.Xc`](VERIFY-DEFINITIONS-2.md#def-fr1g3-xc), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3REC.Nq`](VERIFY-DEFINITIONS.md#def-n3rec-nq), [`N3REC.Nm`](VERIFY-DEFINITIONS.md#def-n3rec-nm), [`N3REC.instMulActionNqElemFx`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionnqelemfx), [`Fr1Pr.qh`](VERIFY-DEFINITIONS.md#def-fr1pr-qh), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MilnorFibres.FixedLine.Fixd`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fixedline-fixd), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex).

### 7.3, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.3

**Printed text.**

> For each face $F$ let $z_F\in F$, and let $g=\prod_Fl_{z_F}$. This is a form of degree $D$, and there is a continuous function $\theta\colon\Kper\cap E\to\R$ with $g=|g|e^{\ii\theta}$ and $\theta(rx)=\theta(x)$ for $r>0$.

**Status:** proved. **Assumptions:** none.

`Z3Planes.lem_onezero`, file `Library/MilnorSteps/FixedPlanes.lean`

```lean
theorem Z3Planes.lem_onezero {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) (H : Subgroup (Fr1G3.GD χ m)) (hd : Fr1G3.ds H = 2)
  {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') (z : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H) → ↥(N3RATL.EH E H))
  (hz : ∀ (F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)), z F ∈ ↑F)
  (l : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H) → ↥(N3RATL.EH E H) →ₗ[ℂ] ℂ)
  (hker : ∀ (F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)), (l F).ker = ℂ ∙ z F) :
  ∃ (x : Fintype (Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H))),
    Fintype.card (Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)) = m * χ.order + 2 ∧
      (N3RATL.PolF (m * χ.order + 2) fun (x_1 : ↥(N3RATL.EH E H)) ↦
          ∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1) ∧
        ∃ (θ : ↥(N3RATL.EH E H) → ℝ),
          ContinuousOn θ (Fr1Pl.Kp cs χ st m Φ' L H) ∧
            (∀ x_1 ∈ Fr1Pl.Kp cs χ st m Φ' L H,
                ∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1 ≠ 0 ∧
                  ∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1 =
                    ↑‖∏ F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H), (l F) x_1‖ *
                      Complex.exp (↑(θ x_1) * Complex.I)) ∧
              ∀ (r : ℝ), 0 < r → ∀ x ∈ Fr1Pl.Kp cs χ st m Φ' L H, θ (↑r • x) = θ x
```

```text
'Z3Planes.lem_onezero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.ds H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `∀ (F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)), z F ∈ ↑F` (named `hz`)
  - `∀ (F : Z3Planes.Face (Fr1Pl.Kp cs χ st m Φ' L H)), (l F).ker = ℂ ∙ z F` (named `hker`)

`MilnorFibres.PeriodExistence.onezero_exists`: see its first entry in this part of the guide.

`MilnorFibres.PeriodStages.stages`: see its first entry in this part of the guide.

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`Fr1G3.ds`](VERIFY-DEFINITIONS-2.md#def-fr1g3-ds), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`Z3Planes.Face`](VERIFY-DEFINITIONS.md#def-z3planes-face), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`Fr1Pl.Kp`](VERIFY-DEFINITIONS.md#def-fr1pl-kp), [`Fr1Pl.Uc`](VERIFY-DEFINITIONS.md#def-fr1pl-uc), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`MilnorFibres.PeriodStages.IsPeriodMap`](VERIFY.md#def-milnorfibres-periodstages-isperiodmap), [`MilnorFibres.PeriodStages.Models`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-models), [`MilnorFibres.PeriodStages.Conj`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-conj), [`MilnorFibres.PeriodStages.OneZero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-onezero), [`MilnorFibres.PeriodStages.Special`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-special), [`MilnorFibres.PeriodStages.PlaneStage`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-planestage).

### 7.4, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.4

**Printed text.**

> Let $y=\C x$ be special.
> \begin{enumerate}
> \item If $y\in\mathcal X$, then every good form is nonzero at $x$, and $y=E_{H'}$ for a closed group $H'\supsetneq H$.
> \item If $y\notin\mathcal X$, then every $\Gamma$-invariant form of degree $D$ on $E$ is zero at $x$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`Z3Planes.lem_special`, file `Library/MilnorSteps/FixedPlanes.lean`

```lean
theorem Z3Planes.lem_special {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) {H : Subgroup (Fr1G3.GD χ m)} (hcl : Fr1G3.Closed E H)
  (hd : Fr1G3.dm E H = 2) {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') {x : E} (hs : Z3Planes.SpL H x) :
  (Z3Planes.InX cs χ st m Φ' L x →
      (∀ (f : E → ℂ) [N3RATL.Iv (Fr1G3.GD χ m) f],
          N3RATL.PolF (m * χ.order + 2) f → (∀ (y : E), y ≠ 0 → fderiv ℂ f y ≠ 0) → f x ≠ 0) ∧
        ∃ (J : Subgroup (Fr1G3.GD χ m)), H < J ∧ Fr1G3.Closed E J ∧ N3RATL.EH E J = ℂ ∙ x) ∧
    (¬Z3Planes.InX cs χ st m Φ' L x →
      ∀ (g : ↥(N3RATL.EH E H) → ℂ) [N3RATL.Iv (N3REC.Nq H) g], N3RATL.PolF (m * χ.order + 2) g → g ⟨x, hs.left⟩ = 0)
```

```text
'Z3Planes.lem_special' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `Fr1G3.Closed E H` (named `hcl`)
  - `Fr1G3.dm E H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `Z3Planes.SpL H x` (named `hs`)

`MilnorFibres.PeriodExistence.special_exists`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

```lean
theorem MilnorFibres.PeriodExistence.special_exists {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {m : ℕ} (hI : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  (hm : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    EXTENDM.IsHolForm cs χ st m Φ' ∧
      ∀ (E : Type) [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℂ E] [inst_2 : FiniteDimensional ℂ E]
        [inst_3 : DistribMulAction (Fr1G3.GD χ m) E] [inst_4 : N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E),
        Fr1G3.IsVC L →
          ∀ (H : Subgroup (Fr1G3.GD χ m)),
            Fr1G3.Closed E H →
              Fr1G3.dm E H = 2 →
                ∀ (x : E) (hs : Z3Planes.SpL H x),
                  (Z3Planes.InX cs χ st m Φ' L x →
                      (∀ (f : E → ℂ) [N3RATL.Iv (Fr1G3.GD χ m) f],
                          N3RATL.PolF (m * χ.order + 2) f → (∀ (y : E), y ≠ 0 → fderiv ℂ f y ≠ 0) → f x ≠ 0) ∧
                        ∃ (J : Subgroup (Fr1G3.GD χ m)), H < J ∧ Fr1G3.Closed E J ∧ N3RATL.EH E J = ℂ ∙ x) ∧
                    (¬Z3Planes.InX cs χ st m Φ' L x →
                      ∀ (g : ↥(N3RATL.EH E H) → ℂ) [N3RATL.Iv (N3REC.Nq H) g],
                        N3RATL.PolF (m * χ.order + 2) g → g ⟨x, hs.left⟩ = 0)
```

```text
'MilnorFibres.PeriodExistence.special_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.PeriodStages.stages`: see its first entry in this part of the guide.

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`Fr1G3.dm`](VERIFY-DEFINITIONS-2.md#def-fr1g3-dm), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`Z3Planes.SpL`](VERIFY-DEFINITIONS.md#def-z3planes-spl), [`Z3Planes.InX`](VERIFY-DEFINITIONS.md#def-z3planes-inx), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`N3REC.Nq`](VERIFY-DEFINITIONS.md#def-n3rec-nq), [`N3REC.Nm`](VERIFY-DEFINITIONS.md#def-n3rec-nm), [`N3RATL.ehDist`](VERIFY-DEFINITIONS.md#def-n3ratl-ehdist), [`Fr1G3.KeepL`](VERIFY-DEFINITIONS-2.md#def-fr1g3-keepl), [`Fr1G3.ScalarOn`](VERIFY-DEFINITIONS-2.md#def-fr1g3-scalaron), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`MilnorFibres.PeriodStages.IsPeriodMap`](VERIFY.md#def-milnorfibres-periodstages-isperiodmap), [`MilnorFibres.PeriodStages.Models`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-models), [`MilnorFibres.PeriodStages.Conj`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-conj), [`MilnorFibres.PeriodStages.OneZero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-onezero), [`MilnorFibres.PeriodStages.Special`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-special), [`MilnorFibres.PeriodStages.PlaneStage`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-planestage).

### 7.5, proposition

Heading in `CORRESPONDENCE.md`: Proposition 7.5

**Printed text.**

> Let $s=2$. Then $X_E$ and $Y_E$ are $\Gamma$-homotopy equivalent.

**Status:** proved. **Assumptions:** none.

`Z3Planes.prop_plane`, file `Library/MilnorSteps/FixedPlanes.lean`

```lean
theorem Z3Planes.prop_plane {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : Fr1G3.IsFull A) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)]
  (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f]
  (hf : N3RATL.PolF (m * χ.order + 2) f) (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) (H : Subgroup (Fr1G3.GD χ m))
  (hd : Fr1G3.ds H = 2) : N3REC.GEquiv (N3REC.Nq H) ↑(N3REC.Fx H (Fr1G3.Xc A)) ↑(N3REC.Fx H (N3RATL.Lv f))
```

```text
'Z3Planes.prop_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `Fr1G3.IsFull A` (named `hA`)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)
  - `Fr1G3.ds H = 2` (named `hd`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`Fr1G3.ds`](VERIFY-DEFINITIONS-2.md#def-fr1g3-ds), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`N3REC.Nq`](VERIFY-DEFINITIONS.md#def-n3rec-nq), [`N3REC.Nm`](VERIFY-DEFINITIONS.md#def-n3rec-nm), [`Fr1G3.Xc`](VERIFY-DEFINITIONS-2.md#def-fr1g3-xc), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`N3REC.instMulActionNqElemFx`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionnqelemfx).

### 7.6, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.6

**Printed text.**

> Let $s=2$, and suppose that $f|_E$ has a zero in $\PP(E)$ that is not special, or that the special lines in $\mathcal X$ form at most one $\overline\Gamma$-orbit. Then the condition of Lemma 7.2 holds for $H$.

**Status:** proved. **Assumptions:** none.

`Z3Planes.lem_planestage`, file `Library/MilnorSteps/FixedPlanes.lean`

```lean
theorem Z3Planes.lem_planestage {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) (hA : Fr1G3.IsFull A) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)]
  (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L) {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f]
  (hf : N3RATL.PolF (m * χ.order + 2) f) (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) {H : Subgroup (Fr1G3.GD χ m)}
  (cl : Fr1G3.Closed E H) (hd' : Fr1G3.dm E H = 2) {st : B → B} {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ')
  (hO :
    (∃ x ∈ N3RATL.EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬Z3Planes.SpL H x) ∨
      ∀ (x y : E),
        Z3Planes.SpL H x →
          Z3Planes.InX cs χ st m Φ' L x →
            Z3Planes.SpL H y →
              Z3Planes.InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer ↑H, ∃ (c : ℂ), c ≠ 0 ∧ g • x = c • y) :
  Z3Stage.StP E (Fr1G3.Xc A) (N3RATL.Lv f) H
```

```text
'Z3Planes.lem_planestage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `Fr1G3.IsFull A` (named `hA`)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)
  - `Fr1G3.Closed E H` (named `cl`)
  - `Fr1G3.dm E H = 2` (named `hd'`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `(∃ x ∈ N3RATL.EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬Z3Planes.SpL H x) ∨ ∀ (x y : E), Z3Planes.SpL H x → Z3Planes.InX cs χ st m Φ' L x → Z3Planes.SpL H y → Z3Planes.InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer ↑H, ∃ (c : ℂ), c ≠ 0 ∧ g • x = c • y` (named `hO`)

`MilnorFibres.PeriodExistence.planestage_exists`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

```lean
theorem MilnorFibres.PeriodExistence.planestage_exists {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {m : ℕ} (hI : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  (hm : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    EXTENDM.IsHolForm cs χ st m Φ' ∧
      ∀ (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)),
        Fr1G3.IsFull A →
          ∀ [inst : N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)] (E : Type) [inst_1 : NormedAddCommGroup E]
            [inst_2 : InnerProductSpace ℂ E] [inst_3 : FiniteDimensional ℂ E]
            [inst_4 : DistribMulAction (Fr1G3.GD χ m) E] [inst_5 : N3RATL.UA (Fr1G3.GD χ m) E]
            (L : ROTHOM.VC B ≃ₗ[ℂ] E),
            Fr1G3.IsVC L →
              ∀ (f : E → ℂ) [inst_6 : N3RATL.Iv (Fr1G3.GD χ m) f],
                N3RATL.PolF (m * χ.order + 2) f →
                  (∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) →
                    ∀ (H : Subgroup (Fr1G3.GD χ m)),
                      Fr1G3.Closed E H →
                        Fr1G3.dm E H = 2 →
                          ((∃ x ∈ N3RATL.EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬Z3Planes.SpL H x) ∨
                              ∀ (x y : E),
                                Z3Planes.SpL H x →
                                  Z3Planes.InX cs χ st m Φ' L x →
                                    Z3Planes.SpL H y →
                                      Z3Planes.InX cs χ st m Φ' L y →
                                        ∃ g ∈ Subgroup.normalizer ↑H, ∃ (c : ℂ), c ≠ 0 ∧ g • x = c • y) →
                            Z3Stage.StP E (Fr1G3.Xc A) (N3RATL.Lv f) H
```

```text
'MilnorFibres.PeriodExistence.planestage_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.PeriodStages.stages`: see its first entry in this part of the guide.

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`Fr1G3.dm`](VERIFY-DEFINITIONS-2.md#def-fr1g3-dm), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`Z3Planes.SpL`](VERIFY-DEFINITIONS.md#def-z3planes-spl), [`Z3Planes.InX`](VERIFY-DEFINITIONS.md#def-z3planes-inx), [`Z3Stage.StP`](VERIFY-DEFINITIONS.md#def-z3stage-stp), [`Fr1G3.Xc`](VERIFY-DEFINITIONS-2.md#def-fr1g3-xc), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`MilnorFibres.PeriodStages.IsPeriodMap`](VERIFY.md#def-milnorfibres-periodstages-isperiodmap), [`MilnorFibres.PeriodStages.Models`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-models), [`MilnorFibres.PeriodStages.Conj`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-conj), [`MilnorFibres.PeriodStages.OneZero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-onezero), [`MilnorFibres.PeriodStages.Special`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-special), [`MilnorFibres.PeriodStages.PlaneStage`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodstages-planestage).

### 7.7, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.7

**Printed text.**

> Let $m\ge3$. The condition of Lemma 7.6 holds for each closed $H$ with $s=2$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.PlaneOrbits.plane_orbits`, file `MilnorFibres/ShortProofs/PlaneOrbits.lean`

```lean
theorem MilnorFibres.PlaneOrbits.plane_orbits {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hI : F16.IsIrreducible M) (hm : 3 ≤ m) (hL : Fr1G3.IsVC L) {f : E → ℂ}
  [N3RATL.Iv (Fr1G3.GD χ m) f] (hf : N3RATL.PolF (m * χ.order + 2) f) (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0)
  {H : Subgroup (Fr1G3.GD χ m)} (cl : Fr1G3.Closed E H) (hd : Fr1G3.dm E H = 2) {st : B → B}
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (hH : EXTENDM.IsHolForm cs χ st m Φ') :
  (∃ x ∈ N3RATL.EH E H, x ≠ 0 ∧ f x = 0 ∧ ¬Z3Planes.SpL H x) ∨
    ∀ (x y : E),
      Z3Planes.SpL H x →
        Z3Planes.InX cs χ st m Φ' L x →
          Z3Planes.SpL H y →
            Z3Planes.InX cs χ st m Φ' L y → ∃ g ∈ Subgroup.normalizer ↑H, ∃ (c : ℂ), c ≠ 0 ∧ g • x = c • y
```

```text
'MilnorFibres.PlaneOrbits.plane_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `F16.IsIrreducible M` (named `hI`)
  - `3 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)
  - `Fr1G3.Closed E H` (named `cl`)
  - `Fr1G3.dm E H = 2` (named `hd`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`Fr1G3.dm`](VERIFY-DEFINITIONS-2.md#def-fr1g3-dm), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`Z3Planes.SpL`](VERIFY-DEFINITIONS.md#def-z3planes-spl), [`Z3Planes.InX`](VERIFY-DEFINITIONS.md#def-z3planes-inx).

### 7.8, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.8

**Printed text.**

> Let $v\in N\oplus\Lambda^3$, and let $\lambda\colon N\oplus\Lambda^3\to\Lambda$ be a $\Lambda$-map with $\lambda(v)=1$. Then a product of shears maps $v$ to the last basis vector of $\Lambda^3$.

**Status:** proved. **Assumptions:** none.

`PLZ4.straighten`, file `Library/MilnorSteps/TwoFreeSummands.lean`

```lean
theorem PLZ4.straighten {Γ : Type} [Group Γ] [Finite Γ] {N : Type} [AddCommGroup N] [_root_.Module (MonoidAlgebra ℤ Γ) N]
  (v : N × (Fin 3 → MonoidAlgebra ℤ Γ)) (l : N × (Fin 3 → MonoidAlgebra ℤ Γ) →ₗ[MonoidAlgebra ℤ Γ] MonoidAlgebra ℤ Γ)
  (hl : l v = 1) :
  ∃ (T : (N × (Fin 3 → MonoidAlgebra ℤ Γ)) ≃ₗ[MonoidAlgebra ℤ Γ] N × (Fin 3 → MonoidAlgebra ℤ Γ)),
    PLZ4.IsShearProd T ∧ T v = (0, Pi.single 2 1)
```

```text
'PLZ4.straighten' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite Γ` (instance)
  - `l v = 1` (named `hl`)

Definitions of the project in these statements: [`PLZ4.IsShearProd`](VERIFY-DEFINITIONS.md#def-plz4-isshearprod).

### 7.9, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.9

**Printed text.**

> Let $K$ and $K'$ be lattices of the same rank over $\Z$. Let $K$ be a submodule of a free $\Lambda$-module $F$ of finite rank such that $F/K$ is torsion free over $\Z$. Let $\Phi\colon K\oplus\Lambda^q\to K'\oplus\Lambda^q$ be an isomorphism and $\varphi\colon K\to K'$ its component. If $K'$ has a direct summand isomorphic to $\Lambda^2$, then there is a $\Lambda$-map $\vartheta\colon F\to K'$ such that $\varphi+\vartheta|_K$ is an isomorphism.

**Status:** proved. **Assumptions:** none.

`PLUNI.cancel_target`, file `Library/MilnorSteps/CancelLemma.lean`

```lean
theorem PLUNI.cancel_target {Γ : Type} [Group Γ] [Finite Γ] {F K' : Type} [AddCommGroup F]
  [_root_.Module (MonoidAlgebra ℤ Γ) F] [Module.Free (MonoidAlgebra ℤ Γ) F] [Module.Finite (MonoidAlgebra ℤ Γ) F]
  [AddCommGroup K'] [_root_.Module (MonoidAlgebra ℤ Γ) K'] (K : Submodule (MonoidAlgebra ℤ Γ) F)
  (hFK : ∀ (n : ℤ) (z : F ⧸ K), n ≠ 0 → n • z = 0 → z = 0) (_hK : Module.Free ℤ ↥K ∧ Module.Finite ℤ ↥K)
  (_hK' : Module.Free ℤ K' ∧ Module.Finite ℤ K') (_hr : Module.finrank ℤ ↥K = Module.finrank ℤ K') (q : ℕ)
  (Φ : (↥K × (Fin q → MonoidAlgebra ℤ Γ)) ≃ₗ[MonoidAlgebra ℤ Γ] K' × (Fin q → MonoidAlgebra ℤ Γ))
  (h2 : PLZ4.TwoFree (MonoidAlgebra ℤ Γ) K') :
  ∃ (ϑ : F →ₗ[MonoidAlgebra ℤ Γ] K') (e : ↥K ≃ₗ[MonoidAlgebra ℤ Γ] K'), ∀ (x : ↥K), e x = (Φ (x, 0)).1 + ϑ ↑x
```

```text
'PLUNI.cancel_target' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite Γ` (instance)
  - `Module.Free (MonoidAlgebra ℤ Γ) F` (instance)
  - `Module.Finite (MonoidAlgebra ℤ Γ) F` (instance)
  - `∀ (n : ℤ) (z : F ⧸ K), n ≠ 0 → n • z = 0 → z = 0` (named `hFK`)
  - `Module.Free ℤ ↥K ∧ Module.Finite ℤ ↥K` (named `_hK`)
  - `Module.Free ℤ K' ∧ Module.Finite ℤ K'` (named `_hK'`)
  - `Module.finrank ℤ ↥K = Module.finrank ℤ K'` (named `_hr`)
  - `PLZ4.TwoFree (MonoidAlgebra ℤ Γ) K'` (named `h2`)

Definitions of the project in these statements: [`PLZ4.TwoFree`](VERIFY-DEFINITIONS.md#def-plz4-twofree).

### 7.10, proposition

Heading in `CORRESPONDENCE.md`: Proposition 7.10

**Printed text.**

> Let $m\ge2$, let $H$ be closed with $s\ge3$, and let $K_Y=H_{s-1}(Y_E;\Z)$. If the $\Z\Gamma$-module $K_Y$ has a direct summand isomorphic to $(\Z\Gamma)^2$, then the condition of Lemma 7.2 holds for $H$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.HighStages.high_stage`, file `MilnorFibres/ShortProofs/HighStages.lean`

```lean
theorem MilnorFibres.HighStages.high_stage {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hA : Fr1G3.IsFull A) (hI : F16.IsIrreducible M) (hm : 2 ≤ m) (hL : Fr1G3.IsVC L)
  {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f] (hf : N3RATL.PolF (m * χ.order + 2) f)
  (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) {H : Subgroup (Fr1G3.GD χ m)} (cl : Fr1G3.Closed E H)
  (hs : 3 ≤ Fr1G3.dm E H) (h2 : PLZ4.TwoFree (MonoidAlgebra ℤ (N3REC.Nq H)) (PLUNI.KY f H)) :
  Z3Stage.StP E (Fr1G3.Xc A) (N3RATL.Lv f) H
```

```text
'MilnorFibres.HighStages.high_stage' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)
  - `Fr1G3.IsFull A` (named `hA`)
  - `F16.IsIrreducible M` (named `hI`)
  - `2 ≤ m` (named `hm`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)
  - `Fr1G3.Closed E H` (named `cl`)
  - `3 ≤ Fr1G3.dm E H` (named `hs`)
  - `PLZ4.TwoFree (MonoidAlgebra ℤ (N3REC.Nq H)) (PLUNI.KY f H)` (named `h2`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`Fr1G3.dm`](VERIFY-DEFINITIONS-2.md#def-fr1g3-dm), [`PLZ4.TwoFree`](VERIFY-DEFINITIONS.md#def-plz4-twofree), [`N3REC.Nq`](VERIFY-DEFINITIONS.md#def-n3rec-nq), [`PLUNI.KY`](VERIFY-DEFINITIONS.md#def-pluni-ky), [`N3REC.Nm`](VERIFY-DEFINITIONS.md#def-n3rec-nm), [`N3LAT.instAddCommGroupKTw`](VERIFY-DEFINITIONS-2.md#def-n3lat-instaddcommgroupktw), [`Fr1G3.ds`](VERIFY-DEFINITIONS-2.md#def-fr1g3-ds), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`N3LAT.instModuleMonoidAlgebraIntKTwOfContinuousConstSMul`](VERIFY-DEFINITIONS-2.md#def-n3lat-instmodulemonoidalgebraintktwofcontinuousconstsmul), [`N3REC.instMulActionNqElemFx`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionnqelemfx), [`Z3Stage.StP`](VERIFY-DEFINITIONS.md#def-z3stage-stp), [`Fr1G3.Xc`](VERIFY-DEFINITIONS-2.md#def-fr1g3-xc), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](VERIFY-DEFINITIONS-2.md#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv).

### 7.11, proposition

Heading in `CORRESPONDENCE.md`: Proposition 7.11

**Printed text.**

> Let $m\ge2$, let $H$ be closed with $s\ge3$, and let $f$ be a good form. Suppose that there are a $\Gamma$-invariant form $F$ on $E$ of degree $D$ and a point $x\in E$ with $f(x)\ne0$ such that $\C x$ is free and $F$ has an $A_3$ point at $x$. Then the $\Z\Gamma$-module $H_{s-1}(Y_E;\Z)$ has a direct summand isomorphic to $(\Z\Gamma)^2$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.HighStages.local_summand`, file `MilnorFibres/ShortProofs/HighStages.lean`

```lean
theorem MilnorFibres.HighStages.local_summand {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hL : Fr1G3.IsVC L) {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f]
  (hf : N3RATL.PolF (m * χ.order + 2) f) (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) {H : Subgroup (Fr1G3.GD χ m)}
  (cl : Fr1G3.Closed E H) {F : ↥(N3RATL.EH E H) → ℂ} (iF : ∀ (g : N3REC.Nq H) (p : ↥(N3RATL.EH E H)), F (g • p) = F p)
  (hF : N3RATL.PolF (m * χ.order + 2) F) {x : ↥(N3RATL.EH E H)} (hx : f ↑x ≠ 0)
  (free : ∀ (g : N3REC.Nq H) (c : ℂ), g • x = c • x → ∃ (c' : ℂ), ∀ (p : ↥(N3RATL.EH E H)), g • p = c' • p)
  (T : Submodule ℂ ↥(N3RATL.EH E H)) (hT : IsCompl (ℂ ∙ x) T) (hA3 : MilnorFibres.SingularPoints.A3Point T F x) :
  PLZ4.TwoFree (MonoidAlgebra ℤ (N3REC.Nq H)) (PLUNI.KY f H)
```

```text
'MilnorFibres.HighStages.local_summand' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)
  - `Fr1G3.Closed E H` (named `cl`)
  - `∀ (g : N3REC.Nq H) (p : ↥(N3RATL.EH E H)), F (g • p) = F p` (named `iF`)
  - `N3RATL.PolF (m * χ.order + 2) F` (named `hF`)
  - `f ↑x ≠ 0` (named `hx`)
  - `∀ (g : N3REC.Nq H) (c : ℂ), g • x = c • x → ∃ (c' : ℂ), ∀ (p : ↥(N3RATL.EH E H)), g • p = c' • p` (named `free`)
  - `IsCompl (ℂ ∙ x) T` (named `hT`)
  - `MilnorFibres.SingularPoints.A3Point T F x` (named `hA3`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`Fr1G3.Closed`](VERIFY-DEFINITIONS-2.md#def-fr1g3-closed), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`N3REC.Nq`](VERIFY-DEFINITIONS.md#def-n3rec-nq), [`N3REC.Nm`](VERIFY-DEFINITIONS.md#def-n3rec-nm), [`N3RATL.ehDist`](VERIFY-DEFINITIONS.md#def-n3ratl-ehdist), [`MilnorFibres.SingularPoints.A3Point`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-singularpoints-a3point), [`PLZ4.TwoFree`](VERIFY-DEFINITIONS.md#def-plz4-twofree), [`PLUNI.KY`](VERIFY-DEFINITIONS.md#def-pluni-ky), [`N3LAT.instAddCommGroupKTw`](VERIFY-DEFINITIONS-2.md#def-n3lat-instaddcommgroupktw), [`Fr1G3.ds`](VERIFY-DEFINITIONS-2.md#def-fr1g3-ds), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`N3LAT.instModuleMonoidAlgebraIntKTwOfContinuousConstSMul`](VERIFY-DEFINITIONS-2.md#def-n3lat-instmodulemonoidalgebraintktwofcontinuousconstsmul), [`N3REC.instMulActionNqElemFx`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionnqelemfx).

### 7.12, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.12

**Printed text.**

> Let $k=s-1\ge2$, $x\in E\setminus\{0\}$, and let $u_1,\dots,u_k$ be homogeneous polynomials on $E$ of positive degrees that are $0$ at $x$ and whose differentials at $x$ are linearly independent. Let $a,b,c,c_i$ be homogeneous polynomials on $E$ that are not $0$ at $x$. If one of the polynomials
> \begin{align}
> &a\,u_1^2+b\,u_1u_2^2+\textstyle\sum_{i\ge3}c_iu_i^2,\\
> &a\,u_1u_2+b\,u_1u_3^2+c\,u_2u_3^2+\textstyle\sum_{i\ge4}c_iu_i^2\qquad(k\ge3)
> \end{align}
> is homogeneous, then it has an $A_3$ point at $x$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.SingularPoints.make_a3`, file `MilnorFibres/ShortProofs/SingularPoints.lean`

```lean
theorem MilnorFibres.SingularPoints.make_a3 {k : ℕ} (hk : 2 ≤ k) {x : Fin (k + 1) → ℂ} (hx : x ≠ 0)
  (u : Fin k → MvPolynomial (Fin (k + 1)) ℂ) (e : Fin k → ℕ) (hu : ∀ (i : Fin k), (u i).IsHomogeneous (e i))
  (hu0 : ∀ (i : Fin k), (MvPolynomial.eval x) (u i) = 0)
  (hli : LinearIndependent ℂ fun (i : Fin k) ↦ fderiv ℂ (fun (y : Fin (k + 1) → ℂ) ↦ (MvPolynomial.eval y) (u i)) x)
  (a b c : MvPolynomial (Fin (k + 1)) ℂ) (d : Fin k → MvPolynomial (Fin (k + 1)) ℂ) (ha : (MvPolynomial.eval x) a ≠ 0)
  (hb : (MvPolynomial.eval x) b ≠ 0) (hc : (MvPolynomial.eval x) c ≠ 0)
  (hd : ∀ (i : Fin k), (MvPolynomial.eval x) (d i) ≠ 0) (T : Submodule ℂ (Fin (k + 1) → ℂ)) (hT : IsCompl (ℂ ∙ x) T) :
  MilnorFibres.SingularPoints.A3Point T
      (fun (y : Fin (k + 1) → ℂ) ↦
        (MvPolynomial.eval y)
          (a *
                u
                    ⟨0,
                      Decidable.byContradiction fun (a : ¬0 < k) ↦
                        MilnorFibres.SingularPoints.make_a3._proof_1 hk a⟩ ^
                  2 +
              b *
                  u
                    ⟨0,
                      Decidable.byContradiction fun (a : ¬0 < k) ↦
                        MilnorFibres.SingularPoints.make_a3._proof_1 hk a⟩ *
                u
                    ⟨1,
                      Decidable.byContradiction fun (a : ¬1 < k) ↦
                        MilnorFibres.SingularPoints.make_a3._proof_2 hk a⟩ ^
                  2 +
            ∑ i : Fin k with 2 ≤ ↑i, d i * u i ^ 2))
      x ∧
    ∀ (h3 : 3 ≤ k),
      MilnorFibres.SingularPoints.A3Point T
        (fun (y : Fin (k + 1) → ℂ) ↦
          (MvPolynomial.eval y)
            (a *
                      u
                        ⟨0,
                          Decidable.byContradiction fun (a : ¬0 < k) ↦
                            MilnorFibres.SingularPoints.make_a3._proof_3 h3 a⟩ *
                    u
                      ⟨1,
                        Decidable.byContradiction fun (a : ¬1 < k) ↦
                          MilnorFibres.SingularPoints.make_a3._proof_4 h3 a⟩ +
                  b *
                      u
                        ⟨0,
                          Decidable.byContradiction fun (a : ¬0 < k) ↦
                            MilnorFibres.SingularPoints.make_a3._proof_3 h3 a⟩ *
                    u
                        ⟨2,
                          Decidable.byContradiction fun (a : ¬2 < k) ↦
                            MilnorFibres.SingularPoints.make_a3._proof_5 h3 a⟩ ^
                      2 +
                c *
                    u
                      ⟨1,
                        Decidable.byContradiction fun (a : ¬1 < k) ↦
                          MilnorFibres.SingularPoints.make_a3._proof_4 h3 a⟩ *
                  u
                      ⟨2,
                        Decidable.byContradiction fun (a : ¬2 < k) ↦
                          MilnorFibres.SingularPoints.make_a3._proof_5 h3 a⟩ ^
                    2 +
              ∑ i : Fin k with 3 ≤ ↑i, d i * u i ^ 2))
        x
```

```text
'MilnorFibres.SingularPoints.make_a3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ k` (named `hk`)
  - `x ≠ 0` (named `hx`)
  - `∀ (i : Fin k), (u i).IsHomogeneous (e i)` (named `hu`)
  - `∀ (i : Fin k), (MvPolynomial.eval x) (u i) = 0` (named `hu0`)
  - `LinearIndependent ℂ fun (i : Fin k) ↦ fderiv ℂ (fun (y : Fin (k + 1) → ℂ) ↦ (MvPolynomial.eval y) (u i)) x` (named `hli`)
  - `(MvPolynomial.eval x) a ≠ 0` (named `ha`)
  - `(MvPolynomial.eval x) b ≠ 0` (named `hb`)
  - `(MvPolynomial.eval x) c ≠ 0` (named `hc`)
  - `∀ (i : Fin k), (MvPolynomial.eval x) (d i) ≠ 0` (named `hd`)
  - `IsCompl (ℂ ∙ x) T` (named `hT`)

Definitions of the project in these statements: [`MilnorFibres.SingularPoints.A3Point`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-singularpoints-a3point).

### 7.13, proposition

Heading in `CORRESPONDENCE.md`: Proposition 7.13

**Printed text.**

> Let $m\ge3$ be odd, let $H\le G$ with $s\ge3$, suppose that $E$ is not real, and let $e$ be the order of the image of $H$ in $\mu_D$. Then $e\ge3$, $\mathcal I$ has at least three elements, $e$ divides $g$, and $d_1$ is $g$ or $2g$. If $d_1=2g$, then
> \begin{enumerate}
> \item $g=e$ is odd and divides $m-1$, or
> \item $n=8$, $h=30$ and $g=e=4$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Degrees.degrees`, file `MilnorFibres/ShortProofs/Degrees.lean`

```lean
theorem MilnorFibres.Degrees.degrees {n : ℕ} {ι W : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Group W] [Finite W]
  {M : CoxeterMatrix ι} (cs : CoxeterSystem M W) {Φ : Set (NCL.EV n)} {a : ι → NCL.EV n} (hG : SETCMP.IsGram M a)
  (h : FOLDU.IsRootSystem Φ) (hs : FOLDU.IsSimpleSystem Φ a) (hI : FOLDU.Irred (FOLDU.reflGroup Φ)) {k : ℕ}
  (hk : FOLDU.IsCoxeterNumber a k) {m : ℕ} (hm : 3 ≤ m) (hmo : Odd m) {H : Subgroup ((NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) × ℂˣ)}
  (hH : ∀ q ∈ H, q.1 ∈ FOLDU.reflGroup Φ ∧ q.2 ^ (m * k + 2) = 1)
  (hs3 : 3 ≤ Module.finrank ℂ ↥(MilnorFibres.Degrees.FE H))
  (hr : ¬∀ x ∈ MilnorFibres.Degrees.FE H, MilnorFibres.Degrees.cj x ∈ MilnorFibres.Degrees.FE H)
  {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : NCL.BasicInv (FOLDU.reflGroup Φ) p d)
  {I : Finset (Fin n)} (hI' : ∀ (i : Fin n), i ∈ I ↔ ∃ x ∈ MilnorFibres.Degrees.FE H, (MvPolynomial.eval x) (p i) ≠ 0)
  {d1 : ℕ} (hd1 : IsLeast (d '' ↑I) d1) :
  3 ≤ MilnorFibres.Degrees.eo H ∧
    3 ≤ I.card ∧
      MilnorFibres.Degrees.eo H ∣ I.gcd d ∧
        (d1 = I.gcd d ∨ d1 = 2 * I.gcd d) ∧
          (d1 = 2 * I.gcd d →
            I.gcd d = MilnorFibres.Degrees.eo H ∧ Odd (I.gcd d) ∧ I.gcd d ∣ m - 1 ∨
              n = 8 ∧ k = 30 ∧ I.gcd d = 4 ∧ MilnorFibres.Degrees.eo H = 4)
```

```text
'MilnorFibres.Degrees.degrees' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Nonempty ι` (instance)
  - `Finite W` (instance)
  - `SETCMP.IsGram M a` (named `hG`)
  - `FOLDU.IsRootSystem Φ` (named `h`)
  - `FOLDU.IsSimpleSystem Φ a` (named `hs`)
  - `FOLDU.Irred (FOLDU.reflGroup Φ)` (named `hI`)
  - `FOLDU.IsCoxeterNumber a k` (named `hk`)
  - `3 ≤ m` (named `hm`)
  - `Odd m` (named `hmo`)
  - `∀ q ∈ H, q.1 ∈ FOLDU.reflGroup Φ ∧ q.2 ^ (m * k + 2) = 1` (named `hH`)
  - `3 ≤ Module.finrank ℂ ↥(MilnorFibres.Degrees.FE H)` (named `hs3`)
  - `¬∀ x ∈ MilnorFibres.Degrees.FE H, MilnorFibres.Degrees.cj x ∈ MilnorFibres.Degrees.FE H` (named `hr`)
  - `NCL.BasicInv (FOLDU.reflGroup Φ) p d` (named `hp`)
  - `∀ (i : Fin n), i ∈ I ↔ ∃ x ∈ MilnorFibres.Degrees.FE H, (MvPolynomial.eval x) (p i) ≠ 0` (named `hI'`)
  - `IsLeast (d '' ↑I) d1` (named `hd1`)

Definitions of the project in these statements: [`NCL.EV`](VERIFY.md#def-ncl-ev), [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`FOLDU.IsRootSystem`](VERIFY.md#def-foldu-isrootsystem), [`FOLDU.IsSimpleSystem`](VERIFY.md#def-foldu-issimplesystem), [`FOLDU.Irred`](VERIFY.md#def-foldu-irred), [`FOLDU.reflGroup`](VERIFY.md#def-foldu-reflgroup), [`FOLDU.IsCoxeterNumber`](VERIFY-DEFINITIONS.md#def-foldu-iscoxeternumber), [`MilnorFibres.Degrees.FE`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-degrees-fe), [`MilnorFibres.Degrees.cj`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-degrees-cj), [`NCL.BasicInv`](VERIFY-DEFINITIONS.md#def-ncl-basicinv), [`MilnorFibres.Degrees.eo`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-degrees-eo).

### 7.14, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.14

**Printed text.**

> Let $s\ge3$, and let $P$ be a form on $E$ of degree at least $2$ whose only critical point is $0$. Then $P$ is irreducible.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.InvariantForms.irreducible_form`, file `MilnorFibres/ShortProofs/InvariantForms.lean`

```lean
theorem MilnorFibres.InvariantForms.irreducible_form {s n : ℕ} (hs : 3 ≤ s) (hn : 2 ≤ n) {P : MvPolynomial (Fin s) ℂ}
  (hP : P.IsHomogeneous n)
  (hc : ∀ (y : Fin s → ℂ), (∀ (i : Fin s), (MvPolynomial.eval y) ((MvPolynomial.pderiv i) P) = 0) → y = 0) :
  Irreducible P
```

```text
'MilnorFibres.InvariantForms.irreducible_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `3 ≤ s` (named `hs`)
  - `2 ≤ n` (named `hn`)
  - `P.IsHomogeneous n` (named `hP`)
  - `∀ (y : Fin s → ℂ), (∀ (i : Fin s), (MvPolynomial.eval y) ((MvPolynomial.pderiv i) P) = 0) → y = 0` (named `hc`)

### Section 7.5, text of the section: the common zero of the basic invariants

Heading in `CORRESPONDENCE.md`: Section 7.5: the basic invariants

**Printed text.**

> Let $p_1,\dots,p_n$ be basic invariants of $W$, that is, homogeneous generators of the algebra of the $W$-invariant polynomials, with the degrees $d_1,\dots,d_n$. We have $d_i\le h$. The only common zero of the $p_i$ is $0$, because each linear form $\lambda$ is a zero of the monic polynomial $\prod_{w\in W}(X-\lambda\circ w)$, whose other coefficients are invariants of positive degree.

**Status:** proved. **Assumptions:** none.

`CRGFIB.basic_zero`, file `Library/MilnorLevels/InvariantFibres.lean`

```lean
theorem CRGFIB.basic_zero {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hfin : Finite ↥W) {f : Fin n → MvPolynomial (Fin n) ℂ}
  {d : Fin n → ℕ} (hf : ComplexParking.BasicInv W f d) (hd : ∀ (i : Fin n), 0 < d i) (x : Fin n → ℂ)
  (hx : ∀ (i : Fin n), (MvPolynomial.eval x) (f i) = 0) : x = 0
```

```text
'CRGFIB.basic_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite ↥W` (named `hfin`)
  - `ComplexParking.BasicInv W f d` (named `hf`)
  - `∀ (i : Fin n), 0 < d i` (named `hd`)
  - `∀ (i : Fin n), (MvPolynomial.eval x) (f i) = 0` (named `hx`)

Definitions of the project in these statements: [`ComplexParking.BasicInv`](VERIFY-DEFINITIONS.md#def-complexparking-basicinv).

### 7.15, proposition

Heading in `CORRESPONDENCE.md`: Proposition 7.15

**Printed text.**

> Let $m\ge3$ be odd, let $H\le G$ with $s\ge3$, and let $f$ be a good form. There are a $W$-invariant form $F$ on $\VC$ of degree $D$ and a point $x\in E$ with $f(x)\neq0$ such that each element of $N_G(H)$ that preserves the line $\C x$ is a scalar on $E$, and $F|_E$ has an $A_3$ point at $x$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.InvariantForms.invariant_form`, file `MilnorFibres/ShortProofs/InvariantForms.lean`

```lean
theorem MilnorFibres.InvariantForms.invariant_form {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 3 ≤ m)
  (hmo : Odd m) (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) (E : Submodule ℂ (B → ℂ))
  (hE : ∀ (x : B → ℂ), x ∈ E ↔ ∀ g ∈ H, g • x = x) (hs : 3 ≤ Module.finrank ℂ ↥E) {f : MvPolynomial B ℂ}
  (hf : MILROT.IsGood cs (m * χ.order + 2) f) :
  ∃ (F : MvPolynomial B ℂ),
    F.IsHomogeneous (m * χ.order + 2) ∧
      (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) F = (MvPolynomial.eval z) F) ∧
        ∃ (x : ↥E),
          (MvPolynomial.eval ↑x) f ≠ 0 ∧
            (∀ g ∈ Subgroup.normalizer ↑H, (∃ (c : ℂ), g • ↑x = c • ↑x) → ∃ (c' : ℂ), ∀ y ∈ E, g • y = c' • y) ∧
              ∀ (T : Submodule ℂ ↥E),
                IsCompl (ℂ ∙ x) T → MilnorFibres.SingularPoints.A3Point T (fun (y : ↥E) ↦ (MvPolynomial.eval ↑y) F) x
```

```text
'MilnorFibres.InvariantForms.invariant_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `3 ≤ m` (named `hm`)
  - `Odd m` (named `hmo`)
  - `∀ (x : B → ℂ), x ∈ E ↔ ∀ g ∈ H, g • x = x` (named `hE`)
  - `3 ≤ Module.finrank ℂ ↥E` (named `hs`)
  - `MILROT.IsGood cs (m * χ.order + 2) f` (named `hf`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.SingularPoints.A3Point`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-singularpoints-a3point).

### 7.16, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.16

**Printed text.**

> Let $n\ge6$, and suppose that the orders $m_{ij}$ of the products $s_is_j$ are at most $3$. Let $R$ be the set of all roots, with $\ip bb=2$. Then one of the following holds.
> \begin{enumerate}
> \item $V$ is spanned by a finite $W$-stable set $Y$ of vectors of the same length such that $\ip y{y'}$ has the same value for all $y\ne y'$ in $Y$.
> \item $V$ has an orthonormal basis $f_1,\dots,f_n$ such that $R=\{\pm f_i\pm f_j:i\ne j\}$, and $h=2(n-1)$.
> \item $(10-n)h=6(n+2)$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RootSets.rootset`, file `MilnorFibres/ShortProofs/RootSets.lean`

```lean
theorem MilnorFibres.RootSets.rootset {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Φ : Set E} {W : Type} [Group W] [Finite W] {M : CoxeterMatrix ι} (cs : CoxeterSystem M W)
  {a : ι → E} (hG : SETCMP.IsGram M a) (h : FOLDU.IsRootSystem Φ) (hs : FOLDU.IsSimpleSystem Φ a)
  (hI : FOLDU.Irred (FOLDU.reflGroup Φ)) (hn : 6 ≤ Module.finrank ℝ E)
  (h3 : ∀ (i j : ι), orderOf (FOLDU.refl (a i) * FOLDU.refl (a j)) ≤ 3) {k : ℕ} (hk : FOLDU.IsCoxeterNumber a k) :
  (∃ (Y : Set E),
      Y.Finite ∧
        Submodule.span ℝ Y = ⊤ ∧
          (∀ g ∈ FOLDU.reflGroup Φ, ∀ y ∈ Y, g y ∈ Y) ∧
            (∃ (r : ℝ), ∀ y ∈ Y, ‖y‖ = r) ∧ ∃ (c : ℝ), ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → inner ℝ y y' = c) ∨
    (∃ (f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
        (∀ (r : E),
            r ∈ Φ ↔
              ∃ (i : Fin (Module.finrank ℝ E)) (j : Fin (Module.finrank ℝ E)),
                i ≠ j ∧ (r = f i + f j ∨ r = f i - f j ∨ r = -f i + f j ∨ r = -f i - f j)) ∧
          ↑k = 2 * (↑(Module.finrank ℝ E) - 1)) ∨
      (10 - ↑(Module.finrank ℝ E)) * ↑k = 6 * (↑(Module.finrank ℝ E) + 2)
```

```text
'MilnorFibres.RootSets.rootset' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Finite W` (instance)
  - `SETCMP.IsGram M a` (named `hG`)
  - `FOLDU.IsRootSystem Φ` (named `h`)
  - `FOLDU.IsSimpleSystem Φ a` (named `hs`)
  - `FOLDU.Irred (FOLDU.reflGroup Φ)` (named `hI`)
  - `6 ≤ Module.finrank ℝ E` (named `hn`)
  - `∀ (i j : ι), orderOf (FOLDU.refl (a i) * FOLDU.refl (a j)) ≤ 3` (named `h3`)
  - `FOLDU.IsCoxeterNumber a k` (named `hk`)

Definitions of the project in these statements: [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`FOLDU.IsRootSystem`](VERIFY.md#def-foldu-isrootsystem), [`FOLDU.IsSimpleSystem`](VERIFY.md#def-foldu-issimplesystem), [`FOLDU.Irred`](VERIFY.md#def-foldu-irred), [`FOLDU.reflGroup`](VERIFY.md#def-foldu-reflgroup), [`FOLDU.refl`](VERIFY.md#def-foldu-refl), [`FOLDU.IsCoxeterNumber`](VERIFY-DEFINITIONS.md#def-foldu-iscoxeternumber).

### 7.17, lemma

Heading in `CORRESPONDENCE.md`: Lemma 7.17

**Printed text.**

> Let $n\ge6$. Then all $m_{ij}\le3$, or $V$ has an orthonormal basis $f_1,\dots,f_n$ such that $\{\pm f_1,\dots,\pm f_n\}$ is stable under $W$, and $-1\in W$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Diagrams.fourcases`, file `MilnorFibres/ShortProofs/Diagrams.lean`

```lean
theorem MilnorFibres.Diagrams.fourcases {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Φ : Set E} {a : ι → E} (h : FOLDU.IsRootSystem Φ)
  (hs : FOLDU.IsSimpleSystem Φ a) (hI : FOLDU.Irred (FOLDU.reflGroup Φ)) (hn : 6 ≤ Module.finrank ℝ E) :
  (∀ (i j : ι), orderOf (FOLDU.refl (a i) * FOLDU.refl (a j)) ≤ 3) ∨
    ∃ (f : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E),
      (∀ g ∈ FOLDU.reflGroup Φ,
          ∀ (i : Fin (Module.finrank ℝ E)), ∃ (j : Fin (Module.finrank ℝ E)), g (f i) = f j ∨ g (f i) = -f j) ∧
        LinearIsometryEquiv.neg ℝ ∈ FOLDU.reflGroup Φ
```

```text
'MilnorFibres.Diagrams.fourcases' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `FOLDU.IsRootSystem Φ` (named `h`)
  - `FOLDU.IsSimpleSystem Φ a` (named `hs`)
  - `FOLDU.Irred (FOLDU.reflGroup Φ)` (named `hI`)
  - `6 ≤ Module.finrank ℝ E` (named `hn`)

Definitions of the project in these statements: [`FOLDU.IsRootSystem`](VERIFY.md#def-foldu-isrootsystem), [`FOLDU.IsSimpleSystem`](VERIFY.md#def-foldu-issimplesystem), [`FOLDU.Irred`](VERIFY.md#def-foldu-irred), [`FOLDU.reflGroup`](VERIFY.md#def-foldu-reflgroup), [`FOLDU.refl`](VERIFY.md#def-foldu-refl).

### 8.1 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 8.1

**Printed text.**

> So for these groups and all odd $m$ there is by Theorems 4.1(1) and 5.1 a good form $P$ with $\Re P>0$ on $\Kper$, and $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$.

**Status:** proved. **Assumptions:** none; odd_formula_all is for every odd m >= 1, level_one_formula is its case m = 1, odd_formula is for odd m >= 3.

`MilnorFibres.OddFormula.odd_formula`, file `MilnorFibres/ShortProofs/OddFormula.lean`

```lean
theorem MilnorFibres.OddFormula.odd_formula (m : ℕ) :
  Odd m →
    3 ≤ m →
      (∀ (n : ℕ),
          1 ≤ n →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
              (χ : F16.Bicolouring cs), MilnorFibres.OddFormula.Formula cs χ m) ∧
        (∀ (n : ℕ),
            2 ≤ n →
              ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
                (χ : F16.Bicolouring cs), MilnorFibres.OddFormula.Formula cs χ m) ∧
          (∀ (n : ℕ),
              4 ≤ n →
                ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
                  (χ : F16.Bicolouring cs), MilnorFibres.OddFormula.Formula cs χ m) ∧
            (∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)
                (χ : F16.Bicolouring cs), MilnorFibres.OddFormula.Formula cs χ m) ∧
              ∀ (s : ℕ),
                1 ≤ s →
                  ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W)
                    (χ : F16.Bicolouring cs), MilnorFibres.OddFormula.Formula cs χ m
```

```text
'MilnorFibres.OddFormula.odd_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Odd m`
  - `3 ≤ m`

`MilnorFibres.OddFormulaAllLevels.odd_formula_all`, file `MilnorFibres/ShortProofs/OddFormulaAllLevels.lean`

```lean
theorem MilnorFibres.OddFormulaAllLevels.odd_formula_all (m : ℕ) :
  Odd m →
    (∀ (n : ℕ),
        1 ≤ n →
          ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
            (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ m) ∧
      (∀ (n : ℕ),
          2 ≤ n →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
              (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ m) ∧
        (∀ (n : ℕ),
            4 ≤ n →
              ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
                (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ m) ∧
          (∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)
              (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ m) ∧
            ∀ (s : ℕ),
              1 ≤ s →
                ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W)
                  (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ m
```

```text
'MilnorFibres.OddFormulaAllLevels.odd_formula_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Odd m`; the types in the statement

`MilnorFibres.OddFormulaAllLevels.level_one_formula`, file `MilnorFibres/ShortProofs/OddFormulaAllLevels.lean`

```lean
theorem MilnorFibres.OddFormulaAllLevels.level_one_formula :
  (∀ (n : ℕ),
      1 ≤ n →
        ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
          (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ 1) ∧
    (∀ (n : ℕ),
        2 ≤ n →
          ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
            (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ 1) ∧
      (∀ (n : ℕ),
          4 ≤ n →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
              (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ 1) ∧
        (∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)
            (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ 1) ∧
          ∀ (s : ℕ),
            1 ≤ s →
              ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W)
                (χ : F16.Bicolouring cs), MilnorFibres.OddFormulaAllLevels.Formula cs χ 1
```

```text
'MilnorFibres.OddFormulaAllLevels.level_one_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - none but the types in the statement

Two definitions of this file, as in the source; `IsPeriodMap` has the text of [`MilnorFibres.PeriodStages.IsPeriodMap`](VERIFY.md#def-milnorfibres-periodstages-isperiodmap), and `IsGHE` is [`MILROT.IsGHE`](VERIFY.md#def-milrot-isghe):

```lean
def IsPeriodMap (cs : CoxeterSystem M W) (χ : Bicolouring cs) (st : B → B) (m : ℕ) (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs) : Prop :=
    IsRl cs χ m R ∧ EXTENDM.IsHolForm cs χ st m Ψ.symm ∧ IsPR cs χ st m R Ψ.symm ∧
      (Ψ (toVC cs 0) = toVC cs 0 ∧ Ψ '' Ch cs = Ch cs ∧ (∀ (w : W) z, Ψ (w • z) = w • Ψ z) ∧ (∀ z, Ψ (cj cs z) = cj cs (Ψ z)) ∧
        (∀ z, Ψ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z)) ∧
        ∀ r : ℝ, 0 < r → ∀ z, Ψ ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • Ψ z) ∧
      (∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (∀ z ∈ C1o cs χ m A, Ψ z ∈ Reg cs) ∧
        ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ C1o cs χ m A, vc cs (Ψ z) ∈ O) ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
          (∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i) ∧
          ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → ∀ i, u (vc cs (Ψ (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1) ∧
      ∀ e : Reg cs, (∀ f ∈ R e, (f (vc cs e.1)).im = 0) → e.1 ∈ Ψ '' SETCMP.Cone1 cs χ st m

def Formula (cs : CoxeterSystem M W) (χ : Bicolouring cs) (m : ℕ) : Prop :=
  ∃! st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    (∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ) ∧
    ∀ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsPeriodMap cs χ st m R Ψ →
      ∃ K : SubMulAction (GG cs (m * χ.order + 2)) (B → ℂ), (K : Set (B → ℂ)) = vc cs '' (Ψ '' SETCMP.Cone1 cs χ st m) \ {0} ∧
        (∃ P : MvPolynomial B ℂ, IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ K, 0 < (eval z P).re) ∧
        ∀ (P : MvPolynomial B ℂ) (hP : IsGood cs (m * χ.order + 2) P), (∀ z ∈ K, 0 < (eval z P).re) →
          ∃ f : C(K, hP.Lev), (∀ x, (f x : B → ℂ) = (eval (x : B → ℂ) P) ^ (-(1 / ((m * χ.order + 2 : ℕ) : ℂ))) • (x : B → ℂ)) ∧ IsGHE (GG cs (m * χ.order + 2)) f
```

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MilnorFibres.OddFormula.Formula`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-oddformula-formula), [`TYPED.coxD`](VERIFY.md#def-typed-coxd).

### 8.3, lemma

Heading in `CORRESPONDENCE.md`: Lemma 8.3

**Printed text.**

> \begin{enumerate}
> \item Let $\mathfrak S_N$ act on $V=\{x\in\R^N:\sum x_k=0\}$, the type $A_{N-1}$. If $\delta$ is a path between two of the $x_k$ that avoids the others, moving with $x$, then $F(x)=\int_\delta P_x(t)^{m/2}\,dt$ is a flat function of level $m$.
> \item Let $W$ be of type $D_n$ with the roots $\pm e_k\pm e_l$, $n\geq2$. If $\delta$ is a path between two of the $\pm x_k$ in $\C\setminus\{0\}$ that avoids the others, or a loop in $\C\setminus\{0,\pm x_1,\dots,\pm x_n\}$ on which $g_x$ is single-valued, then $F(x)=\int_\delta g_x(p)\,dp$ is a flat function of level $m$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`MilnorFibres.FlatIntegrals.integrals_A`, file `MilnorFibres/ShortProofs/FlatIntegrals.lean`

```lean
theorem MilnorFibres.FlatIntegrals.integrals_A {N m : ℕ} (hm : 1 ≤ m) {U : Set (Fin N → ℂ)} (hU : IsOpen U)
  (hR : U ⊆ ANPOS.RegA N) {Δ G : (Fin N → ℂ) → ℝ → ℂ} (M : MilnorFibres.FlatIntegrals.Motion (PLZ1I.PA N m) ∅ U Δ G)
  (i j : Fin N) (en : ∀ x ∈ U, Δ x 0 = x i ∧ Δ x 1 = x j) :
  PLZ1I.IsFlatFn (ANPOS.IsFlA 1 m) (1 + ↑m * ↑N / 2) (fun (x : Fin N → ℂ) ↦ PLZ1.val (Δ x) (G x) 0 1) U ∧
    ∀ x ∈ U,
      ∀ (L : (Fin N → ℂ) →L[ℂ] ℂ),
        HasFDerivAt (fun (x : Fin N → ℂ) ↦ PLZ1.val (Δ x) (G x) 0 1) L x → (L fun (x : Fin N) ↦ 1) = 0
```

```text
'MilnorFibres.FlatIntegrals.integrals_A' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)
  - `IsOpen U` (named `hU`)
  - `U ⊆ ANPOS.RegA N` (named `hR`)
  - `MilnorFibres.FlatIntegrals.Motion (PLZ1I.PA N m) ∅ U Δ G` (named `M`)
  - `∀ x ∈ U, Δ x 0 = x i ∧ Δ x 1 = x j` (named `en`)

`MilnorFibres.FlatIntegrals.integrals_D`, file `MilnorFibres/ShortProofs/FlatIntegrals.lean`

```lean
theorem MilnorFibres.FlatIntegrals.integrals_D {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
  (hR : U ⊆ DNPOS.RegS n) {Δ G : (Fin n → ℂ) → ℝ → ℂ} (M : MilnorFibres.FlatIntegrals.Motion (PLZ1.phi m) {0} U Δ G)
  (i j : Fin n) (σ ρ : Bool) (en : ∀ x ∈ U, Δ x 0 = PLZ1I.sg σ * x i ∧ Δ x 1 = PLZ1I.sg ρ * x j) :
  PLZ1I.IsFlatFn (DNPOS.IsFl 1 m) (1 + ↑m * (↑n - 1)) (fun (x : Fin n → ℂ) ↦ PLZ1.val (Δ x) (G x) 0 1) U
```

```text
'MilnorFibres.FlatIntegrals.integrals_D' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n` (named `hn`)
  - `1 ≤ m` (named `hm`)
  - `IsOpen U` (named `hU`)
  - `U ⊆ DNPOS.RegS n` (named `hR`)
  - `MilnorFibres.FlatIntegrals.Motion (PLZ1.phi m) {0} U Δ G` (named `M`)
  - `∀ x ∈ U, Δ x 0 = PLZ1I.sg σ * x i ∧ Δ x 1 = PLZ1I.sg ρ * x j` (named `en`)

`MilnorFibres.FlatIntegrals.integrals_loop`, file `MilnorFibres/ShortProofs/FlatIntegrals.lean`

```lean
theorem MilnorFibres.FlatIntegrals.integrals_loop {n m : ℕ} (hn : 2 ≤ n) {U : Set (Fin n → ℂ)} (hU : IsOpen U)
  (hR : U ⊆ DNPOS.RegS n) {Δ G : (Fin n → ℂ) → ℝ → ℂ} (M : MilnorFibres.FlatIntegrals.Motion (PLZ1.phi m) {0} U Δ G)
  (en : ∀ x ∈ U, Δ x 0 = Δ x 1 ∧ G x 0 = G x 1)
  (av : ∀ x ∈ U, ∀ s ∈ Set.Icc 0 1, ∀ (k : Fin n), Δ x s ≠ x k ∧ Δ x s ≠ -x k) :
  PLZ1I.IsFlatFn (DNPOS.IsFl 1 m) (1 + ↑m * (↑n - 1)) (fun (x : Fin n → ℂ) ↦ PLZ1.val (Δ x) (G x) 0 1) U
```

```text
'MilnorFibres.FlatIntegrals.integrals_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n` (named `hn`)
  - `IsOpen U` (named `hU`)
  - `U ⊆ DNPOS.RegS n` (named `hR`)
  - `MilnorFibres.FlatIntegrals.Motion (PLZ1.phi m) {0} U Δ G` (named `M`)
  - `∀ x ∈ U, Δ x 0 = Δ x 1 ∧ G x 0 = G x 1` (named `en`)
  - `∀ x ∈ U, ∀ s ∈ Set.Icc 0 1, ∀ (k : Fin n), Δ x s ≠ x k ∧ Δ x s ≠ -x k` (named `av`)

Definitions of the project in these statements: [`ANPOS.RegA`](VERIFY-DEFINITIONS.md#def-anpos-rega), [`MilnorFibres.FlatIntegrals.Motion`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-flatintegrals-motion), [`PLZ1I.PA`](VERIFY-DEFINITIONS.md#def-plz1i-pa), [`PLZ1I.IsFlatFn`](VERIFY-DEFINITIONS.md#def-plz1i-isflatfn), [`ANPOS.IsFlA`](VERIFY-DEFINITIONS.md#def-anpos-isfla), [`PLZ1.val`](VERIFY-DEFINITIONS.md#def-plz1-val), [`DNPOS.RegS`](VERIFY-DEFINITIONS.md#def-dnpos-regs), [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1I.sg`](VERIFY-DEFINITIONS.md#def-plz1i-sg), [`DNPOS.IsFl`](VERIFY-DEFINITIONS.md#def-dnpos-isfl).

### 8.4, definition

Heading in `CORRESPONDENCE.md`: Definition 8.4

**Printed text.**

> Let $\Pi_{n,m}$ be the set of the $x\in\C^n$ such that $\int_\delta g_x\,dp$ is real for every path $\delta$ between two zeros of $\phi_x$, equal or not, that has no zero in its interior and avoids the pole $0$ if there is one.

**Status:** definition. **Assumptions:** none.

`PLZ1.PiSet`, file `Library/MilnorSteps/PowEqZeroIffOfPos.lean`

```lean
def PLZ1.PiSet : (n : ℕ) → ℕ → Set (Fin n → ℂ) :=
fun (n m : ℕ) ↦
  {x : Fin n → ℂ |
    ∀ (δ g : ℝ → ℂ) (s t : ℝ),
      PLZ1.IsPath (PLZ1.phi m x) (PLZ1.pole x) δ g s t →
        PLZ1.phi m x (δ s) = 0 → PLZ1.phi m x (δ t) = 0 → (PLZ1.val δ g s t).im = 0}
```

```text
'PLZ1.PiSet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Section 8.1, text of the section: (8.1), positive scaling and signed permutations

Heading in `CORRESPONDENCE.md`: Section 8.1: the symmetries of the set of Definition 8.4

**Printed text.**

> By the substitution $p\mapsto rp$,
> \[\tag{8.1}
> \int g_{rx}(p)\,dp=r^{\kappa}\int g_x(p)\,dp,\qquad\kappa=m(n-1)+1,
> \]
> over corresponding paths, for $r\in\C^*$. In particular $\Pi_{n,m}$ is stable under positive scaling, and it is stable under all signed permutations of the coordinates.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.PiSymmetry.scale`, file `MilnorFibres/ShortProofs/PiSymmetry.lean`

```lean
theorem MilnorFibres.PiSymmetry.scale {n m : ℕ} (hn : 1 ≤ n) {r : ℂ} (hr : r ≠ 0) {x : Fin n → ℂ} {δ g : ℝ → ℂ} {s t : ℝ}
  (h : PLZ1.IsPath (PLZ1.phi m x) (PLZ1.pole x) δ g s t) :
  PLZ1.IsPath (PLZ1.phi m (r • x)) (PLZ1.pole (r • x)) (fun (τ : ℝ) ↦ r * δ τ) (fun (τ : ℝ) ↦ r ^ (m * (n - 1)) * g τ)
      s t ∧
    (∀ (τ : ℝ), PLZ1.phi m (r • x) (r * δ τ) = 0 ↔ PLZ1.phi m x (δ τ) = 0) ∧
      PLZ1.val (fun (τ : ℝ) ↦ r * δ τ) (fun (τ : ℝ) ↦ r ^ (m * (n - 1)) * g τ) s t =
        r ^ (m * (n - 1) + 1) * PLZ1.val δ g s t
```

```text
'MilnorFibres.PiSymmetry.scale' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)
  - `r ≠ 0` (named `hr`)
  - `PLZ1.IsPath (PLZ1.phi m x) (PLZ1.pole x) δ g s t` (named `h`)

`MilnorFibres.PiSymmetry.pi_scale`, file `MilnorFibres/ShortProofs/PiSymmetry.lean`

```lean
theorem MilnorFibres.PiSymmetry.pi_scale {n m : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (x : Fin n → ℂ) :
  r • x ∈ PLZ1.PiSet n m ↔ x ∈ PLZ1.PiSet n m
```

```text
'MilnorFibres.PiSymmetry.pi_scale' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)
  - `0 < r` (named `hr`)

`MilnorFibres.PiSymmetry.pi_signed`, file `MilnorFibres/ShortProofs/PiSymmetry.lean`

```lean
theorem MilnorFibres.PiSymmetry.pi_signed {n m : ℕ} (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ)
  (hs : ∀ (k : Fin n), s k = 1 ∨ s k = -1) (x : Fin n → ℂ) :
  (fun (k : Fin n) ↦ s k * x (τ k)) ∈ PLZ1.PiSet n m ↔ x ∈ PLZ1.PiSet n m
```

```text
'MilnorFibres.PiSymmetry.pi_signed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `∀ (k : Fin n), s k = 1 ∨ s k = -1` (named `hs`)

Definitions of the project in these statements: [`PLZ1.IsPath`](VERIFY-DEFINITIONS.md#def-plz1-ispath), [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1.pole`](VERIFY-DEFINITIONS.md#def-plz1-pole), [`PLZ1.val`](VERIFY-DEFINITIONS.md#def-plz1-val), [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset).

### 8.5, lemma

Heading in `CORRESPONDENCE.md`: Lemma 8.5

**Printed text.**

> $\Pi_{n,m}$ is closed in $\C^n$.

**Status:** proved. **Assumptions:** none.

`PLZ1.PiSet_isClosed`, file `Library/MilnorSteps/MemPiSetOfPiA.lean`

```lean
theorem PLZ1.PiSet_isClosed (n m : ℕ) (hm : 1 ≤ m) : IsClosed (PLZ1.PiSet n m)
```

```text
'PLZ1.PiSet_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ m` (named `hm`)

Definitions of the project in these statements: [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset).

### 8.6, lemma

Heading in `CORRESPONDENCE.md`: Lemma 8.6

**Printed text.**

> Let $m\ge1$ be odd.
> \begin{enumerate}
> \item For $W$ of type $D_n$, $n\ge4$, there is $\tau\in\C^*$, which depends only on $n$, $m$ and the colouring, with $\tau\,\Sig(W)\subset\Pi_{n,m}$.
> \item For $W$ of type $A_{N-1}$, $N\ge2$, there is $c\in\{1,\ii\}$, which depends only on the colouring, such that for $x\in\Sig(W)$ the number $c^{-1}\int_\delta P_x(t)^{m/2}dt$ is real for all paths $\delta$ between two of the $x_k$, equal or not, that have none of the $x_k$ in their interior.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`PLZ1S.per_sig`, file `Library/MilnorSteps/OddPositiveSigma.lean`

```lean
theorem PLZ1S.per_sig : PLZ1S.UNIT_PERSIG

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

```text
'PLZ1S.per_sig' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`PLZ1.per`, file `Library/MilnorSteps/PeriodBounds.lean`

```lean
theorem PLZ1.per : PLZ1.UNIT_PER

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

```text
'PLZ1.per' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.PeriodExistence.phases_exist`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

```lean
theorem MilnorFibres.PeriodExistence.phases_exist :
  (∀ (n : ℕ) [inst : Fact (4 ≤ n)] (m : ℕ),
      3 ≤ m →
        Odd m →
          ∀ (χ₀ : Fin n → Bool),
            THMRED.IsCol (fun (i j : Fin n) ↦ ↑(CartanMatrix.D n i j)) χ₀ →
              ∃ (τ : ℂ),
                τ ≠ 0 ∧
                  ∀ (W : Type) [inst_1 : Group W] [inst_2 : Finite W] (M : CoxeterMatrix (Fin n))
                    (cs : CoxeterSystem M W),
                    F16.IsIrreducible M →
                      SETCMP.IsGram M (DNPOS.dv n) →
                        ∀ (χ : F16.Bicolouring cs),
                          χ.colour = χ₀ →
                            ∃ (R : ↑(CLCHART.Reg cs) → Set ((Fin n → ℂ) → ℂ)),
                              Z3Flat.IsRl cs χ m R ∧
                                (∀ (R' : ↑(CLCHART.Reg cs) → Set ((Fin n → ℂ) → ℂ)), Z3Flat.IsRl cs χ m R' → R' = R) ∧
                                  ∀ x ∈ Z3Flat.Sig cs χ m R,
                                    (fun (k : Fin n) ↦ τ * DNPOS.toC n ((SETCMP.TC (DNPOS.dv n)) x) k) ∈
                                      PLZ1.PiSet n m) ∧
    ∀ (r : ℕ),
      1 ≤ r →
        ∀ (χ₀ : Fin r → Bool),
          THMRED.IsCol (fun (i j : Fin r) ↦ ↑(CartanMatrix.A r i j)) χ₀ →
            ∃ (c : ℂ),
              (c = 1 ∨ c = Complex.I) ∧
                ∀ (m : ℕ),
                  3 ≤ m →
                    Odd m →
                      ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (M : CoxeterMatrix (Fin r))
                        (cs : CoxeterSystem M W),
                        F16.IsIrreducible M →
                          SETCMP.IsGram M ANPOS.aA →
                            ∀ (χ : F16.Bicolouring cs),
                              χ.colour = χ₀ →
                                ∃ (R : ↑(CLCHART.Reg cs) → Set ((Fin r → ℂ) → ℂ)),
                                  Z3Flat.IsRl cs χ m R ∧
                                    (∀ (R' : ↑(CLCHART.Reg cs) → Set ((Fin r → ℂ) → ℂ)),
                                        Z3Flat.IsRl cs χ m R' → R' = R) ∧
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

```text
'MilnorFibres.PeriodExistence.phases_exist' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.IntegralPhase.integral_phases`, file `MilnorFibres/ShortProofs/IntegralPhase.lean`

```lean
theorem MilnorFibres.IntegralPhase.integral_phases :
  (∀ (n : ℕ) [inst : Fact (4 ≤ n)] (m : ℕ),
      Odd m →
        ∀ (χ₀ : Fin n → Bool),
          THMRED.IsCol (fun (i j : Fin n) ↦ ↑(CartanMatrix.D n i j)) χ₀ →
            ∃ (τ : ℂ),
              τ ≠ 0 ∧
                ∀ (W : Type) [inst_1 : Group W] [inst_2 : Finite W] (M : CoxeterMatrix (Fin n))
                  (cs : CoxeterSystem M W),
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
        ∀ (χ₀ : Fin r → Bool),
          THMRED.IsCol (fun (i j : Fin r) ↦ ↑(CartanMatrix.A r i j)) χ₀ →
            ∃ (c : ℂ),
              (c = 1 ∨ c = Complex.I) ∧
                ∀ (m : ℕ),
                  Odd m →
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

```text
'MilnorFibres.IntegralPhase.integral_phases' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.IntegralPhase.integral_phase`, file `MilnorFibres/ShortProofs/IntegralPhase.lean`

```lean
theorem MilnorFibres.IntegralPhase.integral_phase {r : ℕ} (hr : 1 ≤ r) (χ₀ : Fin r → Bool)
  (hχ : THMRED.IsCol (fun (i j : Fin r) ↦ ↑(CartanMatrix.A r i j)) χ₀) :
  ∃ (c : ℂ),
    (c = 1 ∨ c = Complex.I) ∧
      (c = 1 ↔ χ₀ ⟨0, hr⟩ = true) ∧
        ∀ (m : ℕ),
          Odd m →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (M : CoxeterMatrix (Fin r)) (cs : CoxeterSystem M W),
              F16.IsIrreducible M →
                SETCMP.IsGram M ANPOS.aA →
                  ∀ (χ : F16.Bicolouring cs),
                    χ.colour = χ₀ →
                      ∀ (R : ↑(CLCHART.Reg cs) → Set ((Fin r → ℂ) → ℂ)),
                        Z3Flat.IsRl cs χ m R →
                          ∀ x ∈ Z3Flat.Sig cs χ m R,
                            ∀ (δ g : ℝ → ℂ) (s t : ℝ),
                              PLZ1.IsPath
                                  (fun (t : ℂ) ↦ ∏ l : Fin (r + 1), (t - (ANPOS.cA r) ((SETCMP.TC ANPOS.aA) x) l) ^ m)
                                  ∅ δ g s t →
                                (∃ (k : Fin (r + 1)), δ s = (ANPOS.cA r) ((SETCMP.TC ANPOS.aA) x) k) →
                                  (∃ (k : Fin (r + 1)), δ t = (ANPOS.cA r) ((SETCMP.TC ANPOS.aA) x) k) →
                                    (c⁻¹ * PLZ1.val δ g s t).im = 0
```

```text
'MilnorFibres.IntegralPhase.integral_phase' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ r` (named `hr`)
  - `THMRED.IsCol (fun (i j : Fin r) ↦ ↑(CartanMatrix.A r i j)) χ₀` (named `hχ`)

Definitions of the project in these statements: [`PLZ1S.UNIT_PERSIG`](VERIFY-DEFINITIONS.md#def-plz1s-unit-persig), [`PLZ1.UNIT_PER`](VERIFY-DEFINITIONS.md#def-plz1-unit-per), [`THMRED.IsCol`](VERIFY-DEFINITIONS.md#def-thmred-iscol), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`DNPOS.dv`](VERIFY-DEFINITIONS.md#def-dnpos-dv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset), [`DNPOS.toC`](VERIFY-DEFINITIONS.md#def-dnpos-toc), [`SETCMP.TC`](VERIFY.md#def-setcmp-tc), [`DNPOS.ED`](VERIFY-DEFINITIONS.md#def-dnpos-ed), [`ANPOS.UA`](VERIFY-DEFINITIONS.md#def-anpos-ua), [`ANPOS.aA`](VERIFY-DEFINITIONS.md#def-anpos-aa), [`PLZ1.IsPath`](VERIFY-DEFINITIONS.md#def-plz1-ispath), [`DNPOS.CV`](VERIFY-DEFINITIONS.md#def-dnpos-cv), [`ANPOS.cA`](VERIFY-DEFINITIONS.md#def-anpos-ca), [`PLZ1.val`](VERIFY-DEFINITIONS.md#def-plz1-val).

### Section 8.2, text of the section: the branches and the coefficients in (8.2), (8.3), the two residues and the orders of the poles

Heading in `CORRESPONDENCE.md`: Section 8.2: the coefficients at the poles

**Printed text.**

> Near $p=\infty$ and, if $a(x)=0$, near $p=0$ the function $g_x$ is single-valued up to sign. We fix the branches
>
> $$g_\infty=p^N\prod_k(1-x_k^2/p^2)^{m/2}=\sum_{k\le N}b_kp^k,\qquad g_0=\ii^{nm}\Bigl(\prod_kx_k\Bigr)^mp^{-m}\prod_k(1-p^2/x_k^2)^{m/2}=\sum_{k\ge-m}a_kp^k .\tag{8.2}$$
>
> The $b_k$ are symmetric polynomials in the $x_k^2$, and $b_k=0$ unless $k\equiv N$ modulo $2$. For $k=-m+2j$ with $0\le j\le m-1$
>
> $$a_k=\ii^{nm}\sum_{j_1+\dots+j_n=j}\ \prod_l\binom{m/2}{j_l}(-1)^{j_l}x_l^{m-2j_l},\tag{8.3}$$
>
> and $a_k=0$ for even $k$. For $k\le-1$ all exponents are at least $1$ and odd. So $a_k$ is then a polynomial that is divisible by $\prod x_l$ and invariant under $W(D_n)$. If $a(x)>0$ we put $a_k=0$ for $k\leq-1$, in agreement with (8.3).
>
> [...] $r_2=0$ if $n$ is odd. [...] If $0$ is a pole, then $m\ge3$, since for $m=1$ the number $r_1$ is $\ii^n\prod x_k\ne0$. At infinity the quadratic differential $\phi_x\,dp^2$ has a pole of order $2N+4\ge6$, and at a pole $0$ it has one of order $2m\ge6$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.AreaSteps.coefficients`, file `MilnorFibres/ShortProofs/AreaSteps.lean`

```lean
theorem MilnorFibres.AreaSteps.coefficients {n : ℕ} (m : ℕ) (hm : Odd m) (x : Fin n → ℂ) :
  (∀ (k : ℤ), ¬k ≡ ↑(m * (n - 1)) [ZMOD 2] → PLZ1.bb m x k = 0) ∧
    (∀ (k : ℤ), Even k → PLZ1.aa m x k = 0) ∧
      (∀ (j : ℕ),
          PLZ1.zc x = 0 ∨ 2 * j < m →
            PLZ1.aa m x (-↑m + 2 * ↑j) =
              Complex.I ^ (n * m) *
                ∑ l ∈ Finset.univ.piAntidiag j,
                  ∏ i : Fin n, ↑(Ring.choose (↑m / 2) (l i)) * (-1) ^ l i * x i ^ (↑m - 2 * ↑(l i))) ∧
        (Odd n → PLZ1.bb m x (-1) = 0) ∧
          (PLZ1.zc x = 0 → PLZ1.aa 1 x (-1) = Complex.I ^ n * ∏ i : Fin n, x i ∧ PLZ1.aa 1 x (-1) ≠ 0)
```

```text
'MilnorFibres.AreaSteps.coefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Odd m` (named `hm`)

`MilnorFibres.CoefficientForms.coefficient_forms`, file `MilnorFibres/ShortProofs/CoefficientForms.lean`

```lean
theorem MilnorFibres.CoefficientForms.coefficient_forms (n m : ℕ) (hm : Odd m) :
  (∀ (k : ℤ),
      ∃ (T : MvPolynomial (Fin n) ℂ),
        T.IsSymmetric ∧ ∀ (x : Fin n → ℂ), PLZ1.bb m x k = (MvPolynomial.eval fun (l : Fin n) ↦ x l ^ 2) T) ∧
    ∀ k ≤ -1,
      ∃ (P : MvPolynomial (Fin n) ℂ),
        (∀ (x : Fin n → ℂ), PLZ1.aa m x k = (MvPolynomial.eval x) P) ∧
          ∏ l : Fin n, MvPolynomial.X l ∣ P ∧
            ∀ (τ : Equiv.Perm (Fin n)) (s : Fin n → ℂ),
              (∀ (l : Fin n), s l = 1 ∨ s l = -1) →
                ∏ l : Fin n, s l = 1 →
                  ∀ (x : Fin n → ℂ), (MvPolynomial.eval fun (l : Fin n) ↦ s l * x (τ l)) P = (MvPolynomial.eval x) P
```

```text
'MilnorFibres.CoefficientForms.coefficient_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Odd m` (named `hm`)

`MilnorFibres.BranchSeries.branch_infty`, file `MilnorFibres/ShortProofs/BranchSeries.lean`

```lean
theorem MilnorFibres.BranchSeries.branch_infty {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
  IsPreconnected (MilnorFibres.BranchSeries.Uinf x) ∧
    (∃ (R : ℝ), ∀ (p : ℂ), R < ‖p‖ → p ∈ MilnorFibres.BranchSeries.Uinf x) ∧
      DifferentiableOn ℂ (MilnorFibres.BranchSeries.ginf m x) (MilnorFibres.BranchSeries.Uinf x) ∧
        (∀ p ∈ MilnorFibres.BranchSeries.Uinf x, MilnorFibres.BranchSeries.ginf m x p ^ 2 = PLZ1.phi m x p) ∧
          (∀ S ⊆ MilnorFibres.BranchSeries.Uinf x,
              IsPreconnected S →
                ∀ (g : ℂ → ℂ),
                  ContinuousOn g S →
                    (∀ p ∈ S, g p ^ 2 = PLZ1.phi m x p) →
                      Set.EqOn g (MilnorFibres.BranchSeries.ginf m x) S ∨
                        Set.EqOn g (-MilnorFibres.BranchSeries.ginf m x) S) ∧
            (∀ (k : ℤ), ↑(m * (n - 1)) < k → PLZ1.bb m x k = 0) ∧
              ∀ p ∈ MilnorFibres.BranchSeries.Uinf x,
                (Summable fun (k : ℤ) ↦ ‖PLZ1.bb m x k * p ^ k‖) ∧
                  HasSum (fun (k : ℤ) ↦ PLZ1.bb m x k * p ^ k) (MilnorFibres.BranchSeries.ginf m x p)
```

```text
'MilnorFibres.BranchSeries.branch_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)

`MilnorFibres.BranchSeries.branch_zero`, file `MilnorFibres/ShortProofs/BranchSeries.lean`

```lean
theorem MilnorFibres.BranchSeries.branch_zero {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (hx : PLZ1.zc x = 0) :
  IsPreconnected (MilnorFibres.BranchSeries.Uzero x) ∧
    (∃ r > 0, ∀ (p : ℂ), p ≠ 0 → ‖p‖ < r → p ∈ MilnorFibres.BranchSeries.Uzero x) ∧
      DifferentiableOn ℂ (MilnorFibres.BranchSeries.gzero m x) (MilnorFibres.BranchSeries.Uzero x) ∧
        (∀ p ∈ MilnorFibres.BranchSeries.Uzero x, MilnorFibres.BranchSeries.gzero m x p ^ 2 = PLZ1.phi m x p) ∧
          (∀ S ⊆ MilnorFibres.BranchSeries.Uzero x,
              IsPreconnected S →
                ∀ (g : ℂ → ℂ),
                  ContinuousOn g S →
                    (∀ p ∈ S, g p ^ 2 = PLZ1.phi m x p) →
                      Set.EqOn g (MilnorFibres.BranchSeries.gzero m x) S ∨
                        Set.EqOn g (-MilnorFibres.BranchSeries.gzero m x) S) ∧
            (∀ k < -↑m, PLZ1.aa m x k = 0) ∧
              ∀ p ∈ MilnorFibres.BranchSeries.Uzero x,
                (Summable fun (k : ℤ) ↦ ‖PLZ1.aa m x k * p ^ k‖) ∧
                  HasSum (fun (k : ℤ) ↦ PLZ1.aa m x k * p ^ k) (MilnorFibres.BranchSeries.gzero m x p)
```

```text
'MilnorFibres.BranchSeries.branch_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `PLZ1.zc x = 0` (named `hx`)

`MilnorFibres.BranchSeries.pole_orders`, file `MilnorFibres/ShortProofs/BranchSeries.lean`

```lean
theorem MilnorFibres.BranchSeries.pole_orders {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : Odd m) (x : Fin n → ℂ) :
  (MeromorphicAt (MilnorFibres.BranchSeries.qd (PLZ1.phi m x) fun (w : ℂ) ↦ w⁻¹) 0 ∧
      meromorphicOrderAt (MilnorFibres.BranchSeries.qd (PLZ1.phi m x) fun (w : ℂ) ↦ w⁻¹) 0 =
          ↑(-↑(2 * (m * (n - 1)) + 4)) ∧
        6 ≤ 2 * (m * (n - 1)) + 4) ∧
    (PLZ1.zc x = 0 →
      MeromorphicAt (MilnorFibres.BranchSeries.qd (PLZ1.phi m x) id) 0 ∧
        meromorphicOrderAt (MilnorFibres.BranchSeries.qd (PLZ1.phi m x) id) 0 = ↑(-↑(2 * m)) ∧
          (PLZ1.aa m x (-1) = 0 → 3 ≤ m ∧ 6 ≤ 2 * m))
```

```text
'MilnorFibres.BranchSeries.pole_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n` (named `hn`)
  - `Odd m` (named `hm`)

`PLZ1.ends_infty`, file `Library/MilnorSteps/TruncEval.lean`

```lean
theorem PLZ1.ends_infty {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (x : Fin n → ℂ) :
  ∃ R₀ > 0,
    ∃ (C : ℝ),
      0 ≤ C ∧
        ∃ (er : ℂ → ℂ) (er' : ℂ → ℂ),
          ∀ (p : ℂ),
            R₀ < ‖p‖ →
              HasDerivAt er (er' p) p ∧
                ‖er p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 2) ∧
                  ‖er' p‖ ≤ C * ‖p‖⁻¹ ^ (m * (n - 1) + 3) ∧
                    ContinuousAt er' p ∧
                      (∑ i ∈ Finset.range (2 * (m * (n - 1)) + 3),
                              (PowerSeries.coeff i) (DNPOS.useries m x) * p ^ (↑(m * (n - 1)) - ↑i) +
                            er' p) ^
                          2 =
                        PLZ1.phi m x p
```

```text
'PLZ1.ends_infty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)

`PLZ1.ends_zero`, file `Library/MilnorSteps/TruncEval.lean`

```lean
theorem PLZ1.ends_zero {n : ℕ} (m N : ℕ) (x : Fin n → ℂ) (hx : ∀ (k : Fin n), x k ≠ 0) :
  ∃ r₀ > 0,
    ∃ (C : ℝ),
      0 ≤ C ∧
        ∃ (er : ℂ → ℂ) (er' : ℂ → ℂ),
          ∀ (p : ℂ),
            p ≠ 0 →
              ‖p‖ < r₀ →
                HasDerivAt er (er' p) p ∧
                  ‖er p‖ ≤ C * ‖p‖ ^ (N + 2) ∧
                    ‖er' p‖ ≤ C * ‖p‖ ^ (N + 1) ∧
                      ContinuousAt er' p ∧
                        (∑ i ∈ Finset.range (m + N + 1),
                                Complex.I ^ (n * m) * (PowerSeries.coeff i) (DNPOS.vseries m x) * p ^ (-↑m + ↑i) +
                              er' p) ^
                            2 =
                          PLZ1.phi m x p
```

```text
'PLZ1.ends_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `∀ (k : Fin n), x k ≠ 0` (named `hx`)

Definitions of the project in these statements: [`PLZ1.bb`](VERIFY-DEFINITIONS.md#def-plz1-bb), [`PLZ1.aa`](VERIFY-DEFINITIONS.md#def-plz1-aa), [`PLZ1.zc`](VERIFY-DEFINITIONS.md#def-plz1-zc), [`MilnorFibres.BranchSeries.Uinf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-branchseries-uinf), [`MilnorFibres.BranchSeries.ginf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-branchseries-ginf), [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`MilnorFibres.BranchSeries.Uzero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-branchseries-uzero), [`MilnorFibres.BranchSeries.gzero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-branchseries-gzero), [`MilnorFibres.BranchSeries.qd`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-branchseries-qd), [`DNPOS.useries`](VERIFY-DEFINITIONS.md#def-dnpos-useries), [`DNPOS.vseries`](VERIFY-DEFINITIONS.md#def-dnpos-vseries).

### Section 8.2, text of the section: (8.5)

Heading in `CORRESPONDENCE.md`: Section 8.2: the residues

**Printed text.**

> Let $x\in\Pi_{n,m}\setminus\{0\}$. A path from a zero to the neighbourhood of a pole at $0$, around it, and back has the integral $\pm2\pi\ii r_1$, because $g_x$ is single-valued there. In the same way a path around a large circle gives $\pm2\pi\ii r_2$ if $n$ is even, and $r_2=0$ if $n$ is odd. So
> \[\tag{8.5}
> \pi\ii r_1(x)\ \text{ and }\ \pi\ii r_2(x)\ \text{ are real for }x\in\Pi_{n,m}.
> \]

**Status:** proved. **Assumptions:** none.

`MilnorFibres.PiSymmetry.residues_real`, file `MilnorFibres/ShortProofs/PiSymmetry.lean`

```lean
theorem MilnorFibres.PiSymmetry.residues_real {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PLZ1.PiSet n m)
  (hx0 : x ≠ 0) : (↑Real.pi * DNPOS.rho1 m 1 x).im = 0 ∧ (↑Real.pi * DNPOS.rho2 m 1 x).im = 0
```

```text
'MilnorFibres.PiSymmetry.residues_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ n` (named `hn`)
  - `1 ≤ m` (named `hm`)
  - `x ∈ PLZ1.PiSet n m` (named `hx`)
  - `x ≠ 0` (named `hx0`)

Definitions of the project in these statements: [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset), [`DNPOS.rho1`](VERIFY-DEFINITIONS-2.md#def-dnpos-rho1), [`DNPOS.rho2`](VERIFY-DEFINITIONS-2.md#def-dnpos-rho2).

### 8.7, lemma

Heading in `CORRESPONDENCE.md`: Lemma 8.7

**Printed text.**

> $A_0$ is a $W(D_n)$-invariant polynomial, homogeneous of degree $2N+2$. Let $[p^{-1}]H$ be the coefficient of $p^{-1}$ in a Laurent series $H$. If $a(x)=0$, then $A_0(x)=[p^{-1}](Bg_0)-[p^{-1}](Bg_\infty)$. If $a(x)>0$, then $A_0(x)=-[p^{-1}](Bg_\infty)$. For $m=1$ the form $A_0$ is a symmetric polynomial in the $x_k^2$.

**Status:** proved. **Assumptions:** none.

`PLZ1.lemA0`, file `Library/MilnorSteps/ResSingle.lean`

```lean
theorem PLZ1.lemA0 : PLZ1.UNIT_A0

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

```text
'PLZ1.lemA0' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n`
  - `1 ≤ m`

Definitions of the project in these statements: [`PLZ1.UNIT_A0`](VERIFY-DEFINITIONS.md#def-plz1-unit-a0).

### Section 8.2, text of the section: the function u and its zero set

Heading in `CORRESPONDENCE.md`: Section 8.2: the function u

**Printed text.**

> Fix a zero $z_0$, and for $p\in\C\setminus\mathcal P$ let $F(p)=\int_{z_0}^pg_x\,dp$. Two values of $F(p)$, for two paths or two choices of signs, differ by a sign and a real number. [...] So $u(p)=|\Im F(p)|$ is a well-defined continuous function on $\C\setminus\mathcal P$, and $u=0$ at all zeros. Outside the zeros $F$ is a local coordinate. So $\{u=0\}$ is a locally finite graph with analytic edges and with its vertices at the zeros, and $u>0$ on both sides of each edge.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.AreaSteps.height`, file `MilnorFibres/ShortProofs/AreaSteps.lean`

```lean
theorem MilnorFibres.AreaSteps.height {n m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PLZ1.PiSet n m) (hx0 : x ≠ 0) :
  (∀ (p : ℂ),
      PLZ1.phi m x p ≠ 0 →
        ∀ (v : ℂ),
          PLZ1.FromZero (PLZ1.phi m x) (PLZ1.pole x) p v →
            PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = |v.im| ∧
              ∀ (v' : ℂ),
                PLZ1.FromZero (PLZ1.phi m x) (PLZ1.pole x) p v' →
                  ∃ (s : ℝ) (r : ℝ), (s = 1 ∨ s = -1) ∧ v' = ↑s * v + ↑r) ∧
    ContinuousOn (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) (PLZ1.pole x)ᶜ ∧
      (∀ p ∉ PLZ1.pole x, PLZ1.phi m x p = 0 → PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = 0) ∧
        {p : ℂ | p ∉ PLZ1.pole x ∧ PLZ1.phi m x p = 0}.Finite ∧
          ∀ p₀ ∉ PLZ1.pole x,
            PLZ1.phi m x p₀ ≠ 0 →
              ∃ (e : OpenPartialHomeomorph ℂ ℂ) (g : ℂ → ℂ),
                p₀ ∈ e.source ∧
                  ∀ p ∈ e.source,
                    p ∉ PLZ1.pole x ∧
                      HasDerivAt (↑e) (g p) p ∧
                        g p ^ 2 = PLZ1.phi m x p ∧
                          g p ≠ 0 ∧
                            PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = |(↑e p).im| ∧
                              (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = 0 ↔ (↑e p).im = 0)
```

```text
'MilnorFibres.AreaSteps.height' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `m ≠ 0` (named `hm`)
  - `x ∈ PLZ1.PiSet n m` (named `hx`)
  - `x ≠ 0` (named `hx0`)

`MilnorFibres.HeightGraph.height_graph`, file `MilnorFibres/ShortProofs/HeightGraph.lean`

```lean
theorem MilnorFibres.HeightGraph.height_graph {n m : ℕ} (hm : m ≠ 0) {x : Fin n → ℂ} (hx : x ∈ PLZ1.PiSet n m) (hx0 : x ≠ 0) :
  (∀ z₀ ∉ PLZ1.pole x,
      PLZ1.phi m x z₀ = 0 →
        ∀ p ∉ PLZ1.pole x,
          (∃ (v : ℂ), MilnorFibres.HeightGraph.Chain (PLZ1.phi m x) (PLZ1.pole x) z₀ p v) ∧
            ∀ (v : ℂ),
              MilnorFibres.HeightGraph.Chain (PLZ1.phi m x) (PLZ1.pole x) z₀ p v →
                PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = |v.im| ∧
                  ∀ (v' : ℂ),
                    MilnorFibres.HeightGraph.Chain (PLZ1.phi m x) (PLZ1.pole x) z₀ p v' →
                      ∃ (s : ℝ) (r : ℝ), (s = 1 ∨ s = -1) ∧ v' = ↑s * v + ↑r) ∧
    (MilnorFibres.HeightGraph.Zer m x).Nonempty ∧
      (MilnorFibres.HeightGraph.Zer m x).Finite ∧
        MilnorFibres.HeightGraph.Zer m x ⊆ MilnorFibres.HeightGraph.Gam m x ∧
          (∃ (T : Set ℂ), IsClosed T ∧ MilnorFibres.HeightGraph.Gam m x = (PLZ1.pole x)ᶜ ∩ T) ∧
            (∀ z ∈ MilnorFibres.HeightGraph.Zer m x,
                ∃ (d : ℕ) (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ),
                  analyticOrderAt (PLZ1.phi m x) z = ↑d ∧
                    1 ≤ d ∧
                      0 < ρ ∧
                        z ∈ e.source ∧
                          ↑e z = 0 ∧
                            e.target = Metric.ball 0 ρ ∧
                              (∀ p ∈ e.source,
                                  p ∉ PLZ1.pole x ∧ (p ≠ z → PLZ1.phi m x p ≠ 0) ∧ DifferentiableAt ℂ (↑e) p) ∧
                                ∀ p ∈ e.source,
                                  p ∈ MilnorFibres.HeightGraph.Gam m x ↔
                                    ∃ (j : Fin (d + 2)),
                                      ∃ t ∈ Set.Ico 0 ρ, ↑e p = ↑t * MilnorFibres.HeightGraph.dir (d + 2) j) ∧
              (∀ z ∈ MilnorFibres.HeightGraph.Gam m x \ MilnorFibres.HeightGraph.Zer m x,
                  ∃ (e : OpenPartialHomeomorph ℂ ℂ) (ρ : ℝ),
                    0 < ρ ∧
                      z ∈ e.source ∧
                        ↑e z = 0 ∧
                          e.target = Metric.ball 0 ρ ∧
                            ∀ p ∈ e.source,
                              p ∉ PLZ1.pole x ∧
                                PLZ1.phi m x p ≠ 0 ∧
                                  DifferentiableAt ℂ (↑e) p ∧
                                    deriv (↑e) p ^ 2 = PLZ1.phi m x p ∧
                                      PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = |(↑e p).im|) ∧
                ∀ z ∉ PLZ1.pole x,
                  ∃ U ∈ nhds z, {C : Set ℂ | C ∈ MilnorFibres.HeightGraph.Edges m x ∧ (C ∩ U).Nonempty}.Finite
```

```text
'MilnorFibres.HeightGraph.height_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `m ≠ 0` (named `hm`)
  - `x ∈ PLZ1.PiSet n m` (named `hx`)
  - `x ≠ 0` (named `hx0`)

Definitions of the project in these statements: [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset), [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1.FromZero`](VERIFY-DEFINITIONS.md#def-plz1-fromzero), [`PLZ1.pole`](VERIFY-DEFINITIONS.md#def-plz1-pole), [`PLZ1.upot`](VERIFY-DEFINITIONS.md#def-plz1-upot), [`MilnorFibres.HeightGraph.Chain`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-heightgraph-chain), [`MilnorFibres.HeightGraph.Zer`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-heightgraph-zer), [`MilnorFibres.HeightGraph.Gam`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-heightgraph-gam), [`MilnorFibres.HeightGraph.dir`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-heightgraph-dir), [`MilnorFibres.HeightGraph.Edges`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-heightgraph-edges).

### 8.8, lemma

Heading in `CORRESPONDENCE.md`: Lemma 8.8

**Printed text.**

> \begin{enumerate}
> \item $F$ induces a biholomorphic map from each $\Omega_j$ onto the upper half plane.
> \item There are finitely many $\Omega_j$. There is $\eps>0$ such that for each $j$ exactly one of the sets $\Omega_j\cap\{|p|>1/\eps\}$ and $\Omega_j\cap\{0<|p|<\eps\}$, the second one only if $0\in\mathcal P$, is not empty, and there is a sign $\eps_j$ with $g_j=\eps_jg_\infty$ on the first set or $g_j=\eps_jg_0$ on the second one.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`MilnorFibres.HalfPlanes.half_new`, file `MilnorFibres/ShortProofs/HalfPlanes.lean`

```lean
theorem MilnorFibres.HalfPlanes.half_new {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PLZ1.PiSet n m)
  (hx0 : x ≠ 0) (r1 : PLZ1.aa m x (-1) = 0) (r2 : PLZ1.bb m x (-1) = 0) (gi g0 : ℂ → ℂ)
  (hi : ∀ᶠ (p : ℂ) in Bornology.cobounded ℂ, gi p ^ 2 = PLZ1.phi m x p)
  (hi' : Filter.Tendsto (fun (p : ℂ) ↦ gi p / p ^ (m * (n - 1))) (Bornology.cobounded ℂ) (nhds 1))
  (h0 : PLZ1.zc x = 0 → ∀ᶠ (p : ℂ) in nhdsWithin 0 {0}ᶜ, g0 p ^ 2 = PLZ1.phi m x p)
  (h0' :
    PLZ1.zc x = 0 →
      Filter.Tendsto (fun (p : ℂ) ↦ g0 p * p ^ m) (nhdsWithin 0 {0}ᶜ)
        (nhds (Complex.I ^ (n * m) * (∏ k : Fin n, x k) ^ m))) :
  (∀ Ω ∈ PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x))),
      ∃ (G : ℂ → ℂ) (Ψ : ℂ → ℂ),
        (∀ p ∈ Ω,
            HasDerivAt G (PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p) p ∧
              PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p ^ 2 = PLZ1.phi m x p ∧
                ∀ (v : ℂ),
                  PLZ1.FromZero (PLZ1.phi m x) (PLZ1.pole x) p v →
                    ∃ (s : ℝ) (r : ℝ), (s = 1 ∨ s = -1) ∧ G p = ↑s * v + ↑r) ∧
          Set.MapsTo G Ω {z : ℂ | 0 < z.im} ∧
            Set.MapsTo Ψ {z : ℂ | 0 < z.im} Ω ∧
              (∀ p ∈ Ω, Ψ (G p) = p) ∧
                (∀ z ∈ {z : ℂ | 0 < z.im}, G (Ψ z) = z) ∧ DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.im}) ∧
    (PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)))).Finite ∧
      ∃ ε > 0,
        ∀ Ω ∈ PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x))),
          Xor' (Ω ∩ {p : ℂ | 1 / ε < ‖p‖}).Nonempty (PLZ1.zc x = 0 ∧ (Ω ∩ {p : ℂ | 0 < ‖p‖ ∧ ‖p‖ < ε}).Nonempty) ∧
            ∃ (e : ℝ),
              (e = 1 ∨ e = -1) ∧
                (∀ p ∈ Ω, 1 / ε < ‖p‖ → PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p = ↑e * gi p) ∧
                  (PLZ1.zc x = 0 →
                    ∀ p ∈ Ω, 0 < ‖p‖ → ‖p‖ < ε → PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p = ↑e * g0 p)
```

```text
'MilnorFibres.HalfPlanes.half_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n` (named `hn`)
  - `1 ≤ m` (named `hm`)
  - `x ∈ PLZ1.PiSet n m` (named `hx`)
  - `x ≠ 0` (named `hx0`)
  - `PLZ1.aa m x (-1) = 0` (named `r1`)
  - `PLZ1.bb m x (-1) = 0` (named `r2`)
  - `∀ᶠ (p : ℂ) in Bornology.cobounded ℂ, gi p ^ 2 = PLZ1.phi m x p` (named `hi`)
  - `Filter.Tendsto (fun (p : ℂ) ↦ gi p / p ^ (m * (n - 1))) (Bornology.cobounded ℂ) (nhds 1)` (named `hi'`)
  - `PLZ1.zc x = 0 → ∀ᶠ (p : ℂ) in nhdsWithin 0 {0}ᶜ, g0 p ^ 2 = PLZ1.phi m x p` (named `h0`)
  - `PLZ1.zc x = 0 → Filter.Tendsto (fun (p : ℂ) ↦ g0 p * p ^ m) (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I ^ (n * m) * (∏ k : Fin n, x k) ^ m))` (named `h0'`)

Definitions of the project in these statements: [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset), [`PLZ1.aa`](VERIFY-DEFINITIONS.md#def-plz1-aa), [`PLZ1.bb`](VERIFY-DEFINITIONS.md#def-plz1-bb), [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1.zc`](VERIFY-DEFINITIONS.md#def-plz1-zc), [`PLZ1.Comps`](VERIFY-DEFINITIONS.md#def-plz1-comps), [`PLZ1.Up`](VERIFY-DEFINITIONS.md#def-plz1-up), [`PLZ1.pole`](VERIFY-DEFINITIONS.md#def-plz1-pole), [`PLZ1.upot`](VERIFY-DEFINITIONS.md#def-plz1-upot), [`PLZ1.gp`](VERIFY-DEFINITIONS.md#def-plz1-gp), [`PLZ1.FromZero`](VERIFY-DEFINITIONS.md#def-plz1-fromzero).
