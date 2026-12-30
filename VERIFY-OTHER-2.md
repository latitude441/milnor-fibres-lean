# Verification guide, second part, continued: the other statements

This file belongs to [VERIFY.md](VERIFY.md), release `milnor-fibres-v1.2`. The two files `VERIFY-OTHER.md` and `VERIFY-OTHER-2.md` have one entry for each of the 116 other rows of `MilnorFibres/CLAIMS.tsv`: printed text, Lean names, exact statements, axioms and hypotheses. The notes on each statement and the differences from the print are in `MilnorFibres/CORRESPONDENCE.md`, under the heading that the entry names. Commit and toolchain: Section 4 of `VERIFY.md`. Reproduction: Section 5 there. A Lean theorem that serves more than one entry is printed at the first one.

### 8.9, proposition

Heading in `CORRESPONDENCE.md`: Proposition 8.9

**Printed text.**

> Let $x\in\Pi_{n,m}\setminus\{0\}$ with $r_1(x)=r_2(x)=0$. Then
> \begin{equation}
> \sum_j\int_{\Omega_j}|S-\eps_jg_j|^2\,dA=2\pi\Re A_0(x),
> \end{equation}
> where $dA$ is the area element of the $p$-plane. In particular $\Re A_0(x)\ge0$, and $\Re A_0(x)=0$ only if $\phi_x=S^2$.

**Status:** proved. **Assumptions:** none.

`PLZ1.area`, file `Library/MilnorSteps/UpComplNull.lean`

```lean
theorem PLZ1.area {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : 1 ≤ m) {x : Fin n → ℂ} (hx : x ∈ PLZ1.PiSet n m) (hx0 : x ≠ 0)
  (r1 : PLZ1.aa m x (-1) = 0) (r2 : PLZ1.bb m x (-1) = 0) (gi g0 : ℂ → ℂ)
  (hi : ∀ᶠ (p : ℂ) in Bornology.cobounded ℂ, gi p ^ 2 = PLZ1.phi m x p)
  (hi' : Filter.Tendsto (fun (p : ℂ) ↦ gi p / p ^ (m * (n - 1))) (Bornology.cobounded ℂ) (nhds 1))
  (h0 : PLZ1.zc x = 0 → ∀ᶠ (p : ℂ) in nhdsWithin 0 {0}ᶜ, g0 p ^ 2 = PLZ1.phi m x p)
  (h0' :
    PLZ1.zc x = 0 →
      Filter.Tendsto (fun (p : ℂ) ↦ g0 p * p ^ m) (nhdsWithin 0 {0}ᶜ)
        (nhds (Complex.I ^ (n * m) * (∏ k : Fin n, x k) ^ m))) :
  ∃ (ε : Set ℂ → ℝ),
    (∀ Ω ∈ PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x))), ε Ω = 1 ∨ ε Ω = -1) ∧
      (∀ᶠ (p : ℂ) in Bornology.cobounded ℂ,
          ∀ Ω ∈ PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x))),
            p ∈ Ω → PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p = ↑(ε Ω) * gi p) ∧
        (PLZ1.zc x = 0 →
            ∀ᶠ (p : ℂ) in nhdsWithin 0 {0}ᶜ,
              ∀ Ω ∈ PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x))),
                p ∈ Ω → PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p = ↑(ε Ω) * g0 p) ∧
          HasSum
              (fun (Ω : ↑(PLZ1.Comps (PLZ1.Up (PLZ1.pole x) (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x))))) ↦
                ∫ (p : ℂ) in ↑Ω,
                  ‖PLZ1.De (PLZ1.MM n m) (PLZ1.scx m x) p -
                        ↑(ε ↑Ω) * PLZ1.gp (PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x)) p‖ ^
                    2)
              (2 * Real.pi * (PLZ1.A0 m x).re) ∧
            0 ≤ (PLZ1.A0 m x).re ∧
              ((PLZ1.A0 m x).re = 0 → ∀ p ∉ PLZ1.pole x, PLZ1.phi m x p = PLZ1.De (PLZ1.MM n m) (PLZ1.scx m x) p ^ 2)
```

```text
'PLZ1.area' depends on axioms: [propext, Classical.choice, Quot.sound]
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

Definitions of the project in these statements: [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset), [`PLZ1.aa`](VERIFY-DEFINITIONS.md#def-plz1-aa), [`PLZ1.bb`](VERIFY-DEFINITIONS.md#def-plz1-bb), [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1.zc`](VERIFY-DEFINITIONS.md#def-plz1-zc), [`PLZ1.Comps`](VERIFY-DEFINITIONS.md#def-plz1-comps), [`PLZ1.Up`](VERIFY-DEFINITIONS.md#def-plz1-up), [`PLZ1.pole`](VERIFY-DEFINITIONS.md#def-plz1-pole), [`PLZ1.upot`](VERIFY-DEFINITIONS.md#def-plz1-upot), [`PLZ1.gp`](VERIFY-DEFINITIONS.md#def-plz1-gp), [`PLZ1.De`](VERIFY-DEFINITIONS.md#def-plz1-de), [`PLZ1.MM`](VERIFY-DEFINITIONS.md#def-plz1-mm), [`PLZ1.scx`](VERIFY-DEFINITIONS.md#def-plz1-scx), [`PLZ1.A0`](VERIFY-DEFINITIONS.md#def-plz1-a0).

### 8.10, lemma

Heading in `CORRESPONDENCE.md`: Lemma 8.10

**Printed text.**

> There is a symmetric polynomial $A_1$ in $x_1^2,\dots,x_n^2$, homogeneous of degree $2N+2$ in $x$, that is real and positive at all $x\in\Pi_{n,m}\setminus\{0\}$ with $r_1(x)=r_2(x)=0$ and $\Re A_0(x)=0$.

**Status:** proved. **Assumptions:** none.

`PLZ1.square`, file `Library/MilnorSteps/SquareLemma.lean`

```lean
theorem PLZ1.square {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : Odd m) :
  ∃ (P : MvPolynomial (Fin n) ℂ),
    P.IsHomogeneous (2 * (m * (n - 1)) + 2) ∧
      (∃ (T : MvPolynomial (Fin n) ℂ),
          T.IsSymmetric ∧
            ∀ (x : Fin n → ℂ), (MvPolynomial.eval x) P = (MvPolynomial.eval fun (k : Fin n) ↦ x k ^ 2) T) ∧
        ∀ x ∈ PLZ1.PiSet n m,
          x ≠ 0 →
            PLZ1.aa m x (-1) = 0 →
              PLZ1.bb m x (-1) = 0 →
                (PLZ1.A0 m x).re = 0 → ((MvPolynomial.eval x) P).im = 0 ∧ 0 < ((MvPolynomial.eval x) P).re
```

```text
'PLZ1.square' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n` (named `hn`)
  - `Odd m` (named `hm`)

Definitions of the project in these statements: [`PLZ1.PiSet`](VERIFY-DEFINITIONS.md#def-plz1-piset), [`PLZ1.aa`](VERIFY-DEFINITIONS.md#def-plz1-aa), [`PLZ1.bb`](VERIFY-DEFINITIONS.md#def-plz1-bb), [`PLZ1.A0`](VERIFY-DEFINITIONS.md#def-plz1-a0).

### 8.11, proposition

Heading in `CORRESPONDENCE.md`: Proposition 8.11

**Printed text.**

> Let $n\ge2$ and let $m\geq1$ be odd. There is a $W(D_n)$-invariant homogeneous polynomial $P_{n,m}$ on $\C^n$ of degree $2m(n-1)+2$ with $\Re P_{n,m}(x)>0$ for all $x\in\Pi_{n,m}\setminus\{0\}$. For $m=1$ it is a symmetric polynomial in the $x_k^2$.

**Status:** proved. **Assumptions:** none.

`PLZ1.core`, file `Library/MilnorSteps/PositiveCore.lean`

```lean
theorem PLZ1.core : PLZ1.UNIT_CORE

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

```text
'PLZ1.core' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `2 ≤ n`
  - `1 ≤ m`

Definitions of the project in these statements: [`PLZ1.UNIT_CORE`](VERIFY-DEFINITIONS.md#def-plz1-unit-core).

### 8.12, proposition

Heading in `CORRESPONDENCE.md`: Proposition 8.12

**Printed text.**

> The $r_J$ preserve $U$ and act on it as the reflections in the $g_J$. They generate on $U$ a finite reflection group $W$, whose diagram has the nodes $J\in\mathcal J$, where $J$ and $L$ are joined by a bond of order $m_{JL}$ with $4\cos^2(\pi/m_{JL})=M_{JL}M_{LJ}$. If $W$ is irreducible, then its Coxeter number is $h'$. For each level $m\geq1$ and for the induced colouring of $W$
> \[
> \Sig(W)\subset\Sig(W').
> \]
> So if $P'$ is a $W'$-invariant form of degree $mh'+2$ with $\Re P'>0$ on $\Sig(W')\setminus\{0\}$, then $P'|_{U_\C}$ is a $W$-invariant form of degree $mh+2$ with positive real part on $\Sig(W)\setminus\{0\}$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.Folding.fold_new`, file `MilnorFibres/ShortProofs/Folding.lean`

```lean
theorem MilnorFibres.Folding.fold_new (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (I J : Type) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] (Φ : Set E) (a : I → E)
  (π : I → J) (d : I → ℝ) (M : J → J → ℝ) (hΦ : FOLDU.IsRootSystem Φ) (ha : FOLDU.IsSimpleSystem Φ a)
  (hI : FOLDU.Irred (FOLDU.reflGroup Φ)) (hπ : Function.Surjective π) (hd : ∀ (i : I), 0 < d i)
  (hort : ∀ (i k : I), i ≠ k → π i = π k → inner ℝ (a i) (a k) = 0)
  (hM :
    ∀ (J' L : J), J' ≠ L → ∀ (j : I), π j = J' → ∑ i : I with π i = L, -inner ℝ (a i) (a j) * d i = M L J' * d j) :
  (∀ (j : J) (x : ↥(FOLDU.foldSpace a π d)),
      (FOLDU.coxElt a (FOLDU.blockList π j)) ↑x =
        ↑((FOLDU.refl ⟨FOLDU.blockVec a π d j, Submodule.subset_span (Exists.intro j rfl)⟩) x)) ∧
    (∀ (j : J), ∃ (t : ℝ), 0 < t ∧ ↑(FOLDU.foldSimple a π d j) = t • FOLDU.blockVec a π d j) ∧
      (FOLDU.IsRootSystem (FOLDU.foldRoots a π d) ∧
          FOLDU.IsSimpleSystem (FOLDU.foldRoots a π d) (FOLDU.foldSimple a π d) ∧
            Finite ↥(FOLDU.reflGroup (FOLDU.foldRoots a π d))) ∧
        FOLDU.reflGroup (FOLDU.foldRoots a π d) =
            Subgroup.closure (Set.range fun (j : J) ↦ FOLDU.refl (FOLDU.foldSimple a π d j)) ∧
          (∀ (j l : J),
              j ≠ l →
                2 ≤ orderOf (FOLDU.refl (FOLDU.foldSimple a π d j) * FOLDU.refl (FOLDU.foldSimple a π d l)) ∧
                  4 *
                      Real.cos
                          (Real.pi /
                            ↑(orderOf
                                (FOLDU.refl (FOLDU.foldSimple a π d j) * FOLDU.refl (FOLDU.foldSimple a π d l)))) ^
                        2 =
                    M j l * M l j) ∧
            FOLDU.Irred (FOLDU.reflGroup (FOLDU.foldRoots a π d)) ∧
              ∀ (MI : CoxeterMatrix I) (W' : Type) [inst : Group W'] [inst_1 : Finite W'] (cs' : CoxeterSystem MI W'),
                F16.IsIrreducible MI →
                  SETCMP.IsGram MI a →
                    ∀ (MJ : CoxeterMatrix J) (W : Type) [inst_2 : Group W] [inst_3 : Finite W]
                      (cs : CoxeterSystem MJ W),
                      F16.IsIrreducible MJ →
                        SETCMP.IsGram MJ (FOLDU.foldSimple a π d) →
                          ∀ (χ' : F16.Bicolouring cs') (χ : F16.Bicolouring cs),
                            (∀ (i : I), χ'.colour i = χ.colour (π i)) →
                              χ.order = χ'.order ∧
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
                                              THMRED.IsForm ⊤ (m * χ'.order + 2) P →
                                                (∀ g ∈ FOLDU.reflGroup Φ, ∀ (z : E × E), P (g z.1, g z.2) = P z) →
                                                  (∀ y ∈ Z3Flat.Sig cs' χ' m R',
                                                      y ≠ 0 → 0 < (P ((SETCMP.TC a) y)).re) →
                                                    (THMRED.IsForm ⊤ (m * χ.order + 2)
                                                        fun
                                                          (z : ↥(FOLDU.foldSpace a π d) × ↥(FOLDU.foldSpace a π d)) ↦
                                                        P (FOLDU.incl z)) ∧
                                                      (∀ g ∈ FOLDU.reflGroup (FOLDU.foldRoots a π d),
                                                          ∀ (z : ↥(FOLDU.foldSpace a π d) × ↥(FOLDU.foldSpace a π d)),
                                                            P (FOLDU.incl (g z.1, g z.2)) = P (FOLDU.incl z)) ∧
                                                        ∀ x ∈ Z3Flat.Sig cs χ m R,
                                                          x ≠ 0 →
                                                            0 <
                                                              (P
                                                                  (FOLDU.incl
                                                                    ((SETCMP.TC (FOLDU.foldSimple a π d)) x))).re
```

```text
'MilnorFibres.Folding.fold_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Nonempty I` (instance)
  - `FOLDU.IsRootSystem Φ` (named `hΦ`)
  - `FOLDU.IsSimpleSystem Φ a` (named `ha`)
  - `FOLDU.Irred (FOLDU.reflGroup Φ)` (named `hI`)
  - `Function.Surjective π` (named `hπ`)
  - `∀ (i : I), 0 < d i` (named `hd`)
  - `∀ (i k : I), i ≠ k → π i = π k → inner ℝ (a i) (a k) = 0` (named `hort`)
  - `∀ (J' L : J), J' ≠ L → ∀ (j : I), π j = J' → ∑ i : I with π i = L, -inner ℝ (a i) (a j) * d i = M L J' * d j` (named `hM`)

`MilnorFibres.Folding.sigma_new`, file `MilnorFibres/ShortProofs/Folding.lean`

```lean
theorem MilnorFibres.Folding.sigma_new : PLZ1S.UNIT_FOLDSIG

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

```text
'MilnorFibres.Folding.sigma_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ E` (instance)
  - `Nonempty I` (instance)
  - `FOLDU.IsRootSystem Φ`
  - `FOLDU.IsSimpleSystem Φ a`
  - `FOLDU.Irred (FOLDU.reflGroup Φ)`
  - `Function.Surjective π`
  - `∀ (i : I), 0 < d i`
  - `∀ (i k : I), i ≠ k → π i = π k → inner ℝ (a i) (a k) = 0`
  - `∀ (J' L : J), J' ≠ L → ∀ (j : I), π j = J' → ∑ i : I with π i = L, -inner ℝ (a i) (a j) * d i = M L J' * d j`
  - `Finite W'` (instance)
  - `F16.IsIrreducible MI`
  - `SETCMP.IsGram MI a`
  - `Finite W` (instance)
  - `F16.IsIrreducible MJ`
  - `SETCMP.IsGram MJ (FOLDU.foldSimple a π d)`
  - `∀ (i : I), χ'.colour i = χ.colour (π i)`
  - `1 ≤ m`
  - `Z3Flat.IsRl cs' χ' m R'`
  - `Z3Flat.IsRl cs χ m R`

Definitions of the project in these statements: [`FOLDU.IsRootSystem`](VERIFY.md#def-foldu-isrootsystem), [`FOLDU.IsSimpleSystem`](VERIFY.md#def-foldu-issimplesystem), [`FOLDU.Irred`](VERIFY.md#def-foldu-irred), [`FOLDU.reflGroup`](VERIFY.md#def-foldu-reflgroup), [`FOLDU.foldSpace`](VERIFY-DEFINITIONS.md#def-foldu-foldspace), [`FOLDU.coxElt`](VERIFY-DEFINITIONS.md#def-foldu-coxelt), [`FOLDU.blockList`](VERIFY-DEFINITIONS.md#def-foldu-blocklist), [`FOLDU.refl`](VERIFY.md#def-foldu-refl), [`FOLDU.blockVec`](VERIFY-DEFINITIONS.md#def-foldu-blockvec), [`FOLDU.foldSimple`](VERIFY-DEFINITIONS.md#def-foldu-foldsimple), [`FOLDU.foldRoots`](VERIFY-DEFINITIONS.md#def-foldu-foldroots), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`SETCMP.TC`](VERIFY.md#def-setcmp-tc), [`FOLDU.incl`](VERIFY-DEFINITIONS.md#def-foldu-incl), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`THMRED.IsForm`](VERIFY.md#def-thmred-isform), [`PLZ1S.UNIT_FOLDSIG`](VERIFY-DEFINITIONS.md#def-plz1s-unit-foldsig).

### 8.13, remark

Heading in `CORRESPONDENCE.md`: Remark 8.13

**Printed text.**

> Proposition 8.12 also applies to $F_4$ in $E_6$ and to $H_4$ in $E_8$. We do not know a form as in Theorem 8.1 for $E_6$, $E_7$ or $E_8$ at an odd level $m$ (question 2 in Section 11). The proof of Theorem 7.1 does not need it.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.FoldingExamples.fold_exceptional`, file `MilnorFibres/ShortProofs/FoldingExamples.lean`

```lean
theorem MilnorFibres.FoldingExamples.fold_exceptional :
  (MilnorFibres.FoldingExamples.FoldsTo CoxeterMatrix.E₆ CoxeterMatrix.F₄ MilnorFibres.FoldingExamples.pi6
      fun (x : Fin 6) ↦ 1) ∧
    MilnorFibres.FoldingExamples.FoldsTo CoxeterMatrix.E₈ CoxeterMatrix.H₄ MilnorFibres.FoldingExamples.pi8
      MilnorFibres.FoldingExamples.d8
```

```text
'MilnorFibres.FoldingExamples.fold_exceptional' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none.

Definitions of the project in these statements: [`MilnorFibres.FoldingExamples.FoldsTo`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-foldingexamples-foldsto), [`MilnorFibres.FoldingExamples.pi6`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-foldingexamples-pi6), [`MilnorFibres.FoldingExamples.pi8`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-foldingexamples-pi8), [`MilnorFibres.FoldingExamples.d8`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-foldingexamples-d8).

### 9.1, remark

Heading in `CORRESPONDENCE.md`: Remark 9.1

**Printed text.**

> *The quotient by $W$.* If we divide both sides of Theorem 1.1 by $W$, we get a $\mu_D$-homotopy equivalence between the generalized cluster complex of Fomin and Reading, with its rotation, and a fibre in the space $\VC/W\cong\C^n$. Indeed, two faces of $\Delta$ with the same $m$-labels are $\{[b;ul_b]\}$ and $\{[b;u'l_b]\}$, so $u'u^{-1}$ maps one to the other, and $|\Delta|/W$ is the realization of the complex of $m$-clusters. If $P=\bar P(p_1,\dots,p_n)$ with basic invariants $p_i$, then $\{P=1\}/W=\{\bar P=1\}\subset\C^n$. By Proposition 9.2 below the number of spheres is $\prod_i(mh+2-d_i)/d_i=\prod_i((m-1)h+d_i)/d_i$, where $d_i$ are the degrees and the equality holds because $d_i\mapsto h+2-d_i$ permutes them. This is the number of $(m-1)$-clusters [Fomin and Reading 2005].
>
> *The quotient by the rotation.* We can also divide by $\mu_D$. The map $x\mapsto\C x$ induces a homeomorphism of $\{Q=1\}/\mu_D$ onto the complement of the hypersurface $\{Q=0\}$ in $\PP(\VC)$. Indeed, if $Q(z)\ne0$, then $Q(tz)=1$ for exactly $D$ numbers $t$, which form an orbit of $\mu_D$, and near each $z$ we can choose $t$ as a continuous function of $z$. So by Theorem 1.1, for $m\ge2$ and each good form $Q$, the quotient of $|\CPF^{(m)}(W)|$ by the group that the rotation $R$ generates is $W$-homotopy equivalent to this complement. Example 1.3 shows this for $\mathfrak S_3$ and $m=2$, where the hypersurface consists of $8$ points of the sphere.

**Status:** proved relative to a cited hypothesis. **Assumptions:** none, but number_of_spheres and spheres_are_clusters: Milnor 1968, Theorem 6.5 and Section 9 (MilnorBouquet) and Milnor and Orlik 1970, Theorem 1 (MilnorOrlik).

`MilnorFibres.QuotientByW.quotient_equivalence`, file `MilnorFibres/ShortProofs/QuotientByW.lean`

```lean
theorem MilnorFibres.QuotientByW.quotient_equivalence {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (b : Bool),
      ∃ (A : MulAction (↥(rootsOfUnity (m * χ.order + 2) ℂ)) (HXP3T95HT.R (MilnorFibres.QuotientByW.Clus χ m))),
        (∀ (ζ : ↥(rootsOfUnity (m * χ.order + 2) ℂ)),
            ↑↑ζ = Complex.exp (2 * ↑Real.pi * Complex.I / ↑(m * χ.order + 2)) →
              ∀ (y : HXP3T95HT.R (MilnorFibres.QuotientByW.Clus χ m)) (c c' : MilnorFibres.QuotientByW.Lab χ m),
                (if b = true then ↑c' = MilnorFibres.QuotientByW.rotL χ m ↑c
                  else MilnorFibres.QuotientByW.rotL χ m ↑c' = ↑c) →
                  ↑(SMul.smul ζ y) c' = ↑y c) ∧
          N3REC.GEquiv (↥(rootsOfUnity (m * χ.order + 2) ℂ)) (HXP3T95HT.R (MilnorFibres.QuotientByW.Clus χ m))
            (MilnorFibres.QuotientByW.QW cs (m * χ.order + 2) ↥hQ.Lev)
```

```text
'MilnorFibres.QuotientByW.quotient_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)

`MilnorFibres.QuotientByW.face_translate`, file `MilnorFibres/ShortProofs/QuotientByW.lean`

```lean
theorem MilnorFibres.QuotientByW.face_translate {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
  (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) {b : Bool} (hr : MILROT.IsRot χ m b a)
  {s s' : Finset (MILROT.VT χ m)} (hs : s ∈ MILROT.Kx χ m) (hs' : s' ∈ MILROT.Kx χ m)
  (e : Finset.image MilnorFibres.QuotientByW.lab s = Finset.image MilnorFibres.QuotientByW.lab s') :
  ∃ g ∈ MilnorFibres.QuotientByW.W1 cs (m * χ.order + 2), Finset.image (SMul.smul g) s = s'
```

```text
'MilnorFibres.QuotientByW.face_translate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `MILROT.IsRot χ m b a` (named `hr`)
  - `s ∈ MILROT.Kx χ m` (named `hs`)
  - `s' ∈ MILROT.Kx χ m` (named `hs'`)
  - `Finset.image MilnorFibres.QuotientByW.lab s = Finset.image MilnorFibres.QuotientByW.lab s'` (named `e`)

`MilnorFibres.QuotientByW.complex_mod_W`, file `MilnorFibres/ShortProofs/QuotientByW.lean`

```lean
theorem MilnorFibres.QuotientByW.complex_mod_W {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
  (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) {b : Bool} (hr : MILROT.IsRot χ m b a) :
  ∃ (E :
    MilnorFibres.QuotientByW.QW cs (m * χ.order + 2) (HXP3T95HT.R (MILROT.Kx χ m)) ≃ₜ
      HXP3T95HT.R (MilnorFibres.QuotientByW.Clus χ m)),
    (∀ (x : HXP3T95HT.R (MILROT.Kx χ m)) (c : MilnorFibres.QuotientByW.Lab χ m),
        ↑(E
                (Quot.mk
                  (fun (x y : HXP3T95HT.R (MILROT.Kx χ m)) ↦
                    ∃ g ∈ MilnorFibres.QuotientByW.W1 cs (m * χ.order + 2), g • x = y)
                  x))
            c =
          ∑ v : MILROT.VT χ m with MilnorFibres.QuotientByW.lab v = c, ↑x v) ∧
      ∀ (ζ : ↥(rootsOfUnity (m * χ.order + 2) ℂ)),
        ↑↑ζ = Complex.exp (2 * ↑Real.pi * Complex.I / ↑(m * χ.order + 2)) →
          ∀ (y : MilnorFibres.QuotientByW.QW cs (m * χ.order + 2) (HXP3T95HT.R (MILROT.Kx χ m)))
            (c c' : MilnorFibres.QuotientByW.Lab χ m),
            (if b = true then ↑c' = MilnorFibres.QuotientByW.rotL χ m ↑c
              else MilnorFibres.QuotientByW.rotL χ m ↑c' = ↑c) →
              ↑(E (ζ • y)) c' = ↑(E y) c
```

```text
'MilnorFibres.QuotientByW.complex_mod_W' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `MILROT.IsRot χ m b a` (named `hr`)

`MilnorFibres.QuotientFibre.fibre_mod_W`, file `MilnorFibres/ShortProofs/QuotientFibre.lean`

```lean
theorem MilnorFibres.QuotientFibre.fibre_mod_W {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hfin : Finite ↥W)
  {p : Fin n → MvPolynomial (Fin n) ℂ} {d : Fin n → ℕ} (hp : ComplexParking.BasicInv W p d)
  (hd : ∀ (i : Fin n), 0 < d i) {P Pbar : MvPolynomial (Fin n) ℂ} (hP : P = (MvPolynomial.aeval p) Pbar) :
  ∃ (E : Quotient (CRGFIB.orb W P) ≃ₜ { y : Fin n → ℂ // (MvPolynomial.eval y) Pbar = 1 }),
    ∀ (x : CRGFIB.Fib P) (i : Fin n), ↑(E ⟦x⟧) i = (MvPolynomial.eval ↑x) (p i)
```

```text
'MilnorFibres.QuotientFibre.fibre_mod_W' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite ↥W` (named `hfin`)
  - `ComplexParking.BasicInv W p d` (named `hp`)
  - `∀ (i : Fin n), 0 < d i` (named `hd`)
  - `P = (MvPolynomial.aeval p) Pbar` (named `hP`)

`MilnorFibres.QuotientFibre.number_of_spheres`, file `MilnorFibres/ShortProofs/QuotientFibre.lean`

```lean
theorem MilnorFibres.QuotientFibre.number_of_spheres {n : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hM : CRGFIB.MilnorBouquet)
  (hMO : CRGFIB.MilnorOrlik) (hn : 0 < n) (hW : CRGFIB.IsReflGroup W) {d : Fin n → ℕ}
  (hd : ComplexParking.IsDegrees W d) {h m : ℕ} (hh : 2 ≤ m * h + 2)
  (hσ : ∃ (σ : Equiv.Perm (Fin n)), ∀ (i : Fin n), d i + d (σ i) = h + 2) {P : MvPolynomial (Fin n) ℂ}
  (hP : CRGFIB.IsCritForm W (m * h + 2) P) :
  ∃ (μ : ℕ),
    ↑μ = ∏ i : Fin n, (↑(m * h + 2) - ↑(d i)) / ↑(d i) ∧
      ↑μ = ∏ i : Fin n, ((↑m - 1) * ↑h + ↑(d i)) / ↑(d i) ∧
        PaperIV.HomotopyEquivalent (Quotient (CRGFIB.orb W P)) (PaperIV.SphereWedge (n - 1) μ)
```

```text
'MilnorFibres.QuotientFibre.number_of_spheres' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorBouquet`. Source: J. Milnor, *Singular points of complex hypersurfaces* (1968), Theorem 6.5 and Section 9.
- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorOrlik`. Source: J. Milnor and P. Orlik (1970), Theorem 1.
- Conditions of the statement itself:
  - `0 < n` (named `hn`)
  - `CRGFIB.IsReflGroup W` (named `hW`)
  - `ComplexParking.IsDegrees W d` (named `hd`)
  - `2 ≤ m * h + 2` (named `hh`)
  - `∃ (σ : Equiv.Perm (Fin n)), ∀ (i : Fin n), d i + d (σ i) = h + 2` (named `hσ`)
  - `CRGFIB.IsCritForm W (m * h + 2) P` (named `hP`)

`MilnorFibres.QuotientFibre.product_eq`, file `MilnorFibres/ShortProofs/QuotientFibre.lean`

```lean
theorem MilnorFibres.QuotientFibre.product_eq {ι : Type} [Fintype ι] {d : ι → ℕ} (hd : ∀ (i : ι), 0 < d i) {h m : ℕ}
  (hσ : ∃ (σ : Equiv.Perm ι), ∀ (i : ι), d i + d (σ i) = h + 2) :
  ∏ i : ι, (↑(m * h + 2) - ↑(d i)) / ↑(d i) = ∏ i : ι, ((↑m - 1) * ↑h + ↑(d i)) / ↑(d i)
```

```text
'MilnorFibres.QuotientFibre.product_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `∀ (i : ι), 0 < d i` (named `hd`)
  - `∃ (σ : Equiv.Perm ι), ∀ (i : ι), d i + d (σ i) = h + 2` (named `hσ`)

`MilnorFibres.QuotientFibre.degrees_symmetric`, file `MilnorFibres/ShortProofs/QuotientFibre.lean`

```lean
theorem MilnorFibres.QuotientFibre.degrees_symmetric {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  {d : Fin (Fintype.card B) → ℕ} (hd : SIGROWS.DegreesOf cs d) :
  ∃ (σ : Equiv.Perm (Fin (Fintype.card B))), ∀ (i : Fin (Fintype.card B)), d i + d (σ i) = χ.order + 2
```

```text
'MilnorFibres.QuotientFibre.degrees_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `SIGROWS.DegreesOf cs d` (named `hd`)

`MilnorFibres.ClusterCount.number_of_lower_clusters`, file `MilnorFibres/ShortProofs/ClusterCount.lean`

```lean
theorem MilnorFibres.ClusterCount.number_of_lower_clusters {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm : 2 ≤ m) (f : PaperII.BasicInvariants cs) (hf : ∀ (i : Fin (Fintype.card B)), 0 < f.degree i) :
  ↑{C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard =
    ∏ i : Fin (Fintype.card B), ((↑m - 1) * ↑χ.order + ↑(f.degree i)) / ↑(f.degree i)
```

```text
'MilnorFibres.ClusterCount.number_of_lower_clusters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `∀ (i : Fin (Fintype.card B)), 0 < f.degree i` (named `hf`)

`MilnorFibres.ClusterCount.number_of_clusters`, file `MilnorFibres/ShortProofs/ClusterCount.lean`

```lean
theorem MilnorFibres.ClusterCount.number_of_clusters {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm : 1 ≤ m) (f : PaperII.BasicInvariants cs) :
  ↑{C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ m C}.ncard * ∏ i : Fin (Fintype.card B), ↑(f.degree i) =
    ∏ i : Fin (Fintype.card B), (↑m * ↑χ.order + ↑(f.degree i))
```

```text
'MilnorFibres.ClusterCount.number_of_clusters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)

`MilnorFibres.SpheresAndClusters.spheres_are_clusters`, file `MilnorFibres/ShortProofs/SpheresAndClusters.lean`

```lean
theorem MilnorFibres.SpheresAndClusters.spheres_are_clusters {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hMB : CRGFIB.MilnorBouquet) (hMO : CRGFIB.MilnorOrlik)
  (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 2 ≤ m) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q),
        PaperIV.HomotopyEquivalent (MilnorFibres.QuotientByW.QW cs (m * χ.order + 2) ↥hQ.Lev)
          (PaperIV.SphereWedge (Fintype.card B - 1) {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard)) ∧
      PaperIV.HomotopyEquivalent (HXP3T95HT.R (MilnorFibres.QuotientByW.Clus χ m))
          (PaperIV.SphereWedge (Fintype.card B - 1) {C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard) ∧
        Nonempty (PaperII.BasicInvariants cs) ∧
          ∀ (f : PaperII.BasicInvariants cs),
            (∀ (i : Fin (Fintype.card B)), 0 < f.degree i) ∧
              (∃ (σ : Equiv.Perm (Fin (Fintype.card B))),
                  ∀ (i : Fin (Fintype.card B)), f.degree i + f.degree (σ i) = χ.order + 2) ∧
                ↑{C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard =
                    ∏ i : Fin (Fintype.card B), (↑(m * χ.order + 2) - ↑(f.degree i)) / ↑(f.degree i) ∧
                  ↑{C : Finset ((B →₀ ℝ) × ℕ) | P1OF.IsCl χ (m - 1) C}.ncard =
                    ∏ i : Fin (Fintype.card B), ((↑m - 1) * ↑χ.order + ↑(f.degree i)) / ↑(f.degree i)
```

```text
'MilnorFibres.SpheresAndClusters.spheres_are_clusters' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorBouquet`. Source: J. Milnor, *Singular points of complex hypersurfaces* (1968), Theorem 6.5 and Section 9.
- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorOrlik`. Source: J. Milnor and P. Orlik (1970), Theorem 1.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)

`MilnorFibres.SpheresAndClusters.matrix_group`, file `MilnorFibres/ShortProofs/SpheresAndClusters.lean`

```lean
theorem MilnorFibres.SpheresAndClusters.matrix_group {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (f : PaperII.BasicInvariants cs) :
  Function.Injective ⇑(MilnorFibres.SpheresAndClusters.rep cs) ∧
    (∀ (w : W) (x : Fin (Fintype.card B) → ℂ),
        (↑((MilnorFibres.SpheresAndClusters.rep cs) w)).mulVec x =
          (LINEZ.gC cs w) (x ∘ ⇑MilnorFibres.SpheresAndClusters.nu) ∘ ⇑MilnorFibres.SpheresAndClusters.nu.symm) ∧
      CRGFIB.IsReflGroup (MilnorFibres.SpheresAndClusters.Gr cs) ∧
        ComplexParking.BasicInv (MilnorFibres.SpheresAndClusters.Gr cs) (MilnorFibres.SpheresAndClusters.cxInv f)
            f.degree ∧
          SIGROWS.DegreesOf cs f.degree ∧
            ∀ (D : ℕ) (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q),
              CRGFIB.IsCritForm (MilnorFibres.SpheresAndClusters.Gr cs) D
                  ((MvPolynomial.rename ⇑MilnorFibres.SpheresAndClusters.nu) Q) ∧
                ∃ (Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ),
                  (MvPolynomial.rename ⇑MilnorFibres.SpheresAndClusters.nu) Q =
                      (MvPolynomial.aeval (MilnorFibres.SpheresAndClusters.cxInv f)) Qbar ∧
                    Nonempty
                      (MilnorFibres.QuotientByW.QW cs D ↥hQ.Lev ≃ₜ
                        { y : Fin (Fintype.card B) → ℂ // (MvPolynomial.eval y) Qbar = 1 })
```

```text
'MilnorFibres.SpheresAndClusters.matrix_group' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)

`MilnorFibres.FibreByInvariants.fibre_quotient`, file `MilnorFibres/ShortProofs/FibreByInvariants.lean`

```lean
theorem MilnorFibres.FibreByInvariants.fibre_quotient {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (f : PaperII.BasicInvariants cs) {D : ℕ} {Q : MvPolynomial B ℂ}
  (hQ : MILROT.IsGood cs D Q) :
  (∃ (Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ),
      Q = (MvPolynomial.aeval (MilnorFibres.FibreByInvariants.pC f)) Qbar) ∧
    ∀ (Qbar : MvPolynomial (Fin (Fintype.card B)) ℂ),
      Q = (MvPolynomial.aeval (MilnorFibres.FibreByInvariants.pC f)) Qbar →
        (∀ (ζ : ↥(rootsOfUnity D ℂ)) (y : Fin (Fintype.card B) → ℂ),
            (MvPolynomial.eval y) Qbar = 1 →
              (MvPolynomial.eval fun (i : Fin (Fintype.card B)) ↦ ↑↑ζ ^ f.degree i * y i) Qbar = 1) ∧
          ∃ (E :
            MilnorFibres.QuotientByW.QW cs D ↥hQ.Lev ≃ₜ
              { y : Fin (Fintype.card B) → ℂ // (MvPolynomial.eval y) Qbar = 1 }),
            (∀ (z : ↥hQ.Lev) (i : Fin (Fintype.card B)),
                ↑(E (Quot.mk (fun (x y : ↥hQ.Lev) ↦ ∃ g ∈ MilnorFibres.QuotientByW.W1 cs D, g • x = y) z)) i =
                  (MvPolynomial.eval ↑z) (MilnorFibres.FibreByInvariants.pC f i)) ∧
              ∀ (ζ : ↥(rootsOfUnity D ℂ)) (q : MilnorFibres.QuotientByW.QW cs D ↥hQ.Lev) (i : Fin (Fintype.card B)),
                ↑(E (ζ • q)) i = ↑↑ζ ^ f.degree i * ↑(E q) i
```

```text
'MilnorFibres.FibreByInvariants.fibre_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `MILROT.IsGood cs D Q` (named `hQ`)

`PROJQ.projective_complement`, file `MilnorFibres/ShortProofs/ProjectiveComplement.lean`

```lean
theorem PROJQ.projective_complement {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 2 ≤ m)
  (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (b : Bool) :
  ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (hr : MILROT.IsRot χ m b a),
    (∀ (w : W) (z : PROJQ.NZ Q),
        ∃ (h : (MvPolynomial.eval ((LINEZ.gC cs w) ↑z)) Q ≠ 0),
          w • Quot.mk (fun (x y : PROJQ.NZ Q) ↦ ∃ (t : ℂ), t ≠ 0 ∧ t • ↑x = ↑y) z =
            Quot.mk (fun (x y : PROJQ.NZ Q) ↦ ∃ (t : ℂ), t ≠ 0 ∧ t • ↑x = ↑y) ⟨(LINEZ.gC cs w) ↑z, h⟩) ∧
      N3REC.GEquiv W (PROJQ.QM cs (m * χ.order + 2) (HXP3T95HT.R (MILROT.Kx χ m))) (PROJQ.PC Q)
```

```text
'PROJQ.projective_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `MILROT.IsGood cs (m * χ.order + 2) Q` (named `hQ`)

`PROJQ.homeo`, file `MilnorFibres/ShortProofs/ProjectiveComplement.lean`

```lean
theorem PROJQ.homeo {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (hD : D ≠ 0) :
  ∃ (E : PROJQ.QM cs D ↥hQ.Lev ≃ₜ PROJQ.PC Q),
    ∀ (x : ↥hQ.Lev),
      ∃ (h : (MvPolynomial.eval ↑x) Q ≠ 0),
        E (Quot.mk (fun (x y : ↥hQ.Lev) ↦ ∃ (ζ : ↥(rootsOfUnity D ℂ)), PROJQ.mu cs ζ • x = y) x) =
          Quot.mk (fun (x y : PROJQ.NZ Q) ↦ ∃ (t : ℂ), t ≠ 0 ∧ t • ↑x = ↑y) ⟨↑x, h⟩
```

```text
'PROJQ.homeo' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `MILROT.IsGood cs D Q` (named `hQ`)
  - `D ≠ 0` (named `hD`)

`PROJQ.rotation_quotient`, file `MilnorFibres/ShortProofs/RotationQuotient.lean`

```lean
theorem PROJQ.rotation_quotient {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {D : ℕ} {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) (hD : D ≠ 0) :
  (∃ (E : PROJQ.QM cs D ↥hQ.Lev ≃ₜ PROJQ.Cpl Q),
      ∀ (x : ↥hQ.Lev),
        ∃ (h0 : ↑x ≠ 0),
          ↑(E (Quot.mk (fun (x y : ↥hQ.Lev) ↦ ∃ (ζ : ↥(rootsOfUnity D ℂ)), PROJQ.mu cs ζ • x = y) x)) =
            Projectivization.mk ℂ (↑x) h0) ∧
    (∀ (z : B → ℂ),
        (MvPolynomial.eval z) Q ≠ 0 →
          {t : ℂ | (MvPolynomial.eval (t • z)) Q = 1}.ncard = D ∧
            ∀ (t₀ : ℂ),
              (MvPolynomial.eval (t₀ • z)) Q = 1 →
                {t : ℂ | (MvPolynomial.eval (t • z)) Q = 1} = {t : ℂ | ∃ (ζ : ℂ), ζ ^ D = 1 ∧ t = ζ * t₀}) ∧
      ∀ (z₀ : B → ℂ),
        (MvPolynomial.eval z₀) Q ≠ 0 →
          ∃ (τ : (B → ℂ) → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, ContinuousAt τ z ∧ (MvPolynomial.eval (τ z • z)) Q = 1
```

```text
'PROJQ.rotation_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `MILROT.IsGood cs D Q` (named `hQ`)
  - `D ≠ 0` (named `hD`)

`PROJQ.complement_equivalence`, file `MilnorFibres/ShortProofs/RotationQuotient.lean`

```lean
theorem PROJQ.complement_equivalence {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 2 ≤ m)
  (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (b : Bool) :
  ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (hr : MILROT.IsRot χ m b a) (aP :
    MulAction W (PROJQ.Cpl Q)),
    (∀ (w : W) (z : B → ℂ) (h0 : z ≠ 0) (h : (MvPolynomial.eval (Projectivization.mk ℂ z h0).rep) Q ≠ 0),
        ∃ (h1 : (LINEZ.gC cs w) z ≠ 0),
          ↑(w • ⟨Projectivization.mk ℂ z h0, h⟩) = Projectivization.mk ℂ ((LINEZ.gC cs w) z) h1) ∧
      N3REC.GEquiv W (PROJQ.QM cs (m * χ.order + 2) (HXP3T95HT.R (MILROT.Kx χ m))) (PROJQ.Cpl Q)
```

```text
'PROJQ.complement_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `MILROT.IsGood cs (m * χ.order + 2) Q` (named `hQ`)

`PROJQ.example_s3`, file `MilnorFibres/ShortProofs/RotationQuotient.lean`

```lean
theorem PROJQ.example_s3 {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b)
  (h3 : M.M a b = 3) :
  χ.order = 3 ∧
    2 * χ.order + 2 = 8 ∧
      ∀ (Q : MvPolynomial B ℂ),
        MILROT.IsGood cs (2 * χ.order + 2) Q →
          {l : Projectivization ℂ (B → ℂ) | (MvPolynomial.eval l.rep) Q = 0}.ncard = 8 ∧
            ∀ (s : Bool),
              ∃ (a : MulAction (MILROT.GG cs (2 * χ.order + 2)) (MILROT.VT χ 2)) (hr : MILROT.IsRot χ 2 s a) (aP :
                MulAction W (PROJQ.Cpl Q)),
                (∀ (w : W) (z : B → ℂ) (h0 : z ≠ 0) (h : (MvPolynomial.eval (Projectivization.mk ℂ z h0).rep) Q ≠ 0),
                    ∃ (h1 : (LINEZ.gC cs w) z ≠ 0),
                      ↑(w • ⟨Projectivization.mk ℂ z h0, h⟩) = Projectivization.mk ℂ ((LINEZ.gC cs w) z) h1) ∧
                  N3REC.GEquiv W (PROJQ.QM cs (2 * χ.order + 2) (HXP3T95HT.R (MILROT.Kx χ 2))) (PROJQ.Cpl Q)
```

```text
'PROJQ.example_s3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MilnorFibres.QuotientByW.Lab`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-lab), [`MilnorFibres.QuotientByW.Clus`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-clus), [`P1OF.gammaP`](VERIFY.md#def-p1of-gammap), [`MilnorFibres.QuotientByW.rotL`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-rotl), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`MilnorFibres.QuotientByW.QW`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-qw), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.QuotientByW.W1`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-w1), [`MilnorFibres.QuotientByW.qAct`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-qact), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MilnorFibres.QuotientByW.instDecidableEqLab`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-instdecidableeqlab), [`MilnorFibres.QuotientByW.lab`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quotientbyw-lab-2), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`ComplexParking.BasicInv`](VERIFY-DEFINITIONS.md#def-complexparking-basicinv), [`CRGFIB.Fib`](VERIFY-DEFINITIONS-2.md#def-crgfib-fib), [`CRGFIB.orb`](VERIFY-DEFINITIONS.md#def-crgfib-orb), [`CRGFIB.MilnorBouquet`](VERIFY-DEFINITIONS-2.md#def-crgfib-milnorbouquet), [`CRGFIB.MilnorOrlik`](VERIFY-DEFINITIONS-2.md#def-crgfib-milnororlik), [`CRGFIB.IsReflGroup`](VERIFY-DEFINITIONS.md#def-crgfib-isreflgroup), [`ComplexParking.IsDegrees`](VERIFY-DEFINITIONS.md#def-complexparking-isdegrees), [`CRGFIB.IsCritForm`](VERIFY-DEFINITIONS.md#def-crgfib-iscritform), [`PaperIV.HomotopyEquivalent`](VERIFY-DEFINITIONS-2.md#def-paperiv-homotopyequivalent), [`PaperIV.SphereWedge`](VERIFY-DEFINITIONS-2.md#def-paperiv-spherewedge), [`PaperIV.UnitSphere`](VERIFY-DEFINITIONS-2.md#def-paperiv-unitsphere), [`PaperIV.wedgeRelation`](VERIFY-DEFINITIONS-2.md#def-paperiv-wedgerelation), [`SIGROWS.DegreesOf`](VERIFY-DEFINITIONS.md#def-sigrows-degreesof), [`PaperII.BasicInvariants`](VERIFY-DEFINITIONS.md#def-paperii-basicinvariants), [`PaperII.BasicInvariants.degree`](VERIFY-DEFINITIONS.md#def-paperii-basicinvariants-degree), [`P1OF.IsCl`](VERIFY-DEFINITIONS.md#def-p1of-iscl), [`MilnorFibres.SpheresAndClusters.rep`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-spheresandclusters-rep), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.SpheresAndClusters.nu`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-spheresandclusters-nu), [`MilnorFibres.SpheresAndClusters.Gr`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-spheresandclusters-gr), [`MilnorFibres.SpheresAndClusters.cxInv`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-spheresandclusters-cxinv), [`MilnorFibres.FibreByInvariants.pC`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-fibrebyinvariants-pc), [`PROJQ.NZ`](VERIFY-DEFINITIONS-2.md#def-projq-nz), [`PROJQ.pAct`](VERIFY-DEFINITIONS-2.md#def-projq-pact), [`PROJQ.QM`](VERIFY-DEFINITIONS-2.md#def-projq-qm), [`PROJQ.PC`](VERIFY-DEFINITIONS-2.md#def-projq-pc), [`PROJQ.mu`](VERIFY-DEFINITIONS-2.md#def-projq-mu), [`PROJQ.wAct`](VERIFY-DEFINITIONS-2.md#def-projq-wact), [`PROJQ.Cpl`](VERIFY-DEFINITIONS-2.md#def-projq-cpl).

### 9.2, proposition

Heading in `CORRESPONDENCE.md`: Proposition 9.2

**Printed text.**

> Let $W\subset\GL_n(\C)$ be a finite irreducible complex reflection group with the degrees $d_1,\dots,d_n$, and let $F$ be a $W$-invariant form of degree $N\geq2$ whose only critical point is $0$.
> \begin{enumerate}
> \item Let $w\in W$, $z^N=1$ and $d=\dim\ker(w-z)$. The set of the $x$ with $F(x)=1$ and $wx=zx$ is homotopy equivalent to a wedge of $(N-1)^d$ spheres of dimension $d-1$, and it is empty for $d=0$.
> \item The quotient $\{F=1\}/W$ is homotopy equivalent to a wedge of $\prod_i(N-d_i)/d_i$ spheres of dimension $n-1$. It is contractible if and only if $N$ is one of the degrees.
> \end{enumerate}

**Status:** proved relative to a cited hypothesis. **Assumptions:** part (1) none; part (2): Milnor 1968, Theorem 6.5 and Section 9 (MilnorBouquet) and Milnor and Orlik 1970, Theorem 1 (MilnorOrlik).

`PLZ4.prop_crg`, file `Library/MilnorLevels/ReflectionFibres.lean`

```lean
theorem PLZ4.prop_crg {n N : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hn : 0 < n) (hW : CRGFIB.IsReflGroup W) {d : Fin n → ℕ}
  (hd : ComplexParking.IsDegrees W d) (hN : 2 ≤ N) {F : MvPolynomial (Fin n) ℂ} (hF : CRGFIB.IsCritForm W N F) :
  (∀ (w : ↥W) (z : ℂ),
      z ^ N = 1 →
        CRGFIB.IsWedge { x : Fin n → ℂ // (MvPolynomial.eval x) F = 1 ∧ (ComplexParking.mat w).mulVec x = z • x }
          (Module.finrank ℂ ↥(Module.End.eigenspace (ComplexParking.mat w).mulVecLin z))
          ((N - 1) ^ Module.finrank ℂ ↥(Module.End.eigenspace (ComplexParking.mat w).mulVecLin z))) ∧
    (CRGFIB.MilnorBouquet →
      CRGFIB.MilnorOrlik →
        (∃ (μ : ℕ),
            ↑μ = ∏ i : Fin n, (↑N - ↑(d i)) / ↑(d i) ∧
              PaperIV.HomotopyEquivalent (Quotient (CRGFIB.orb W F)) (PaperIV.SphereWedge (n - 1) μ)) ∧
          (ContractibleSpace (Quotient (CRGFIB.orb W F)) ↔ ∃ (i : Fin n), d i = N))
```

```text
'PLZ4.prop_crg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorBouquet`. Source: J. Milnor, *Singular points of complex hypersurfaces* (1968), Theorem 6.5 and Section 9.
- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorOrlik`. Source: J. Milnor and P. Orlik (1970), Theorem 1.
- Conditions of the statement itself:
  - `0 < n` (named `hn`)
  - `CRGFIB.IsReflGroup W` (named `hW`)
  - `ComplexParking.IsDegrees W d` (named `hd`)
  - `2 ≤ N` (named `hN`)
  - `CRGFIB.IsCritForm W N F` (named `hF`)

`PLZ4.prop_crg_irr`, file `Library/MilnorLevels/ReflectionFibres.lean`

```lean
theorem PLZ4.prop_crg_irr {n N : ℕ} {W : Subgroup (GL (Fin n) ℂ)} (hW : ComplexParking.IsCRG W) {d : Fin n → ℕ}
  (hd : ComplexParking.IsDegrees W d) (hN : 2 ≤ N) {F : MvPolynomial (Fin n) ℂ} (hF : CRGFIB.IsCritForm W N F) :
  (∀ (w : ↥W) (z : ℂ),
      z ^ N = 1 →
        CRGFIB.IsWedge { x : Fin n → ℂ // (MvPolynomial.eval x) F = 1 ∧ (ComplexParking.mat w).mulVec x = z • x }
          (Module.finrank ℂ ↥(Module.End.eigenspace (ComplexParking.mat w).mulVecLin z))
          ((N - 1) ^ Module.finrank ℂ ↥(Module.End.eigenspace (ComplexParking.mat w).mulVecLin z))) ∧
    (CRGFIB.MilnorBouquet →
      CRGFIB.MilnorOrlik →
        (∃ (μ : ℕ),
            ↑μ = ∏ i : Fin n, (↑N - ↑(d i)) / ↑(d i) ∧
              PaperIV.HomotopyEquivalent (Quotient (CRGFIB.orb W F)) (PaperIV.SphereWedge (n - 1) μ)) ∧
          (ContractibleSpace (Quotient (CRGFIB.orb W F)) ↔ ∃ (i : Fin n), d i = N))
```

```text
'PLZ4.prop_crg_irr' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorBouquet`. Source: J. Milnor, *Singular points of complex hypersurfaces* (1968), Theorem 6.5 and Section 9.
- **Published theorem, assumed and not proved here:** `CRGFIB.MilnorOrlik`. Source: J. Milnor and P. Orlik (1970), Theorem 1.
- Conditions of the statement itself:
  - `ComplexParking.IsCRG W` (named `hW`)
  - `ComplexParking.IsDegrees W d` (named `hd`)
  - `2 ≤ N` (named `hN`)
  - `CRGFIB.IsCritForm W N F` (named `hF`)

Definitions of the project in these statements: [`CRGFIB.IsReflGroup`](VERIFY-DEFINITIONS.md#def-crgfib-isreflgroup), [`ComplexParking.IsDegrees`](VERIFY-DEFINITIONS.md#def-complexparking-isdegrees), [`CRGFIB.IsCritForm`](VERIFY-DEFINITIONS.md#def-crgfib-iscritform), [`CRGFIB.IsWedge`](VERIFY-DEFINITIONS.md#def-crgfib-iswedge), [`ComplexParking.mat`](VERIFY-DEFINITIONS.md#def-complexparking-mat), [`CRGFIB.MilnorBouquet`](VERIFY-DEFINITIONS-2.md#def-crgfib-milnorbouquet), [`CRGFIB.MilnorOrlik`](VERIFY-DEFINITIONS-2.md#def-crgfib-milnororlik), [`PaperIV.HomotopyEquivalent`](VERIFY-DEFINITIONS-2.md#def-paperiv-homotopyequivalent), [`CRGFIB.Fib`](VERIFY-DEFINITIONS-2.md#def-crgfib-fib), [`CRGFIB.orb`](VERIFY-DEFINITIONS.md#def-crgfib-orb), [`PaperIV.SphereWedge`](VERIFY-DEFINITIONS-2.md#def-paperiv-spherewedge), [`PaperIV.UnitSphere`](VERIFY-DEFINITIONS-2.md#def-paperiv-unitsphere), [`PaperIV.wedgeRelation`](VERIFY-DEFINITIONS-2.md#def-paperiv-wedgerelation), [`ComplexParking.IsCRG`](VERIFY-DEFINITIONS.md#def-complexparking-iscrg).

### 9.3, remark

Heading in `CORRESPONDENCE.md`: Remark 9.3

**Printed text.**

> \emph{Level one.} Let $m=1$, so $D=h+2$. Good forms exist by Theorem 5.1. Let $C_1$ be the union of the cones spanned by the $\rho_1(v)$, $v\in A$, for the facets $A$ of $\CPF^{(1)}(W)$, let $\Psi$ be the homeomorphism of Theorem 3.5, and let $\Kper=\Psi(C_1)\setminus\{0\}$. Suppose that there is an invariant form of degree $h+2$ with positive real part on $\Kper$. Then by Theorem 4.1 the statement of Theorem 1.1 holds for $W$ and $m=1$.
>
> The map $\Psi$ can be replaced here. This leads to the comparison in rank at most two, which is proved next, and to a retraction at the end of the remark. The proof of Theorem 4.1(1) and (2) uses of $\Psi$ only the parts (1) and (2) of Proposition 3.7 and Lemma 4.2. For these it is enough that $\Psi$ is a homeomorphism that commutes with $W$ and $\zeta$ and maps rays from $0$ to rays. Let $\Psi'$ be another map with these properties, for example the identity. If an invariant form of degree $h+2$ has positive real part on $\Psi'(C_1)\setminus\{0\}$, then the statement of Theorem 1.1 holds for $W$ and $m=1$ also.
>
> \emph{Theorem 1.1 holds for $m=1$ and $n\le2$.} This case is also contained in Theorem 9.5; the proof here is direct. For $n=1$ this is Example 2.3. Let $n=2$. We can take $\Psi=\id$ and the good form $f=z_1z_2(z_1^h+z_2^h)$ of Example 5.3 (3), where $z_1,z_2$ are the coordinates $u,v$ used there, with $z_2=\overline{z_1}$ on $V$. We have to show that this form has positive real part on the cone.
>
> First we describe the points of the cone. For $t\in\Z$ let $e_t\in V$ be the vector with $z_1(e_t)=e^{\pi\ii t/h}$. We choose the coordinates such that $\omega_i$ is a positive multiple of $e_0$ for $i\in I_0$ and of $e_1$ for $i\in I_1$. Then $l_x$ is a positive multiple of $e_t$ for the place $x$ of time $t$, and places of the times $t<t'\le t+h+1$ are lifts of compatible labels if and only if $t'-t$ is $1$ or $h+1$. Indeed $d_x=(1-\gamma)l_x$ is a multiple of $e_t-e_{t+2}$, and this vector is orthogonal to $e_{t'}$ exactly if $t'\equiv t+1$ modulo $h$. So up to the action of $W$ each point of $C_1\setminus\{0\}$ has the form $x=a\zeta^te_t+b\zeta^{t'}e_{t'}$ with such $t,t'$ and with $a,b\ge0$ that are not both $0$.
>
> Now we compute the form at such a point. Put $\eta=e^{\pi\ii/h}$, $p=a+b\zeta\eta$ and $q=a+b\zeta\eta^{-1}$. As $\zeta^{h+2}=\eta^h=-1$, the number $f(x)$ is $p^{h+1}q+q^{h+1}p$ for $t'=t+1$ and its complex conjugate for $t'=t+h+1$. Hence
> \[
> \Re f(x)=\sum_{j=0}^{h+2}c_j\,a^{h+2-j}b^j,\qquad
> c_j=2\cos\tfrac{\pi j}{h+2}\Bigl(\tbinom{h+1}{j}\cos\tfrac{\pi j}h+\tbinom{h+1}{j-1}\cos\tfrac{\pi(j-2)}h\Bigr) .
> \]
> Here $c_0=c_{h+2}=2$. Moreover $c_j=c_{h+2-j}$, because $j\mapsto h+2-j$ exchanges the two terms in the bracket and changes the signs of all three cosines. Let $1\le j\le(h+2)/2$. If $j\le h/2$, then no cosine is negative, and if $j=(h+2)/2$, then the first one is $0$. If $j=(h+1)/2$, put $\theta=\pi/(2h)\le\pi/6$. Then the bracket is $\binom{h+1}{j-1}\sin3\theta-\binom{h+1}j\sin\theta$. It is not negative, because $\sin3\theta\ge2\sin\theta$ and $\binom{h+1}j=\frac{j+1}j\binom{h+1}{j-1}\le2\binom{h+1}{j-1}$. So all $c_j\ge0$, and $\Re f(x)\ge2a^{h+2}+2b^{h+2}>0$.
>
> \emph{A retraction at level one.} Suppose that some invariant form of degree $h+2$ has positive real part on $C_1\setminus\{0\}$. Then the parts (3) and (4) of Theorem 4.1 hold for $m=1$ also with $C_1\setminus\{0\}$ in the place of $\Kper$. In particular, for $n\le2$, where for $n=1$ we take the form $(-1)^tx^D$ with $1\in I_t$, we find in this way that the complex is an equivariant strong deformation retract of the Milnor fibre of each good form of degree $h+2$, a case of Corollary 8.2. Indeed, the proof of these parts uses (4.3) only to see that $\varrho(e^{\ii\beta}x)$ is a positive multiple of $x$ for $|\beta|<\pi/D$. For $\Psi=\id$ the map $\varrho$ is the map $\varrho_0$ that takes the first part, and
> \[
> \varrho_0(e^{\ii\beta}x)=\frac{\sin(\pi/D-|\beta|)}{\sin(\pi/D)}\,x\qquad(x\in C_1,\ |\beta|\le\pi/D).
> \]
> For $\beta\ge0$ this follows from the formula for $e^{\ii\beta}z$ after (4.2). This formula uses the cones for the pairs $(A,A)$, and these pairs occur at every level by (F1) in Section A.2. For $\beta<0$ we use complex conjugation, which preserves $C_1$ and commutes with $\varrho_0$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.LevelOneFree.level_one`, file `Library/MilnorLevels/LevelOneFree.lean`

```lean
theorem MilnorFibres.LevelOneFree.level_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  (∀ (Ψ : (B → ℂ) ≃ₜ (B → ℂ)),
      (∀ (w : W) (z : B → ℂ), Ψ ((LINEZ.gC cs w) z) = (LINEZ.gC cs w) (Ψ z)) →
        (∀ (z : B → ℂ), Ψ (LEVONE.eta χ 1 • z) = LEVONE.eta χ 1 • Ψ z) →
          (∀ (z : B → ℂ),
              ⇑Ψ '' {y : B → ℂ | ∃ (r : ℝ), 0 < r ∧ y = r • z} = {y : B → ℂ | ∃ (r : ℝ), 0 < r ∧ y = r • Ψ z}) →
            ∀ (f : MvPolynomial B ℂ),
              f.IsHomogeneous (1 * χ.order + 2) →
                (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) f = (MvPolynomial.eval z) f) →
                  (∀ y ∈ ⇑Ψ '' LEVONE.Cone χ 1, y ≠ 0 → 0 < ((MvPolynomial.eval y) f).re) →
                    MilnorFibres.LevelOneFree.Main χ) ∧
    (Fintype.card B ≤ 2 → MilnorFibres.LevelOneFree.Main χ)
```

```text
'MilnorFibres.LevelOneFree.level_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`MilnorFibres.LevelOneRankTwo.level_one_positive`, file `MilnorFibres/ShortProofs/LevelOneRankTwo.lean`

```lean
theorem MilnorFibres.LevelOneRankTwo.level_one_positive {h : ℕ} (hh : 3 ≤ h) {t t' : ℤ} (ht : t' - t = 1 ∨ t' - t = ↑h + 1)
  {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
  (MilnorFibres.LevelOneRankTwo.f h
          (↑a • MilnorFibres.LevelOneRankTwo.ze h ^ t • MilnorFibres.LevelOneRankTwo.ev h t +
            ↑b • MilnorFibres.LevelOneRankTwo.ze h ^ t' • MilnorFibres.LevelOneRankTwo.ev h t')).re =
      ∑ j ∈ Finset.range (h + 3), MilnorFibres.LevelOneRankTwo.c h j * a ^ (h + 2 - j) * b ^ j ∧
    MilnorFibres.LevelOneRankTwo.c h 0 = 2 ∧
      MilnorFibres.LevelOneRankTwo.c h (h + 2) = 2 ∧
        (∀ j ≤ h + 2, MilnorFibres.LevelOneRankTwo.c h j = MilnorFibres.LevelOneRankTwo.c h (h + 2 - j)) ∧
          (∀ j ≤ h + 2, 0 ≤ MilnorFibres.LevelOneRankTwo.c h j) ∧
            2 * a ^ (h + 2) + 2 * b ^ (h + 2) ≤
                (MilnorFibres.LevelOneRankTwo.f h
                    (↑a • MilnorFibres.LevelOneRankTwo.ze h ^ t • MilnorFibres.LevelOneRankTwo.ev h t +
                      ↑b • MilnorFibres.LevelOneRankTwo.ze h ^ t' • MilnorFibres.LevelOneRankTwo.ev h t')).re ∧
              (¬(a = 0 ∧ b = 0) →
                0 <
                  (MilnorFibres.LevelOneRankTwo.f h
                      (↑a • MilnorFibres.LevelOneRankTwo.ze h ^ t • MilnorFibres.LevelOneRankTwo.ev h t +
                        ↑b • MilnorFibres.LevelOneRankTwo.ze h ^ t' • MilnorFibres.LevelOneRankTwo.ev h t')).re)
```

```text
'MilnorFibres.LevelOneRankTwo.level_one_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `3 ≤ h` (named `hh`)
  - `t' - t = 1 ∨ t' - t = ↑h + 1` (named `ht`)
  - `0 ≤ a` (named `ha`)
  - `0 ≤ b` (named `hb`)

`MilnorFibres.LevelOneSteps.rank_two_steps`, file `MilnorFibres/ShortProofs/LevelOneSteps.lean`

```lean
theorem MilnorFibres.LevelOneSteps.rank_two_steps {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hB : Fintype.card B = 2) :
  ∃ (k : B) (j : B) (e : ℤ → B →₀ ℝ) (z₁ : MvPolynomial B ℂ) (z₂ : MvPolynomial B ℂ),
    3 ≤ χ.order ∧
      (χ.colour k = false ∧ χ.colour j = true ∧ e 0 = TWM.fundW M k ∧ e 1 = TWM.fundW M j) ∧
        (z₁.IsHomogeneous 1 ∧
            z₂.IsHomogeneous 1 ∧
              (∀ (z : B → ℂ), (MvPolynomial.eval z) z₁ = 0 → (MvPolynomial.eval z) z₂ = 0 → z = 0) ∧
                (∀ (v : B →₀ ℝ),
                    (MvPolynomial.eval (MilnorFibres.LevelOneSteps.rv v)) z₂ =
                      (starRingEnd ℂ) ((MvPolynomial.eval (MilnorFibres.LevelOneSteps.rv v)) z₁)) ∧
                  ∀ (t : ℤ),
                    (MvPolynomial.eval (MilnorFibres.LevelOneSteps.rv (e t))) z₁ =
                      Complex.exp (↑Real.pi * Complex.I * ↑t / ↑χ.order)) ∧
          MILROT.IsGood cs (1 * χ.order + 2) (z₁ * z₂ * (z₁ ^ χ.order + z₂ ^ χ.order)) ∧
            (∀ y ∈ LEVONE.Cone χ 1,
                y ≠ 0 →
                  ∃ (w : W) (t : ℤ) (t' : ℤ) (a : ℝ) (b : ℝ),
                    (t' = t + 1 ∨ t' = t + ↑χ.order + 1) ∧
                      0 ≤ a ∧
                        0 ≤ b ∧
                          (a ≠ 0 ∨ b ≠ 0) ∧
                            (LINEZ.gC cs w) y = MilnorFibres.LevelOneSteps.pt (LEVONE.eta χ 1) e t t' a b) ∧
              ∀ (t : ℤ) (a b : ℝ),
                have η := Complex.exp (↑Real.pi * Complex.I / ↑χ.order);
                have p := ↑a + ↑b * LEVONE.eta χ 1 * η;
                have q := ↑a + ↑b * LEVONE.eta χ 1 * η⁻¹;
                (MvPolynomial.eval (MilnorFibres.LevelOneSteps.pt (LEVONE.eta χ 1) e t (t + 1) a b))
                      (z₁ * z₂ * (z₁ ^ χ.order + z₂ ^ χ.order)) =
                    p ^ (χ.order + 1) * q + q ^ (χ.order + 1) * p ∧
                  (MvPolynomial.eval (MilnorFibres.LevelOneSteps.pt (LEVONE.eta χ 1) e t (t + ↑χ.order + 1) a b))
                      (z₁ * z₂ * (z₁ ^ χ.order + z₂ ^ χ.order)) =
                    (starRingEnd ℂ) (p ^ (χ.order + 1) * q + q ^ (χ.order + 1) * p)
```

```text
'MilnorFibres.LevelOneSteps.rank_two_steps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `Fintype.card B = 2` (named `hB`)

`MilnorFibres.LevelOneFan.good_level_one`, file `MilnorFibres/ShortProofs/LevelOneFan.lean`

```lean
theorem MilnorFibres.LevelOneFan.good_level_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  ∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (1 * χ.order + 2) Q
```

```text
'MilnorFibres.LevelOneFan.good_level_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`MilnorFibres.LevelOneFan.fan_level`: see its first entry in `VERIFY.md`.

`MilnorFibres.LevelOneFan.fixed_level_one`: see its first entry in `VERIFY.md`.

`MilnorFibres.PuncturedSurface.good_forms_level_one`, file `MilnorFibres/ShortProofs/PuncturedSurface.lean`

```lean
theorem MilnorFibres.PuncturedSurface.good_forms_level_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  ∃ (Q : MvPolynomial B ℝ), MILROT.IsGood cs (χ.order + 2) ((MvPolynomial.map (algebraMap ℝ ℂ)) Q)
```

```text
'MilnorFibres.PuncturedSurface.good_forms_level_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`MilnorFibres.LevelOnePlaces.places`, file `MilnorFibres/ShortProofs/LevelOnePlaces.lean`

```lean
theorem MilnorFibres.LevelOnePlaces.places {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hB : Fintype.card B = 2) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (k : B) (j : B) (L : (B →₀ ℝ) →ₗ[ℝ] ℂ) (e : ℤ → B →₀ ℝ),
    3 ≤ χ.order ∧
      (∀ (i : B), i = k ∨ i = j) ∧
        χ.colour k = false ∧
          χ.colour j = true ∧
            Function.Bijective ⇑L ∧
              (∀ (t : ℤ), L (e t) = Complex.exp (↑Real.pi * Complex.I * ↑t / ↑χ.order)) ∧
                TWM.fundW M k = e 0 ∧
                  TWM.fundW M j = e 1 ∧
                    (∀ (x : ℤ × B), FUSSPL.IsPl χ x → FUSSPL.lv χ x = e x.1) ∧
                      ∀ (x y : ℤ × B),
                        FUSSPL.IsPl χ x →
                          FUSSPL.IsPl χ y →
                            x.1 < y.1 →
                              y.1 ≤ x.1 + ↑χ.order + 1 →
                                (VIII11M.Cp χ st 1 x y ↔ y.1 - x.1 = 1 ∨ y.1 - x.1 = ↑χ.order + 1)
```

```text
'MilnorFibres.LevelOnePlaces.places' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `Fintype.card B = 2` (named `hB`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.EmbeddedRetract.embedded_retract`, file `MilnorFibres/ShortProofs/EmbeddedRetract.lean`

```lean
theorem MilnorFibres.EmbeddedRetract.embedded_retract {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {P₀ : MvPolynomial B ℂ} (h1 : P₀.IsHomogeneous (m * χ.order + 2))
  (h2 : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀)
  (hpos : ∀ z ∈ LEVONE.Cone χ m, z ≠ 0 → 0 < ((MvPolynomial.eval z) P₀).re) :
  (∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P),
      (∀ z ∈ LEVONE.Cone χ m, z ≠ 0 → 0 < ((MvPolynomial.eval z) P).re) →
        have A :=
          {y : ↥hP.Lev |
            ∃ x ∈ LEVONE.Cone χ m, x ≠ 0 ∧ ↑y = (MvPolynomial.eval x) P ^ (-(1 / ↑(m * χ.order + 2))) • x};
        IsClosed A ∧
          ∃ (σ : C(↥hP.Lev, ↥hP.Lev)),
            (∀ (y : ↥hP.Lev), σ y ∈ A) ∧ MilnorFibres.StrongRetraction.IsSDR (MILROT.GG cs (m * χ.order + 2)) A σ) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
        MilnorFibres.Criterion.CpfCore χ m a h.inv ↥hQ.Lev
```

```text
'MilnorFibres.EmbeddedRetract.embedded_retract' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `P₀.IsHomogeneous (m * χ.order + 2)` (named `h1`)
  - `∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀` (named `h2`)
  - `∀ z ∈ LEVONE.Cone χ m, z ≠ 0 → 0 < ((MvPolynomial.eval z) P₀).re` (named `hpos`)

`MilnorFibres.EmbeddedRetract.rank_two`, file `MilnorFibres/ShortProofs/EmbeddedRetract.lean`

```lean
theorem MilnorFibres.EmbeddedRetract.rank_two {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hB : Fintype.card B ≤ 2)
  (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (1 * χ.order + 2) Q) (s : Bool) :
  ∃ (a : MulAction (MILROT.GG cs (1 * χ.order + 2)) (MILROT.VT χ 1)) (h : MILROT.IsRot χ 1 s a),
    MilnorFibres.Criterion.CpfCore χ 1 a h.inv ↥hQ.Lev
```

```text
'MilnorFibres.EmbeddedRetract.rank_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `Fintype.card B ≤ 2` (named `hB`)
  - `MILROT.IsGood cs (1 * χ.order + 2) Q` (named `hQ`)

`MilnorFibres.EmbeddedRetract.first_part`, file `MilnorFibres/ShortProofs/EmbeddedRetract.lean`

```lean
theorem MilnorFibres.EmbeddedRetract.first_part {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {x : B → ℂ} (hx : x ∈ LEVONE.Cone χ m) {β : ℝ} (hβ : |β| ≤ MilnorFibres.EmbeddedRetract.al χ m) :
  LEVONE.rt0 hM χ hm (Complex.exp (↑β * Complex.I) • x) =
    (Real.sin (MilnorFibres.EmbeddedRetract.al χ m - |β|) / Real.sin (MilnorFibres.EmbeddedRetract.al χ m)) • x
```

```text
'MilnorFibres.EmbeddedRetract.first_part' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `x ∈ LEVONE.Cone χ m` (named `hx`)
  - `|β| ≤ MilnorFibres.EmbeddedRetract.al χ m` (named `hβ`)

`MilnorFibres.RotationArcs.self_cone`, file `MilnorFibres/ShortProofs/RotationArcs.lean`

```lean
theorem MilnorFibres.RotationArcs.self_cone {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) {s : Finset (FUSS.FussVtx B)}
  (hs : s ∈ P1OF.cpfL cs χ m) : Finset.image (FUSSRED.Cop.mk false) s ∪ Finset.image (FUSSRED.Cop.mk true) s ∈ Φ
```

```text
'MilnorFibres.RotationArcs.self_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `FANONE.IsFan cs χ m Φ` (named `hΦ`)
  - `s ∈ P1OF.cpfL cs χ m` (named `hs`)

`MilnorFibres.RotationArcs.arc`, file `MilnorFibres/ShortProofs/RotationArcs.lean`

```lean
theorem MilnorFibres.RotationArcs.arc {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m)
  {Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))} (hΦ : FANONE.IsFan cs χ m Φ) {s : Finset (FUSS.FussVtx B)}
  (hs : s ∈ P1OF.cpfL cs χ m) {l : FUSS.FussVtx B → ℝ} (hl : ∀ v ∈ s, 0 ≤ l v) {x : (B →₀ ℝ) × (B →₀ ℝ)}
  (hx : x = ∑ v ∈ s, l v • FUSSRAY.ray χ m false v) {α β : ℝ} (hα : α = Real.pi / (↑m * ↑χ.order + 2)) (h0 : 0 ≤ β)
  (h1 : β ≤ α) :
  ∃ (a : ℝ) (b : ℝ),
    a = Real.sin (α - β) / Real.sin α ∧
      b = Real.sin β / Real.sin α ∧
        0 ≤ a ∧
          0 ≤ b ∧
            (β < α → 0 < a) ∧
              (0 < β → 0 < b) ∧
                (ROTCM.rotL B β) x = a • x + b • (ROTCM.rotL B α) x ∧
                  Finset.image (FUSSRED.Cop.mk false) s ∪ Finset.image (FUSSRED.Cop.mk true) s ∈ Φ ∧
                    (ROTCM.rotL B β) x =
                        ∑ v ∈ s, (a * l v) • FUSSRAY.ray χ m false v + ∑ v ∈ s, (b * l v) • FUSSRAY.ray χ m true v ∧
                      ∀ (r : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)),
                        (∀ c ∈ Φ,
                            ∀ (k : FUSSRED.Cop Bool (FUSS.FussVtx B) → ℝ),
                              (∀ p ∈ c, 0 ≤ k p) →
                                r (∑ p ∈ c, k p • FUSSRAY.ray χ m p.cp p.vx) =
                                  ∑ p ∈ c with p.cp = false, k p • FUSSRAY.ray χ m p.cp p.vx) →
                          r ((ROTCM.rotL B β) x) = a • x
```

```text
'MilnorFibres.RotationArcs.arc' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `FANONE.IsFan cs χ m Φ` (named `hΦ`)
  - `s ∈ P1OF.cpfL cs χ m` (named `hs`)
  - `∀ v ∈ s, 0 ≤ l v` (named `hl`)
  - `x = ∑ v ∈ s, l v • FUSSRAY.ray χ m false v` (named `hx`)
  - `α = Real.pi / (↑m * ↑χ.order + 2)` (named `hα`)
  - `0 ≤ β` (named `h0`)
  - `β ≤ α` (named `h1`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`LEVONE.eta`](VERIFY-DEFINITIONS.md#def-levone-eta), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`LEVONE.Cone`](VERIFY-DEFINITIONS.md#def-levone-cone), [`MilnorFibres.LevelOneFree.Main`](VERIFY.md#def-milnorfibres-levelonefree-main), [`MilnorFibres.LevelOneRankTwo.f`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-leveloneranktwo-f), [`MilnorFibres.LevelOneRankTwo.ze`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-leveloneranktwo-ze), [`MilnorFibres.LevelOneRankTwo.ev`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-leveloneranktwo-ev), [`MilnorFibres.LevelOneRankTwo.c`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-leveloneranktwo-c), [`TWM.fundW`](VERIFY.md#def-twm-fundw), [`MilnorFibres.LevelOneSteps.rv`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-levelonesteps-rv), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MilnorFibres.LevelOneSteps.pt`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-levelonesteps-pt), [`FUSSRED.Cop`](VERIFY.md#def-fussred-cop), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`F74.IsCompleteFan`](VERIFY.md#def-f74-iscompletefan), [`FUSSRED.Cop.linearOrder`](VERIFY.md#def-fussred-cop-linearorder), [`FUSSRAY.ray`](VERIFY.md#def-fussray-ray), [`P1OF.cpfL`](VERIFY.md#def-p1of-cpfl), [`F16.verts`](VERIFY.md#def-f16-verts), [`FUSS.FussVtx.linearOrder`](VERIFY.md#def-fuss-fussvtx-linearorder), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`F74.coneOf`](VERIFY.md#def-f74-coneof), [`ROTCM.rotL`](VERIFY.md#def-rotcm-rotl), [`FUSSRAY.cj`](VERIFY.md#def-fussray-cj), [`R3EVEN.fuR`](VERIFY.md#def-r3even-fur), [`FUSSRED.S12`](VERIFY.md#def-fussred-s12), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`MILROT.fxS`](VERIFY.md#def-milrot-fxs), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`N3REC.Fx`](VERIFY.md#def-n3rec-fx), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`P7C55S.SphereWedge`](VERIFY.md#def-p7c55s-spherewedge), [`P7C55S.sphereWedgeTop`](VERIFY.md#def-p7c55s-spherewedgetop), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`VIII11M.Cp`](VERIFY.md#def-viii11m-cp), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.StrongRetraction.IsSDR`](VERIFY.md#def-milnorfibres-strongretraction-issdr), [`MilnorFibres.Criterion.CpfCore`](VERIFY.md#def-milnorfibres-criterion-cpfcore), [`MilnorFibres.EmbeddedRetract.al`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-embeddedretract-al), [`LEVONE.rt0`](VERIFY-DEFINITIONS.md#def-levone-rt0), [`FANONE.IsFan`](VERIFY-DEFINITIONS.md#def-fanone-isfan).

### 9.4, proposition

Heading in `CORRESPONDENCE.md`: Proposition 9.4

**Printed text.**

> Let $m=1$, and let $W$ be of type $B_n$ with $n\ge79$ or of type $D_n$ with $n\ge80$. Then no $W$-invariant form of degree $h+2$ has positive real part on $C_1\setminus\{0\}$. So for these groups the hypothesis of Remark 9.3 does not hold with $\Psi=\id$.

**Status:** proved. **Assumptions:** none.

`LVONEID.no_form`, file `MilnorFibres/ShortProofs/LevelOneIdentity.lean`

```lean
theorem LVONEID.no_form :
  (∀ (n : ℕ),
      79 ≤ n →
        ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
          (χ : F16.Bicolouring cs),
          ¬∃ (f : MvPolynomial (Fin n) ℂ),
              LEVONE.IsInv cs (χ.order + 2) f ∧ ∀ z ∈ LEVONE.Cone χ 1, z ≠ 0 → 0 < ((MvPolynomial.eval z) f).re) ∧
    ∀ (n : ℕ),
      80 ≤ n →
        ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
          (χ : F16.Bicolouring cs),
          ¬∃ (f : MvPolynomial (Fin n) ℂ),
              LEVONE.IsInv cs (χ.order + 2) f ∧ ∀ z ∈ LEVONE.Cone χ 1, z ≠ 0 → 0 < ((MvPolynomial.eval z) f).re
```

```text
'LVONEID.no_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LEVONE.IsInv`](VERIFY-DEFINITIONS.md#def-levone-isinv), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`LEVONE.Cone`](VERIFY-DEFINITIONS.md#def-levone-cone), [`TYPED.coxD`](VERIFY.md#def-typed-coxd).

### 10.1 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 10.1

**Printed text.**

> If $-1\in W$, then $D$ is even and $(-1,-1)\in G$ acts on $\VC$ as the identity. Then $s(-1,-1)$ is an automorphism of $P$ other than $1$ that fixes each class of realizations.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.TrivialActions.minus_one_fixes`, file `MilnorFibres/ShortProofs/TrivialActions.lean`

```lean
theorem MilnorFibres.TrivialActions.minus_one_fixes {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {w : W}
  (hw : ∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) w) v = -v) :
  Even (m * χ.order + 2) ∧
    ∃ (ζ : ↥(rootsOfUnity (m * χ.order + 2) ℂ)),
      ↑↑ζ = -1 ∧
        (∀ (z : B → ℂ), CONN.gw cs (m * χ.order + 2) w ζ • z = z) ∧
          ∀ {d : ℕ} {V : Type} {v : V → Fin d → ℝ} (s : MILROT.GG cs (m * χ.order + 2) ≃* ↥(PT4.Grp.combAut v)),
            (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q),
                ∃ (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev),
                  ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) →
              s (CONN.gw cs (m * χ.order + 2) w ζ) ≠ 1 ∧
                ∀ (c : PT4.G.Cls v), s (CONN.gw cs (m * χ.order + 2) w ζ) • c = c
```

```text
'MilnorFibres.TrivialActions.minus_one_fixes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) w) v = -v` (named `hw`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`CONN.gw`](VERIFY.md#def-conn-gw), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

### 10.2 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 10.2

**Printed text.**

> Theorem 10.2 applies to the polytopes of Theorem 10.1 of dimension $d_0=d$. For them $\M(P_H)$ is homeomorphic to the set $\{Q=1\}^H$ of the fixed points of $H$ in the Milnor fibre, and for $m\ge2$ it is homotopy equivalent to $|\CPF^{(m)}(W)|^H$.

**Status:** proved. **Assumptions:** none.

`CONN.fibre_diagram`, file `Library/MilnorLevels/FibreDiagram.lean`

```lean
theorem CONN.fibre_diagram {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (D : ℕ) [Nonempty B] (hD : D ≠ 0) {d₁ : ℕ} (hd : 4 ≤ d₁) (hdim : CONN.DimOK cs d₁)
  {I : Type} [Finite I] {q : I → Fin d₁ → ℝ} (hq : PU6.IsPolytope q) (s₁ : MILROT.GG cs D ≃* ↥(PT4.Grp.combAut q))
  (N : ℕ) :
  ∃ (x : (K : CONN.Sb q) → CONN.Nod N K),
    (∀ (K : CONN.Sb q),
        Nonempty (CONN.Fcs N K (fun (H : CONN.Sb q) (x_1 : Nat.card ↥↑H < Nat.card ↥↑K) ↦ x H) (x K))) ∧
      ∀ (X : Type) [inst : TopologicalSpace X] [inst_1 : MulAction (MILROT.GG cs D) X],
        N3REC.GEquiv (MILROT.GG cs D) X (PT4.G.Cls q) →
          ∀ (K : CONN.Sb q),
            Nonempty
              (ContinuousMap.HomotopyEquiv (PT4.G.Cls (x K).v)
                { y : X // ∀ (h : MILROT.GG cs D), s₁ h ∈ ↑K → h • y = y })
```

```text
'CONN.fibre_diagram' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Nonempty B` (instance)
  - `D ≠ 0` (named `hD`)
  - `4 ≤ d₁` (named `hd`)
  - `CONN.DimOK cs d₁` (named `hdim`)
  - `Finite I` (instance)
  - `PU6.IsPolytope q` (named `hq`)

`CONN.Small.fixed_shapes`, file `MilnorFibres/ShortProofs/FixedShapes.lean`

```lean
theorem CONN.Small.fixed_shapes {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {d : ℕ}
  (hd : 4 ≤ d) (hdim : CONN.DimOK cs d) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : MILROT.GG cs (m * χ.order + 2) ≃* ↥(PT4.Grp.combAut v)),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        (∀ (F : MvPolynomial B ℂ) (hF : MILROT.IsGood cs (m * χ.order + 2) F),
            ∃ (Θ : PT4.G.Cls v ≃ₜ ↥hF.Lev),
              ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
          ∃ (x :
            (K : CONN.Small.Q fun (x : CONN.Sb v) ↦ True) →
              CONN.Small.Nod N (fun (K : CONN.Sb v) ↦ CONN.Small.len ↑K) ↑K),
            (∀ (K : CONN.Small.Q fun (x : CONN.Sb v) ↦ True),
                Nonempty
                  (CONN.Small.Fcs N (fun (K : CONN.Sb v) ↦ CONN.Small.len ↑K) K
                    (fun (H : CONN.Small.Q fun (x : CONN.Sb v) ↦ True) (x_1 : Nat.card ↥↑↑H < Nat.card ↥↑↑K) ↦ x H)
                    (x K))) ∧
              ∀ (K : CONN.Small.Q fun (x : CONN.Sb v) ↦ True),
                (∀ (F : MvPolynomial B ℂ) (hF : MILROT.IsGood cs (m * χ.order + 2) F) (Θ : PT4.G.Cls v ≃ₜ ↥hF.Lev),
                    (∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) →
                      ∃ (E :
                        PT4.G.Cls (x K).v ≃ₜ
                          { z : ↥hF.Lev // ∀ (g : MILROT.GG cs (m * χ.order + 2)), s g ∈ ↑↑K → g • z = z }),
                        ∀ (c : PT4.G.Cls (x K).v), ↑(E c) = Θ ((x K).res c)) ∧
                  (2 ≤ m →
                    ∀ (b : Bool),
                      ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (hr : MILROT.IsRot χ m b a),
                        Nonempty
                          (ContinuousMap.HomotopyEquiv (PT4.G.Cls (x K).v)
                            { y : HXP3T95HT.R (MILROT.Kx χ m) //
                              ∀ (g : MILROT.GG cs (m * χ.order + 2)), s g ∈ ↑↑K → g • y = y }))
```

```text
'CONN.Small.fixed_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `4 ≤ d` (named `hd`)
  - `CONN.DimOK cs d` (named `hdim`)

Definitions of the project in these statements: [`CONN.DimOK`](VERIFY.md#def-conn-dimok), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`CONN.Sb`](VERIFY.md#def-conn-sb), [`CONN.Nod`](VERIFY.md#def-conn-nod), [`CONN.Fcs`](VERIFY.md#def-conn-fcs), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`N3REC.GEquiv`](VERIFY.md#def-n3rec-gequiv), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`CONN.viaS`](VERIFY.md#def-conn-vias), [`CONN.dm`](VERIFY.md#def-conn-dm), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`CONN.Small.Q`](VERIFY.md#def-conn-small-q), [`CONN.Small.Nod`](VERIFY.md#def-conn-small-nod), [`CONN.Small.len`](VERIFY.md#def-conn-small-len), [`CONN.Small.Fcs`](VERIFY.md#def-conn-small-fcs), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord).

### 10.2 (after), text

Heading in `CORRESPONDENCE.md`: Text after Theorem 10.2: the second marked face

**Printed text.**

> If $K\ne1$ is a proper subgroup of $H$, then $P_H$ has a marked face of the type of $P_K$, and $P_K$ has one of the type of $P$. This gives a face of $P_H$ of the type of $P$, but by (4) it is not one of the faces in (2), although for a suitable $g$ the restriction maps are the same.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.MarkedFaceText.second_face`, file `MilnorFibres/ShortProofs/MarkedFaceText.lean`

```lean
theorem MilnorFibres.MarkedFaceText.second_face {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ} [Finite I] [Nonempty I]
  (x : (K : CONN.Sb q) → CONN.Nod N K)
  (F : (K : CONN.Sb q) → CONN.Fcs N K (fun (H : CONN.Sb q) (x_1 : Nat.card ↥↑H < Nat.card ↥↑K) ↦ x H) (x K))
  (K H : CONN.Sb q) (a : CONN.Arr K H) (g : ↥(PT4.Grp.combAut q)) :
  (PT4.Mp.IsRes q (x H).v (fun (i : I) ↦ (F H).e K a ((F K).e0 g i)) fun (c : PT4.G.Cls (x H).v) ↦
      (↑a * g)⁻¹ • (x H).res c) ∧
    (PT4.Mp.IsRes q (x H).v ((F H).e0 (↑a * g)) fun (c : PT4.G.Cls (x H).v) ↦ (↑a * g)⁻¹ • (x H).res c) ∧
      ∀ (g' : ↥(PT4.Grp.combAut q)),
        Disjoint (Set.range ((F H).e0 g')) (Set.range fun (i : I) ↦ (F H).e K a ((F K).e0 g i)) ∧
          (Set.range fun (i : I) ↦ (F H).e K a ((F K).e0 g i)) ≠ Set.range ((F H).e0 g')
```

```text
'MilnorFibres.MarkedFaceText.second_face' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `Nonempty I` (instance)

`MilnorFibres.MarkedFaceText.second_face_one`, file `MilnorFibres/ShortProofs/MarkedFaceText.lean`

```lean
theorem MilnorFibres.MarkedFaceText.second_face_one {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ} [Finite I] [Nonempty I]
  (x : (K : CONN.Sb q) → CONN.Nod N K)
  (F : (K : CONN.Sb q) → CONN.Fcs N K (fun (H : CONN.Sb q) (x_1 : Nat.card ↥↑H < Nat.card ↥↑K) ↦ x H) (x K))
  (K H : CONN.Sb q) (hKH : ↑K < ↑H) :
  ∃ (ε : I → (x H).V),
    (∃ (e₁ : (x K).V → (x H).V) (e₀ : I → (x K).V) (ρ₁ : PT4.G.Cls (x H).v → PT4.G.Cls (x K).v),
        PT4.Mp.IsRes (x K).v (x H).v e₁ ρ₁ ∧ PT4.Mp.IsRes q (x K).v e₀ (x K).res ∧ ε = e₁ ∘ e₀) ∧
      PT4.Mp.IsRes q (x H).v ε (x H).res ∧
        (∀ (g : ↥(PT4.Grp.combAut q)), Set.range ε ≠ Set.range ((F H).e0 g)) ∧
          ∃ (g : ↥(PT4.Grp.combAut q)), PT4.Mp.IsRes q (x H).v ((F H).e0 g) (x H).res
```

```text
'MilnorFibres.MarkedFaceText.second_face_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `Nonempty I` (instance)
  - `↑K < ↑H` (named `hKH`)

`MilnorFibres.MarkedFaceText.res_comp`, file `MilnorFibres/ShortProofs/MarkedFaceText.lean`

```lean
theorem MilnorFibres.MarkedFaceText.res_comp {I J V : Type} [Finite V] {r s d : ℕ} {q : I → Fin r → ℝ} {p : J → Fin s → ℝ}
  {v : V → Fin d → ℝ} {ε : I → J} {e : J → V} {ρ : PT4.G.Cls p → PT4.G.Cls q} {ρ' : PT4.G.Cls v → PT4.G.Cls p}
  (h : PT4.Mp.IsRes q p ε ρ) (h' : PT4.Mp.IsRes p v e ρ') :
  PT4.Mp.IsRes q v (fun (i : I) ↦ e (ε i)) fun (c : PT4.G.Cls v) ↦ ρ (ρ' c)
```

```text
'MilnorFibres.MarkedFaceText.res_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite V` (instance)
  - `PT4.Mp.IsRes q p ε ρ` (named `h`)
  - `PT4.Mp.IsRes p v e ρ'` (named `h'`)

Definitions of the project in these statements: [`CONN.Sb`](VERIFY.md#def-conn-sb), [`CONN.Nod`](VERIFY.md#def-conn-nod), [`CONN.Fcs`](VERIFY.md#def-conn-fcs), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`CONN.Arr`](VERIFY.md#def-conn-arr), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres), [`CONN.dm`](VERIFY.md#def-conn-dm).

### 10.3 (after), text

Heading in `CORRESPONDENCE.md`: Text after Corollary 10.3

**Printed text.**

> The subgroup $W_X$ acts trivially on $\M(P_X)$. The elements $(w,z)$ of the group that act trivially are those for which $w$ is the scalar $z^{-1}$ on $X$, so $z=\pm1$, and $W_X\times1$ has index one or two in this subgroup.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.TrivialActions.parabolic_trivial`, file `MilnorFibres/ShortProofs/TrivialActions.lean`

```lean
theorem MilnorFibres.TrivialActions.parabolic_trivial {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {D : ℕ} {X : Submodule ℝ (B →₀ ℝ)} {Q : MvPolynomial B ℂ} {N : ℕ} [NeZero D]
  (hQ : MILROT.IsGood cs D Q) (hX : CONN.IsFlatX cs X) (hX0 : X ≠ ⊥) (x : CONN.ParP Q cs D N X) :
  (∀ (u : ↥(MilnorFibres.TrivialActions.Nm cs X)), ↑u ∈ CONN.WX cs X → ∀ (c : PT4.G.Cls x.v), x.s (u, 1) • c = c) ∧
    (∀ (u : ↥(MilnorFibres.TrivialActions.Nm cs X)) (ζ : ↥(rootsOfUnity D ℂ)),
        (∀ (c : PT4.G.Cls x.v), x.s (u, ζ) • c = c) ↔ ∀ z ∈ CONN.XC X, (LINEZ.gC cs ↑u) z = (↑↑ζ)⁻¹ • z) ∧
      (∀ (u : ↥(MilnorFibres.TrivialActions.Nm cs X)) (ζ : ↥(rootsOfUnity D ℂ)),
          (∀ (c : PT4.G.Cls x.v), x.s (u, ζ) • c = c) → ↑↑ζ = 1 ∨ ↑↑ζ = -1) ∧
        MilnorFibres.TrivialActions.WX1 cs D X ≤ MilnorFibres.TrivialActions.Triv x ∧
          ((MilnorFibres.TrivialActions.WX1 cs D X).relIndex (MilnorFibres.TrivialActions.Triv x) = 1 ∨
            (MilnorFibres.TrivialActions.WX1 cs D X).relIndex (MilnorFibres.TrivialActions.Triv x) = 2)
```

```text
'MilnorFibres.TrivialActions.parabolic_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `NeZero D` (instance)
  - `MILROT.IsGood cs D Q` (named `hQ`)
  - `CONN.IsFlatX cs X` (named `hX`)
  - `X ≠ ⊥` (named `hX0`)

Definitions of the project in these statements: [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`CONN.IsFlatX`](VERIFY.md#def-conn-isflatx), [`CONN.ParP`](VERIFY.md#def-conn-parp), [`MilnorFibres.TrivialActions.Nm`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-trivialactions-nm), [`CONN.WX`](VERIFY.md#def-conn-wx), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`CONN.XC`](VERIFY.md#def-conn-xc), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.TrivialActions.WX1`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-trivialactions-wx1), [`MilnorFibres.TrivialActions.Triv`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-trivialactions-triv).

### 10.4, example

Heading in `CORRESPONDENCE.md`: Example 10.4

**Printed text.**

> Let $W=\mathfrak S_3$ and $m=2$ as in Example 1.3. Then $n=2$, $-1\notin W$ and $D=8$. By Theorem 10.1 there is a $4$-polytope $P$ with exactly $48$ automorphisms, $\Aut(P)\cong\mathfrak S_3\times\mu_8$, whose shape space $\M(P)$ is the surface of genus $21$ with $8$ punctures (Example 1.3), up to homeomorphism. The graph $\CPF^{(2)}(\mathfrak S_3)$ is equivariantly homotopy equivalent to it. The space $\M_0(P)$ is an open annulus: with the coordinate $t$ of Example 1.3 it is the quotient by $\mathfrak S_3$ of the sphere without the $8$ zeros of the form, which are two orbits, and the quotient of the sphere is a sphere.
>
> A subgroup $H\ne1$ has fixed points in the surface only if it is generated by $(r,1)$ or $(r,-1)$ for a reflection $r$. Indeed $(w,\zeta)$ fixes a point other than $0$ if and only if $\zeta^{-1}$ is an eigenvalue of $w$, the eigenvalues of the rotations of order three are not in $\mu_8$, and the product of two different reflections is such a rotation. For each of the six subgroups the fixed space is a line, on which the form is a multiple of the eighth power of a coordinate. So there are $8$ fixed points. The normaliser is $\{1,r\}\times\mu_8$ with $16$ elements, and it permutes the $8$ points transitively. Hence Theorem 10.2 gives a $5$-polytope $P_H$ with a facet of the type of $P$, with exactly $16$ automorphisms, and with exactly $8$ classes of realizations with names and one class without names. The restriction to the facet takes the $8$ classes to the $8$ points of the surface that $H$ fixes.

**Status:** proved relative to a cited hypothesis. **Assumptions:** none, but genus_twentyone, closed_surface and the clause on the genus in one_polytope: the degree-genus formula for smooth plane curves: Hitchin, lecture notes Algebraic Curves (2009), Theorem 23, with Hatcher, Algebraic Topology, Example 2.36 (DegreeGenus).

`MilnorFibres.TypeATwo.example_shapes`, file `MilnorFibres/ShortProofs/ShapesOfSThree.lean`

```lean
theorem MilnorFibres.TypeATwo.example_shapes {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {a b : B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hB : ∀ (i : B), i = a ∨ i = b)
  (h3 : M.M a b = 3) (N : ℕ) :
  Fintype.card B = 2 ∧
    Nat.card W = 6 ∧
      (∀ (w : W), ¬∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) w) v = -v) ∧
        2 * χ.order + 2 = 8 ∧
          MilnorFibres.TypeATwo.Statement cs (2 * χ.order + 2) N
            fun (X : Type) (x : TopologicalSpace X) (x_1 : MulAction (MILROT.GG cs (2 * χ.order + 2)) X) ↦
            ∀ (t : Bool),
              ∃ (A : MulAction (MILROT.GG cs (2 * χ.order + 2)) (MILROT.VT χ 2)) (h : MILROT.IsRot χ 2 t A),
                MILROT.CpfEquiv χ 2 A h.inv X
```

```text
'MilnorFibres.TypeATwo.example_shapes' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.SphereQuotient.annulus_over_sphere`, file `MilnorFibres/ShortProofs/SphereQuotient.lean`

```lean
theorem MilnorFibres.SphereQuotient.annulus_over_sphere {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W)
  (h3 : M.M a b = 3) :
  (∀ (w : W) (z : B → ℂ),
      z ≠ 0 →
        SMul.smul w (MilnorFibres.RankTwoQuotient.ratio ((MilnorFibres.TypeATwo.T hB hab) z)) =
          MilnorFibres.RankTwoQuotient.ratio ((MilnorFibres.TypeATwo.T hB hab) ((LINEZ.gC cs w) z))) ∧
    (MILROT.IsGood cs 8 (MilnorFibres.TypeATwo.Q0 a b) ∧
        (∀ (z : B → ℂ),
            z ≠ 0 →
              ((MvPolynomial.eval z) (MilnorFibres.TypeATwo.Q0 a b) = 0 ↔
                MilnorFibres.RankTwoQuotient.ratio ((MilnorFibres.TypeATwo.T hB hab) z) ∈
                  MilnorFibres.RankTwoQuotient.Zer)) ∧
          MilnorFibres.RankTwoQuotient.Zer.ncard = 8 ∧
            ∃ (t : ℂ),
              t ^ 3 = -2 ∧
                MilnorFibres.RankTwoQuotient.Zer =
                    {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑0 = s} ∪
                      {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑t = s} ∧
                  Disjoint {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑0 = s}
                    {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑t = s}) ∧
      (Nonempty (MilnorFibres.SphereQuotient.SQ hB hab cs Set.univ ≃ₜ OnePoint ℂ) ∧
          Nonempty (OnePoint ℂ ≃ₜ ↑(Metric.sphere 0 1))) ∧
        (∃ (E :
            PT4.Cor.Orb (MILROT.GG cs 8) ↥(MilnorFibres.TypeATwo.good_Q0 hB hab h3).Lev ≃ₜ
              MilnorFibres.SphereQuotient.SQ hB hab cs MilnorFibres.RankTwoQuotient.Zerᶜ),
            ∀ (z : ↥(MilnorFibres.TypeATwo.good_Q0 hB hab h3).Lev),
              ∃ (s : ↑MilnorFibres.RankTwoQuotient.Zerᶜ),
                ↑s = ↑(((MilnorFibres.TypeATwo.T hB hab) ↑z).1 / ((MilnorFibres.TypeATwo.T hB hab) ↑z).2) ∧
                  E
                      (Quot.mk
                        (fun (y y' : ↥(MilnorFibres.TypeATwo.good_Q0 hB hab h3).Lev) ↦
                          ∃ (g : MILROT.GG cs 8), g • y = y')
                        z) =
                    Quot.mk (fun (s s' : ↑MilnorFibres.RankTwoQuotient.Zerᶜ) ↦ ∃ (w : W), SMul.smul w ↑s = ↑s') s) ∧
          Nonempty
            (MilnorFibres.SphereQuotient.SQ hB hab cs MilnorFibres.RankTwoQuotient.Zerᶜ ≃ₜ MilnorFibres.TypeATwo.Ann)
```

```text
'MilnorFibres.SphereQuotient.annulus_over_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.PuncturedSurface.surface`, file `MilnorFibres/ShortProofs/PuncturedSurface.lean`

```lean
theorem MilnorFibres.PuncturedSurface.surface {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b)
  (h3 : M.M a b = 3) :
  (∃ (Q : MvPolynomial B ℝ), MILROT.IsGood cs 8 ((MvPolynomial.map (algebraMap ℝ ℂ)) Q)) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs 8 Q),
      (∃ (E :
          ↥hQ.Lev ≃ₜ
            { z : MilnorFibres.RankTwoForm.V2 //
              (MvPolynomial.eval z) ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q) = 1 }),
          ∀ (z : ↥hQ.Lev), ↑(E z) 0 = ↑z a ∧ ↑(E z) 1 = ↑z b) ∧
        (∀ (x : Fin 3 → ℂ),
            (MvPolynomial.eval x)
                (MilnorFibres.RankTwoForm.curve 8
                  ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q)) =
              (MvPolynomial.eval ![x 0, x 1]) ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q) -
                x 2 ^ 8) ∧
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
              (8 - 1) * (8 - 2) / 2 = 21 ∧
                (MilnorFibres.RankTwoForm.zeros
                        ((MvPolynomial.rename ⇑(MilnorFibres.PuncturedSurface.nd hB hab)) Q)).ncard =
                    8 ∧
                  49 = 2 * 21 + 8 - 1 ∧ Nonempty (ContinuousMap.HomotopyEquiv (↥hQ.Lev) (N3REC.Wdg 49 1))
```

```text
'MilnorFibres.PuncturedSurface.surface' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.GenusOfSurface.genus_twentyone`: see its first entry in this part of the guide.

`MilnorFibres.ShapeQuotientSphere.shape_quotient`, file `MilnorFibres/ShortProofs/ShapeQuotientSphere.lean`

```lean
theorem MilnorFibres.ShapeQuotientSphere.shape_quotient {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (h3 : M.M a b = 3) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : MILROT.GG cs 8 ≃* ↥(PT4.Grp.combAut v)),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        Nat.card ↥(PT4.Grp.combAut v) = 48 ∧
          (∃ (Θ : PT4.G.Cls v ≃ₜ ↥(MilnorFibres.TypeATwo.good_Q0 hB hab h3).Lev) (E :
              PT4.G.Cls0 v ≃ₜ MilnorFibres.SphereQuotient.SQ hB hab cs MilnorFibres.RankTwoQuotient.Zerᶜ),
              (∀ (g : MILROT.GG cs 8) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
                ∀ (w : PT4.G.Real v),
                  ∃ (t : ↑MilnorFibres.RankTwoQuotient.Zerᶜ),
                    ↑t =
                        ↑(((MilnorFibres.TypeATwo.T hB hab) ↑(Θ (PT4.G.cl w))).1 /
                            ((MilnorFibres.TypeATwo.T hB hab) ↑(Θ (PT4.G.cl w))).2) ∧
                      E (PT4.G.cl0 w) =
                        Quot.mk (fun (s s' : ↑MilnorFibres.RankTwoQuotient.Zerᶜ) ↦ ∃ (w : W), SMul.smul w ↑s = ↑s')
                          t) ∧
            Nonempty (PT4.G.Cls0 v ≃ₜ MilnorFibres.TypeATwo.Ann)
```

```text
'MilnorFibres.ShapeQuotientSphere.shape_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.ClosedSurface.closed_surface`: see its first entry in this part of the guide.

`MilnorFibres.OnePolytope.one_polytope`, file `MilnorFibres/ShortProofs/OnePolytope.lean`

```lean
theorem MilnorFibres.OnePolytope.one_polytope {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {a b : B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b)
  (h3 : M.M a b = 3) (N : ℕ) :
  (Fintype.card B = 2 ∧
      Nat.card W = 6 ∧
        (∀ (w : W), ¬∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) w) v = -v) ∧
          2 * χ.order + 2 = 8) ∧
    ((∀ (z : B → ℂ),
          z ≠ 0 →
            ((MvPolynomial.eval z) (MilnorFibres.TypeATwo.Q0 a b) = 0 ↔
              MilnorFibres.RankTwoQuotient.ratio ((MilnorFibres.TypeATwo.T hB hab) z) ∈
                MilnorFibres.RankTwoQuotient.Zer)) ∧
        MilnorFibres.RankTwoQuotient.Zer.ncard = 8 ∧
          (∃ (t : ℂ),
              t ^ 3 = -2 ∧
                MilnorFibres.RankTwoQuotient.Zer =
                    {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑0 = s} ∪
                      {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑t = s} ∧
                  Disjoint {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑0 = s}
                    {s : OnePoint ℂ | ∃ (w : W), SMul.smul w ↑t = s}) ∧
            Nonempty (MilnorFibres.SphereQuotient.SQ hB hab cs Set.univ ≃ₜ OnePoint ℂ) ∧
              Nonempty (OnePoint ℂ ≃ₜ ↑(Metric.sphere 0 1))) ∧
      ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : MILROT.GG cs (2 * χ.order + 2) ≃* ↥(PT4.Grp.combAut v)),
        N < Fintype.card V ∧
          PU6.IsPolytope v ∧
            MilnorFibres.OnePolytope.Clauses hB hab cs (2 * χ.order + 2) N
              (fun (X : Type) (x : TopologicalSpace X) (x_1 : MulAction (MILROT.GG cs (2 * χ.order + 2)) X) ↦
                ∀ (t : Bool),
                  ∃ (A : MulAction (MILROT.GG cs (2 * χ.order + 2)) (MILROT.VT χ 2)) (h : MILROT.IsRot χ 2 t A),
                    MILROT.CpfEquiv χ 2 A h.inv X)
              v s
```

```text
'MilnorFibres.OnePolytope.one_polytope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- **Published theorem, assumed and not proved here:** `MilnorFibres.GenusOfSurface.DegreeGenus`. Source: the genus of a smooth plane curve: N. Hitchin, lecture notes *Algebraic Curves* (2009), Theorem 23, with A. Hatcher, *Algebraic Topology*, Example 2.36.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.TypeATwo.isRefl_iff`: see its first entry in this part of the guide.

`MilnorFibres.TypeATwo.rf_rf`, file `MilnorFibres/ShortProofs/TypeATwo.lean`

```lean
theorem MilnorFibres.TypeATwo.rf_rf {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {a b : B} {hB : ∀ (i : B), i = a ∨ i = b} {hab : a ≠ b} {cs : CoxeterSystem M W} {w w' : W} {ξ η : ℂ}
  (h : MilnorFibres.TypeATwo.Rf hB hab cs w ξ) (h' : MilnorFibres.TypeATwo.Rf hB hab cs w' η) :
  MilnorFibres.TypeATwo.Rt hB hab cs (w * w') (ξ * η⁻¹)
```

```text
'MilnorFibres.TypeATwo.rf_rf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `MilnorFibres.TypeATwo.Rf hB hab cs w ξ` (named `h`)
  - `MilnorFibres.TypeATwo.Rf hB hab cs w' η` (named `h'`)

`MilnorFibres.TypeATwo.product_of_two_reflections`, file `MilnorFibres/ShortProofs/ProductOfReflections.lean`

```lean
theorem MilnorFibres.TypeATwo.product_of_two_reflections {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {a b : B} {hB : ∀ (i : B), i = a ∨ i = b} {hab : a ≠ b} {cs : CoxeterSystem M W}
  (h3 : M.M a b = 3) {r r' : W} (hr : cs.IsReflection r) (hr' : cs.IsReflection r') (hne : r ≠ r') :
  orderOf (r * r') = 3 ∧
    ∃ (ε : ℂ),
      ε ^ 3 = 1 ∧
        ε ≠ 1 ∧
          ∀ (z : B → ℂ),
            (MilnorFibres.TypeATwo.T hB hab) ((LINEZ.gC cs (r * r')) z) =
              (ε * ((MilnorFibres.TypeATwo.T hB hab) z).1, ε⁻¹ * ((MilnorFibres.TypeATwo.T hB hab) z).2)
```

```text
'MilnorFibres.TypeATwo.product_of_two_reflections' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)
  - `cs.IsReflection r` (named `hr`)
  - `cs.IsReflection r'` (named `hr'`)
  - `r ≠ r'` (named `hne`)

`MilnorFibres.TypeATwo.fix_type`, file `MilnorFibres/ShortProofs/TypeATwo.lean`

```lean
theorem MilnorFibres.TypeATwo.fix_type {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {a b : B} {hB : ∀ (i : B), i = a ∨ i = b} {hab : a ≠ b} {cs : CoxeterSystem M W} (h3 : M.M a b = 3) {w : W} {ζ : ℂ}
  (hζ : ζ ^ 8 = 1) {z : B → ℂ} (hz : z ≠ 0) (h : ζ • (LINEZ.gC cs w) z = z) :
  w = 1 ∧ ζ = 1 ∨
    ∃ (ξ : ℂ),
      ξ ^ 3 = 1 ∧
        MilnorFibres.TypeATwo.Rf hB hab cs w ξ ∧
          (ζ = 1 ∨ ζ = -1) ∧
            ((MilnorFibres.TypeATwo.T hB hab) z).2 ≠ 0 ∧
              ((MilnorFibres.TypeATwo.T hB hab) z).1 = ζ * ξ * ((MilnorFibres.TypeATwo.T hB hab) z).2
```

```text
'MilnorFibres.TypeATwo.fix_type' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `M.M a b = 3` (named `h3`)
  - `ζ ^ 8 = 1` (named `hζ`)
  - `z ≠ 0` (named `hz`)
  - `ζ • (LINEZ.gC cs w) z = z` (named `h`)

Definitions of the project in these statements: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MilnorFibres.TypeATwo.Statement`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-statement), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.IsRot`](VERIFY.md#def-milrot-isrot), [`MILROT.CpfEquiv`](VERIFY.md#def-milrot-cpfequiv), [`MilnorFibres.SphereQuotient.sphereAct`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-spherequotient-sphereact), [`MilnorFibres.RankTwoQuotient.ratio`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-ratio), [`MilnorFibres.RankTwoQuotient.V2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.TypeATwo.T`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-t), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MilnorFibres.TypeATwo.Q0`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-q0), [`MilnorFibres.RankTwoQuotient.Zer`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-zer), [`MilnorFibres.SphereQuotient.SQ`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-spherequotient-sq), [`PT4.Cor.Orb`](VERIFY.md#def-pt4-cor-orb), [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.TypeATwo.Ann`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-ann), [`MilnorFibres.RankTwoForm.V2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-v2), [`MilnorFibres.PuncturedSurface.nd`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-puncturedsurface-nd), [`MilnorFibres.RankTwoForm.curve`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-curve), [`MilnorFibres.RankTwoForm.zeros`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoform-zeros), [`N3REC.Wdg`](VERIFY.md#def-n3rec-wdg), [`TopCat.sphereWedge`](VERIFY.md#def-topcat-spherewedge), [`MilnorFibres.GenusOfSurface.DegreeGenus`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-degreegenus), [`MilnorFibres.GenusOfSurface.Plane`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-plane), [`MilnorFibres.GenusOfSurface.planeCurve`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-planecurve), [`MilnorFibres.GenusOfSurface.HasGenus`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-hasgenus), [`MilnorFibres.GenusOfSurface.infinity`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-genusofsurface-infinity), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls0`](VERIFY.md#def-pt4-g-cls0), [`PT4.G.instTopologicalSpaceCls0`](VERIFY.md#def-pt4-g-insttopologicalspacecls0), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`PT4.G.Real`](VERIFY.md#def-pt4-g-real), [`PT4.G.cl`](VERIFY.md#def-pt4-g-cl), [`PT4.G.cl0`](VERIFY.md#def-pt4-g-cl0), [`MilnorFibres.ClosedSurface.IsClosedRiemannSurface`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-closedsurface-isclosedriemannsurface), [`MilnorFibres.OnePolytope.Clauses`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-onepolytope-clauses), [`MilnorFibres.TypeATwo.Rf`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-rf), [`MilnorFibres.TypeATwo.Rt`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-typeatwo-rt).

### 10.5, proposition

Heading in `CORRESPONDENCE.md`: Proposition 10.5

**Printed text.**

> Let $P$ be a polytope with a marked facet $e$ of the type of $F$, and let $A$ be a subgroup of $\Aut(P)$ that preserves the set of the vertices of $e$. Then there is an injective homomorphism $\beta\colon A\to\Aut(F)$ such that $a\in A$ takes the vertex $i$ of the list $e$ to its vertex $\beta(a)i$, and $\res_e(ac)=\beta(a)\res_e(c)$ for all $c\in\M(P)$.

**Status:** proved. **Assumptions:** none.

`CONN.kept`, file `Library/MilnorLevels/KeptFacets.lean`

```lean
theorem CONN.kept {I V : Type} [Finite I] [Finite V] {r : ℕ} {q : I → Fin r → ℝ} {v : V → Fin (r + 1) → ℝ} {e : I → V}
  (hv : PU6.IsPolytope v) {res : PT4.G.Cls v → PT4.G.Cls q} (h : PT4.Mp.IsRes q v e res)
  (A : Subgroup ↥(PT4.Grp.combAut v)) (hA : ∀ a ∈ A, ∀ (i : I), ∃ (j : I), ↑a (e i) = e j) :
  ∃ (β : ↥A →* ↥(PT4.Grp.combAut q)),
    Function.Injective ⇑β ∧
      (∀ (a : ↥A) (i : I), ↑↑a (e i) = e (↑(β a) i)) ∧ ∀ (a : ↥A) (c : PT4.G.Cls v), res (↑a • c) = β a • res c
```

```text
'CONN.kept' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `PT4.Mp.IsRes q v e res` (named `h`)
  - `∀ a ∈ A, ∀ (i : I), ∃ (j : I), ↑a (e i) = e j` (named `hA`)

Definitions of the project in these statements: [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

### 10.5 (after), text

Heading in `CORRESPONDENCE.md`: Text after Proposition 10.5

**Printed text.**

> Let $K$ be the subgroup of $N_G(H)$ that acts trivially on $\M(P)^H$. Suppose that a polytope has the shape space $\M(P)^H$ with the group $N_G(H)/K$, and that this group preserves a marked facet of the type of $P$ whose restriction map is the inclusion into $\M(P)$. Then $\beta$ takes each element of $N_G(H)/K$ to an element of $G$ that acts on $\M(P)^H$ in the same way, so the action of $N_G(H)/K$ must lift to a homomorphism to $G$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.MarkedFaceText.lift_quotient`, file `MilnorFibres/ShortProofs/MarkedFaceText.lean`

```lean
theorem MilnorFibres.MarkedFaceText.lift_quotient {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {V : Type} [Finite I] [Finite V]
  (H : Subgroup ↥(PT4.Grp.combAut q)) (K : Subgroup ↥(Subgroup.normalizer ↑H)) [K.Normal]
  (hK : ∀ (n : ↥(Subgroup.normalizer ↑H)), n ∈ K ↔ ∀ (y : ↑(MilnorFibres.MarkedFaceText.FixS H)), n • y = y)
  {v : V → Fin (r + 1) → ℝ} {e : I → V} (hv : PU6.IsPolytope v)
  (s : ↥(Subgroup.normalizer ↑H) ⧸ K ≃* ↥(PT4.Grp.combAut v))
  (θ : PT4.G.Cls v ≃ₜ ↑(MilnorFibres.MarkedFaceText.FixS H))
  (hθ : ∀ (n : ↥(Subgroup.normalizer ↑H)) (c : PT4.G.Cls v), θ (s ↑n • c) = n • θ c)
  (h : PT4.Mp.IsRes q v e fun (c : PT4.G.Cls v) ↦ ↑(θ c))
  (hk : ∀ (a : ↥(PT4.Grp.combAut v)) (i : I), ∃ (j : I), ↑a (e i) = e j) :
  ∃ (β : ↥(Subgroup.normalizer ↑H) ⧸ K →* ↥(PT4.Grp.combAut q)),
    Function.Injective ⇑β ∧
      ∀ (n : ↥(Subgroup.normalizer ↑H)) (y : ↑(MilnorFibres.MarkedFaceText.FixS H)), β ↑n • ↑y = ↑n • ↑y
```

```text
'MilnorFibres.MarkedFaceText.lift_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `Finite V` (instance)
  - `K.Normal` (instance)
  - `∀ (n : ↥(Subgroup.normalizer ↑H)), n ∈ K ↔ ∀ (y : ↑(MilnorFibres.MarkedFaceText.FixS H)), n • y = y` (named `hK`)
  - `PU6.IsPolytope v` (named `hv`)
  - `∀ (n : ↥(Subgroup.normalizer ↑H)) (c : PT4.G.Cls v), θ (s ↑n • c) = n • θ c` (named `hθ`)
  - `PT4.Mp.IsRes q v e fun (c : PT4.G.Cls v) ↦ ↑(θ c)` (named `h`)
  - `∀ (a : ↥(PT4.Grp.combAut v)) (i : I), ∃ (j : I), ↑a (e i) = e j` (named `hk`)

`MilnorFibres.MarkedFaceText.lift_action`, file `MilnorFibres/ShortProofs/MarkedFaceText.lean`

```lean
theorem MilnorFibres.MarkedFaceText.lift_action {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {V N' : Type} [Finite I] [Finite V]
  [Group N'] {F : Set (PT4.G.Cls q)} [MulAction N' ↑F] {v : V → Fin (r + 1) → ℝ} {e : I → V} (hv : PU6.IsPolytope v)
  (s : N' ≃* ↥(PT4.Grp.combAut v)) (θ : PT4.G.Cls v ≃ₜ ↑F) (hθ : ∀ (n : N') (c : PT4.G.Cls v), θ (s n • c) = n • θ c)
  (h : PT4.Mp.IsRes q v e fun (c : PT4.G.Cls v) ↦ ↑(θ c))
  (hk : ∀ (a : ↥(PT4.Grp.combAut v)) (i : I), ∃ (j : I), ↑a (e i) = e j) :
  ∃ (β : N' →* ↥(PT4.Grp.combAut q)),
    Function.Injective ⇑β ∧
      (∀ (n : N') (i : I), ↑(s n) (e i) = e (↑(β n) i)) ∧ ∀ (n : N') (y : ↑F), β n • ↑y = ↑(n • y)
```

```text
'MilnorFibres.MarkedFaceText.lift_action' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `Finite V` (instance)
  - `PU6.IsPolytope v` (named `hv`)
  - `∀ (n : N') (c : PT4.G.Cls v), θ (s n • c) = n • θ c` (named `hθ`)
  - `PT4.Mp.IsRes q v e fun (c : PT4.G.Cls v) ↦ ↑(θ c)` (named `h`)
  - `∀ (a : ↥(PT4.Grp.combAut v)) (i : I), ∃ (j : I), ↑a (e i) = e j` (named `hk`)

Definitions of the project in these statements: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MilnorFibres.MarkedFaceText.FixS`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-markedfacetext-fixs), [`MilnorFibres.MarkedFaceText.actN`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-markedfacetext-actn), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres).

### 10.6, example

Heading in `CORRESPONDENCE.md`: Example 10.6

**Printed text.**

> There are a $4$-polytope $P$ with $\Aut(P)$ cyclic of order four and a subgroup $H$ of order two with $\M(P)^H\ne\emptyset$ such that no polytope has the properties just described. Let a generator $g$ of the cyclic group $C_4$ act on the unit sphere $S^3$ of $\C^2$ by $(z,w)\mapsto(-z,\ii w)$. In real coordinates $S^3$ is a basic set and the action is by polynomial maps with rational coefficients. The group $C_4$ embeds in $O(3)$ as a group of rotations. Hence [Projective realization spaces of unlabeled polytopes and equivariant universality, Theorem C] gives a $4$-polytope $P$ with $\Aut(P)\cong C_4$ and an equivariant homeomorphism $\M(P)\to S^3$. Let $H$ be generated by $g^2$, which acts by $(z,w)\mapsto(z,-w)$. Then $\M(P)^H$ is the circle $w=0$, on which $g$ acts by $z\mapsto-z$. So $K=H$, and $N_G(H)/K$ has order two and acts on the circle without fixed points. If there were a polytope as above, then $\beta$ would take the generator of $N_G(H)/K$ to an element of $C_4$ of order at most two. This element is $1$ or $g^2$, and it acts trivially on the circle. This is a contradiction.

**Status:** proved. **Assumptions:** none.

`CONN.Quot4.effective_quotient`, file `MilnorFibres/ShortProofs/EffectiveQuotient.lean`

```lean
theorem CONN.Quot4.effective_quotient (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (x_1 : CONN.Quot4.C4 ≃* ↥(PT4.Grp.combAut v)) (H :
    Subgroup ↥(PT4.Grp.combAut v)),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        Nat.card ↥H = 2 ∧
          Nonempty (CONN.Quot4.Fx H) ∧
            ∀ (U : Type) [Finite U] (u : U → Fin (4 + 1) → ℝ), PU6.IsPolytope u → ¬CONN.Quot4.Kept H u
```

```text
'CONN.Quot4.effective_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.KeptExample.example_c4`, file `MilnorFibres/ShortProofs/KeptExample.lean`

```lean
theorem MilnorFibres.KeptExample.example_c4 :
  ∃ (V : Type) (x : Fintype V) (q : V → Fin 4 → ℝ) (γ : ↥(PT4.Grp.combAut q)) (Θ :
    PT4.G.Cls q ≃ₜ ↑MilnorFibres.KeptExample.Sph) (hn : γ ∈ Subgroup.normalizer ↑(Subgroup.zpowers (γ ^ 2))),
    PU6.IsPolytope q ∧
      (∀ (a : ↥(PT4.Grp.combAut q)), a ∈ Subgroup.zpowers γ) ∧
        Nat.card ↥(PT4.Grp.combAut q) = 4 ∧
          (∀ (c : PT4.G.Cls q), ↑(Θ (γ • c)) = MilnorFibres.KeptExample.gmap ↑(Θ c)) ∧
            Nat.card ↥(Subgroup.zpowers (γ ^ 2)) = 2 ∧
              (MilnorFibres.KeptExample.FixS (Subgroup.zpowers (γ ^ 2))).Nonempty ∧
                (∀ (c : PT4.G.Cls q),
                    c ∈ MilnorFibres.KeptExample.FixS (Subgroup.zpowers (γ ^ 2)) ↔ ↑(Θ c) 2 = 0 ∧ ↑(Θ c) 3 = 0) ∧
                  (∀ (n : ↥(Subgroup.normalizer ↑(Subgroup.zpowers (γ ^ 2)))),
                      n ∈ MilnorFibres.KeptExample.Kr (Subgroup.zpowers (γ ^ 2)) ↔ ↑n ∈ Subgroup.zpowers (γ ^ 2)) ∧
                    Nat.card
                          (↥(Subgroup.normalizer ↑(Subgroup.zpowers (γ ^ 2))) ⧸
                            MilnorFibres.KeptExample.Kr (Subgroup.zpowers (γ ^ 2))) =
                        2 ∧
                      (∀ (y : ↑(MilnorFibres.KeptExample.FixS (Subgroup.zpowers (γ ^ 2)))), ⟨γ, hn⟩ • y ≠ y) ∧
                        ¬MilnorFibres.KeptExample.Described (Subgroup.zpowers (γ ^ 2))
```

```text
'MilnorFibres.KeptExample.example_c4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

Definitions of the project in these statements: [`CONN.Quot4.C4`](VERIFY-DEFINITIONS-2.md#def-conn-quot4-c4), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope), [`CONN.Quot4.Fx`](VERIFY-DEFINITIONS-2.md#def-conn-quot4-fx), [`CONN.Quot4.Kept`](VERIFY-DEFINITIONS-2.md#def-conn-quot4-kept), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MilnorFibres.KeptExample.Sph`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-keptexample-sph), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`MilnorFibres.KeptExample.gmap`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-keptexample-gmap), [`MilnorFibres.KeptExample.FixS`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-keptexample-fixs), [`MilnorFibres.KeptExample.Kr`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-keptexample-kr), [`MilnorFibres.KeptExample.actN`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-keptexample-actn), [`MilnorFibres.KeptExample.Described`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-keptexample-described).

### Section 11 (1), text of the section: a form with positive real part and convex combinations of evaluations

Heading in `CORRESPONDENCE.md`: Section 11, item (1): a form with positive real part and convex combinations of evaluations

**Printed text.**

> This is a problem of separation in a space of finite dimension: by compactness such a form exists if and only if no finite convex combination of the evaluations $P\mapsto\Re P(x)$, $x\in C_1$, $|x|=1$, vanishes on all invariant forms of this degree.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.PositiveFormTest.positive_form_iff`, file `MilnorFibres/ShortProofs/PositiveFormTest.lean`

```lean
theorem MilnorFibres.PositiveFormTest.positive_form_iff {B : Type} [Fintype B] (G : Set ((B → ℂ) →ₗ[ℂ] B → ℂ)) (D : ℕ)
  (C : Set (B → ℂ)) (hC : IsClosed C) (hs : ∀ (r : ℝ), 0 < r → ∀ x ∈ C, ↑r • x ∈ C) (N : (B → ℂ) → ℝ)
  (hN : Continuous N) (hN0 : ∀ (x : B → ℂ), x ≠ 0 → 0 < N x)
  (hN1 : ∀ (r : ℝ), 0 < r → ∀ (x : B → ℂ), N (↑r • x) = r * N x) :
  (∃ (P : MvPolynomial B ℂ),
      (P.IsHomogeneous D ∧ ∀ g ∈ G, ∀ (z : B → ℂ), (MvPolynomial.eval (g z)) P = (MvPolynomial.eval z) P) ∧
        ∀ x ∈ C, x ≠ 0 → 0 < ((MvPolynomial.eval x) P).re) ↔
    ¬∃ (s : Finset (B → ℂ)) (a : (B → ℂ) → ℝ),
        (∀ x ∈ s, x ∈ C ∧ N x = 1) ∧
          (∀ x ∈ s, 0 ≤ a x) ∧
            ∑ x ∈ s, a x = 1 ∧
              ∀ (P : MvPolynomial B ℂ),
                P.IsHomogeneous D →
                  (∀ g ∈ G, ∀ (z : B → ℂ), (MvPolynomial.eval (g z)) P = (MvPolynomial.eval z) P) →
                    ∑ x ∈ s, a x * ((MvPolynomial.eval x) P).re = 0
```

```text
'MilnorFibres.PositiveFormTest.positive_form_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `IsClosed C` (named `hC`)
  - `∀ (r : ℝ), 0 < r → ∀ x ∈ C, ↑r • x ∈ C` (named `hs`)
  - `Continuous N` (named `hN`)
  - `∀ (x : B → ℂ), x ≠ 0 → 0 < N x` (named `hN0`)
  - `∀ (r : ℝ), 0 < r → ∀ (x : B → ℂ), N (↑r • x) = r * N x` (named `hN1`)

### Section 11 (5), text of the section: the character bounds the number of the free summands

Heading in `CORRESPONDENCE.md`: Section 11, item (5): the character bounds the number of the free summands

**Printed text.**

> The character of the homology gives an upper bound, the largest $r$ such that $\Q[\Gamma]^r$ is a direct summand of the homology over $\Q$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.FreeSummands.character_bound`, file `MilnorFibres/ShortProofs/FreeSummands.lean`

```lean
theorem MilnorFibres.FreeSummands.character_bound {Γ H : Type} [Group Γ] [Finite Γ] [AddCommGroup H] [Module.Finite ℤ H]
  (ρ : Representation ℤ Γ H) :
  ∃ (r₀ : ℕ),
    MilnorFibres.FreeSummands.FreeSummand ℚ (MilnorFibres.FreeSummands.overQ ρ) r₀ ∧
      (∀ (r : ℕ), MilnorFibres.FreeSummands.FreeSummand ℚ (MilnorFibres.FreeSummands.overQ ρ) r → r ≤ r₀) ∧
        (∀ (r : ℕ), MilnorFibres.FreeSummands.FreeSummand ℤ ρ r → r ≤ r₀) ∧
          ∀ (U : Type) [inst : AddCommGroup U] [inst_1 : _root_.Module ℚ U] [FiniteDimensional ℚ U]
            (σ : Representation ℚ Γ U),
            σ.character = (MilnorFibres.FreeSummands.overQ ρ).character →
              MilnorFibres.FreeSummands.FreeSummand ℚ σ r₀ ∧
                ∀ (r : ℕ), MilnorFibres.FreeSummands.FreeSummand ℚ σ r → r ≤ r₀
```

```text
'MilnorFibres.FreeSummands.character_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite Γ` (instance)
  - `Module.Finite ℤ H` (instance)

Definitions of the project in these statements: [`MilnorFibres.FreeSummands.FreeSummand`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-freesummands-freesummand), [`MilnorFibres.FreeSummands.overQ`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-freesummands-overq).

### Section 11 (7), text of the section: the inverse images of the cells for S_3 and m = 2

Heading in `CORRESPONDENCE.md`: Section 11, item (7): the inverse images of the cells for S_3 and m = 2

**Printed text.**

> Already for $r=1$ these inverse images are in general smaller than the faces of the complex: for $\mathfrak S_3$ and $m=2$ they give $48$ vertices and $96$ edges on the graph $Z_1$, and $\CPF^{(2)}(\mathfrak S_3)$ has $24$ and $72$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.CellCount.cells`, file `MilnorFibres/ShortProofs/CellCount.lean`

```lean
theorem MilnorFibres.CellCount.cells :
  (∀ w ∈ MilnorFibres.CellCount.SV,
      MilnorFibres.CellCount.OnMirror w ↔ ∃ (j : Fin 6), w = MilnorFibres.CellCount.pt ↑↑j) ∧
    (Function.Injective fun (j : Fin 6) ↦ MilnorFibres.CellCount.pt ↑↑j) ∧
      (∀ w ∈ MilnorFibres.CellCount.SV,
          ¬MilnorFibres.CellCount.OnMirror w →
            ∃! p : Fin 6 × ↑(Set.Ioo 0 1), w = MilnorFibres.CellCount.pt (↑↑p.1 + ↑p.2)) ∧
        (∀ (j : Fin 6) (s : ↑(Set.Ioo 0 1)),
            MilnorFibres.CellCount.pt (↑↑j + ↑s) ∈ MilnorFibres.CellCount.SV ∧
              ¬MilnorFibres.CellCount.OnMirror (MilnorFibres.CellCount.pt (↑↑j + ↑s))) ∧
          {z : ℂ × ℂ |
                  MilnorFibres.CellCount.q z ∈ MilnorFibres.CellCount.SV ∧
                    MilnorFibres.CellCount.OnMirror (MilnorFibres.CellCount.q z)}.ncard =
              48 ∧
            ∀ (j : Fin 6),
              ∃ (φ :
                Fin 16 × ↑(Set.Ioo 0 1) ≃ₜ
                  ↑{z : ℂ × ℂ |
                      ∃ (s : ↑(Set.Ioo 0 1)), MilnorFibres.CellCount.q z = MilnorFibres.CellCount.pt (↑↑j + ↑s)}),
                ∀ (p : Fin 16 × ↑(Set.Ioo 0 1)),
                  MilnorFibres.CellCount.q ↑(φ p) = MilnorFibres.CellCount.pt (↑↑j + ↑p.2)
```

```text
'MilnorFibres.CellCount.cells' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions in front of the statement: none; the conditions are inside the statement.

`MilnorFibres.CountsForSThree.counts`, file `MilnorFibres/ShortProofs/CountsForSThree.lean`

```lean
theorem MilnorFibres.CountsForSThree.counts {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {a b : B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (hB : ∀ (i : B), i = a ∨ i = b)
  (h3 : M.M a b = 3) :
  ∃ (E : (B → ℂ) ≃L[ℂ] ℂ × ℂ) (p : B → MvPolynomial B ℂ) (ξ : ℂ),
    (∀ (z : B → ℂ), (∀ (i : B), (z i).im = 0) ↔ (E z).2 = (starRingEnd ℂ) (E z).1) ∧
      (∀ (z : B → ℂ), E ((LINEZ.gC cs (cs.simple a)) z) = ((E z).2, (E z).1)) ∧
        (ξ ^ 3 = 1 ∧ ∀ (z : B → ℂ), E ((LINEZ.gC cs (cs.simple b)) z) = (ξ * (E z).2, ξ⁻¹ * (E z).1)) ∧
          MilnorFibres.EvenLevels.Properties cs χ 2 p ∧
            (∀ (z : B → ℂ), (E fun (i : B) ↦ (MvPolynomial.eval z) (p i)) = MilnorFibres.CellCount.q (E z)) ∧
              (∀ (z : B → ℂ),
                  MilnorFibres.EvenLevels.RealAt p z ∧ (MvPolynomial.eval z) (EVMIL.sqQ M p) = 1 ↔
                    MilnorFibres.CellCount.q (E z) ∈ MilnorFibres.CellCount.SV) ∧
                (∀ w ∈ MilnorFibres.CellCount.SV,
                    MilnorFibres.CellCount.OnMirror w ↔ ∃ (j : Fin 6), w = MilnorFibres.CellCount.pt ↑↑j) ∧
                  (Function.Injective fun (j : Fin 6) ↦ MilnorFibres.CellCount.pt ↑↑j) ∧
                    (∀ w ∈ MilnorFibres.CellCount.SV,
                        ¬MilnorFibres.CellCount.OnMirror w →
                          ∃! r : Fin 6 × ↑(Set.Ioo 0 1), w = MilnorFibres.CellCount.pt (↑↑r.1 + ↑r.2)) ∧
                      {z : ℂ × ℂ |
                              MilnorFibres.CellCount.q z ∈ MilnorFibres.CellCount.SV ∧
                                MilnorFibres.CellCount.OnMirror (MilnorFibres.CellCount.q z)}.ncard =
                          48 ∧
                        (∀ (j : Fin 6),
                            ∃ (φ :
                              Fin 16 × ↑(Set.Ioo 0 1) ≃ₜ
                                ↑{z : ℂ × ℂ |
                                    ∃ (s : ↑(Set.Ioo 0 1)),
                                      MilnorFibres.CellCount.q z = MilnorFibres.CellCount.pt (↑↑j + ↑s)}),
                              ∀ (r : Fin 16 × ↑(Set.Ioo 0 1)),
                                MilnorFibres.CellCount.q ↑(φ r) = MilnorFibres.CellCount.pt (↑↑j + ↑r.2)) ∧
                          6 * 16 = 96 ∧
                            Nat.card MilnorFibres.RankTwoComplex.Vertex = 24 ∧
                              (MilnorFibres.RankTwoComplex.Facets 0).ncard = 72 ∧
                                ∀ A ∈ MilnorFibres.RankTwoComplex.Facets 0, A.ncard = 2
```

```text
'MilnorFibres.CountsForSThree.counts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `M.M a b = 3` (named `h3`)

`MilnorFibres.PlaceLink.complex_counts`: see its first entry in this part of the guide.

`MilnorFibres.RankTwoFlat.flat_eq`, file `MilnorFibres/ShortProofs/RankTwoFlat.lean`

```lean
theorem MilnorFibres.RankTwoFlat.flat_eq {B : Type} [Fintype B] [DecidableEq B] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b)
  (hab : a ≠ b) {W : Type} {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  {χ : F16.Bicolouring cs} {Q : (B → ℂ) → B → ℂ} (h3 : M.M a b = 3) (ho : χ.order = 3) (hQ : EVEN.IsQ cs χ 2 Q) :
  ∃ (r : ℝ),
    r ≠ 0 ∧
      ∀ (z : B → ℂ),
        (MilnorFibres.RankTwoFlat.T hB hab) (Q z) =
          ↑r • MilnorFibres.RankTwoQuotient.q ((MilnorFibres.RankTwoFlat.T hB hab) z)
```

```text
'MilnorFibres.RankTwoFlat.flat_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `∀ (i : B), i = a ∨ i = b` (named `hB`)
  - `a ≠ b` (named `hab`)
  - `Finite W` (instance)
  - `M.M a b = 3` (named `h3`)
  - `χ.order = 3` (named `ho`)
  - `EVEN.IsQ cs χ 2 Q` (named `hQ`)

Definitions of the project in these statements: [`MilnorFibres.CellCount.SV`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-cellcount-sv), [`MilnorFibres.CellCount.OnMirror`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-cellcount-onmirror), [`MilnorFibres.CellCount.pt`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-cellcount-pt), [`MilnorFibres.CellCount.q`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-cellcount-q), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.EvenLevels.Properties`](VERIFY.md#def-milnorfibres-evenlevels-properties), [`MilnorFibres.EvenLevels.RealAt`](VERIFY.md#def-milnorfibres-evenlevels-realat), [`EVMIL.sqQ`](VERIFY.md#def-evmil-sqq), [`MilnorFibres.RankTwoComplex.Vertex`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-vertex), [`MilnorFibres.RankTwoComplex.Facets`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwocomplex-facets), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`EVEN.IsQ`](VERIFY.md#def-even-isq), [`MilnorFibres.RankTwoQuotient.V2`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoFlat.T`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoflat-t), [`MilnorFibres.RankTwoQuotient.q`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-ranktwoquotient-q).

### Section 11 (8), text of the section: the quadric and the cotangent bundle of the sphere

Heading in `CORRESPONDENCE.md`: Section 11, item (8): the quadric and the cotangent bundle of the sphere

**Printed text.**

> The quadric $\{\ip yy=1\}$ is diffeomorphic to the cotangent bundle of the sphere, and $S(V)$ is its zero section.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.QuadricCotangent.quadric_cotangent`, file `MilnorFibres/ShortProofs/QuadricCotangent.lean`

```lean
theorem MilnorFibres.QuadricCotangent.quadric_cotangent.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] :
  (IsOpen {y : V × V | y.1 ≠ 0} ∧
      MilnorFibres.QuadricCotangent.Quad V ⊆ {y : V × V | y.1 ≠ 0} ∧
        ContDiffOn ℝ (↑⊤) MilnorFibres.QuadricCotangent.toCoT {y : V × V | y.1 ≠ 0} ∧
          ContDiff ℝ (↑⊤) MilnorFibres.QuadricCotangent.ofCoT) ∧
    (Set.MapsTo MilnorFibres.QuadricCotangent.toCoT (MilnorFibres.QuadricCotangent.Quad V)
          (MilnorFibres.QuadricCotangent.CoT V) ∧
        Set.MapsTo MilnorFibres.QuadricCotangent.ofCoT (MilnorFibres.QuadricCotangent.CoT V)
            (MilnorFibres.QuadricCotangent.Quad V) ∧
          (∀ y ∈ MilnorFibres.QuadricCotangent.Quad V,
              MilnorFibres.QuadricCotangent.ofCoT (MilnorFibres.QuadricCotangent.toCoT y) = y) ∧
            ∀ p ∈ MilnorFibres.QuadricCotangent.CoT V,
              MilnorFibres.QuadricCotangent.toCoT (MilnorFibres.QuadricCotangent.ofCoT p) = p) ∧
      ((∀ y ∈ MilnorFibres.QuadricCotangent.Quad V, y.2 = 0 ↔ (MilnorFibres.QuadricCotangent.toCoT y).2 = 0) ∧
          ∀ (a : V),
            ((a, 0) ∈ MilnorFibres.QuadricCotangent.Quad V ↔ ‖a‖ = 1) ∧
              (‖a‖ = 1 → MilnorFibres.QuadricCotangent.toCoT (a, 0) = (a, 0))) ∧
        ∀ (g : V ≃ₗᵢ[ℝ] V) (y : V × V),
          MilnorFibres.QuadricCotangent.toCoT (g y.1, g y.2) =
            (g (MilnorFibres.QuadricCotangent.toCoT y).1, (MilnorFibres.QuadricCotangent.toCoT y).2 ∘SL ↑↑g.symm)
```

```text
'MilnorFibres.QuadricCotangent.quadric_cotangent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `FiniteDimensional ℝ V` (instance)

Definitions of the project in these statements: [`MilnorFibres.QuadricCotangent.Quad`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quadriccotangent-quad), [`MilnorFibres.QuadricCotangent.toCoT`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quadriccotangent-tocot), [`MilnorFibres.QuadricCotangent.ofCoT`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quadriccotangent-ofcot), [`MilnorFibres.QuadricCotangent.CoT`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-quadriccotangent-cot).

### Section 11 (9), text of the section: the good forms with real coefficients

Heading in `CORRESPONDENCE.md`: Section 11, item (9): the good forms with real coefficients

**Printed text.**

> More generally, the good forms with real coefficients are the complement of a real hypersurface in a vector space [...].

**Status:** proved. **Assumptions:** none.

`MilnorFibres.RealGoodForms.good_forms_hypersurface`, file `MilnorFibres/ShortProofs/RealGoodForms.lean`

```lean
theorem MilnorFibres.RealGoodForms.good_forms_hypersurface {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) :
  ∃ (N : ℕ) (b : Module.Basis (Fin N) ℝ ↥(MilnorFibres.RealGoodForms.InvForms cs (m * χ.order + 2))) (R :
    MvPolynomial (Fin N) ℝ),
    R ≠ 0 ∧
      ∀ (P : ↥(MilnorFibres.RealGoodForms.InvForms cs (m * χ.order + 2))),
        MILROT.IsGood cs (m * χ.order + 2) ((MvPolynomial.map (algebraMap ℝ ℂ)) ↑P) ↔
          (MvPolynomial.eval fun (k : Fin N) ↦ (b.repr P) k) R ≠ 0
```

```text
'MilnorFibres.RealGoodForms.good_forms_hypersurface' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)

`MilnorFibres.RealHypersurface.hypersurface`, file `MilnorFibres/ShortProofs/RealHypersurface.lean`

```lean
theorem MilnorFibres.RealHypersurface.hypersurface {B : Type} [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι]
  {b : ι → MvPolynomial B ℝ} {D : ℕ} (hD : 1 ≤ D) (hb : ∀ (k : ι), (b k).IsHomogeneous D)
  (hex : ∃ (c : ι → ℝ), MilnorFibres.RealHypersurface.OnlyZero (MilnorFibres.RealHypersurface.lin b c)) :
  ∃ (R : MvPolynomial ι ℝ),
    R ≠ 0 ∧
      ∀ (c : ι → ℝ),
        MilnorFibres.RealHypersurface.OnlyZero (MilnorFibres.RealHypersurface.lin b c) ↔ (MvPolynomial.eval c) R ≠ 0
```

```text
'MilnorFibres.RealHypersurface.hypersurface' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `1 ≤ D` (named `hD`)
  - `∀ (k : ι), (b k).IsHomogeneous D` (named `hb`)
  - `∃ (c : ι → ℝ), MilnorFibres.RealHypersurface.OnlyZero (MilnorFibres.RealHypersurface.lin b c)` (named `hex`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MilnorFibres.RealGoodForms.InvForms`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realgoodforms-invforms), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MilnorFibres.RealHypersurface.OnlyZero`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realhypersurface-onlyzero), [`MilnorFibres.RealHypersurface.lin`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-realhypersurface-lin).

### Section 11 (11), text of the section: no invariant symmetric form if the group is not real

Heading in `CORRESPONDENCE.md`: Section 11, item (11): no invariant symmetric form if the group is not real

**Printed text.**

> But if $W$ is irreducible and not real, there is no invariant symmetric bilinear form other than $0$, so the form $\ip qq$ has no direct analogue. [...].

**Status:** proved. **Assumptions:** none.

`MilnorFibres.NoSymmetricForm.no_symmetric_form`, file `MilnorFibres/ShortProofs/NoSymmetricForm.lean`

```lean
theorem MilnorFibres.NoSymmetricForm.no_symmetric_form.{u_1, u_2} {G : Type u_1} {V : Type u_2} [Group G] [Finite G]
  [AddCommGroup V] [_root_.Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
  (hirr : MilnorFibres.NoSymmetricForm.Irr ρ) (hW : ¬MilnorFibres.NoSymmetricForm.IsReal ρ) (β : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
  (hs : ∀ (x y : V), (β x) y = (β y) x) (hi : ∀ (g : G) (x y : V), (β ((ρ g) x)) ((ρ g) y) = (β x) y) : β = 0
```

```text
'MilnorFibres.NoSymmetricForm.no_symmetric_form' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite G` (instance)
  - `FiniteDimensional ℂ V` (instance)
  - `MilnorFibres.NoSymmetricForm.Irr ρ` (named `hirr`)
  - `¬MilnorFibres.NoSymmetricForm.IsReal ρ` (named `hW`)
  - `∀ (x y : V), (β x) y = (β y) x` (named `hs`)
  - `∀ (g : G) (x y : V), (β ((ρ g) x)) ((ρ g) y) = (β x) y` (named `hi`)

Definitions of the project in these statements: [`MilnorFibres.NoSymmetricForm.Irr`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-nosymmetricform-irr), [`MilnorFibres.NoSymmetricForm.IsReal`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-nosymmetricform-isreal).

### A.0 (signs), fact

Heading in `CORRESPONDENCE.md`: Appendix A, the paragraph before the fact (F1)

**Printed text.**

> For places $x$ and $y$ put $\bk yx=\ip{d_y}{l_x}$. The following facts hold at every level, and we prove them after the list of the relations. For places
> \begin{equation}
> \begin{aligned}
> \bk yx&\ge0\ \text{ if }0\le t_y-t_x\le h-1,&\quad \bk yx&=\delta_{xy}\ \text{ if }t_x=t_y,\\
> \bk yx&\le0\ \text{ if }1\le t_x-t_y\le h+1,&\bk yx&\ge0\ \text{ if }h+1\le t_x-t_y\le2h+1,
> \end{aligned}
> \end{equation}
> and $\ip{d_x}{\gamma l_y}=-\bk yx$. Two different $m$-labels are compatible if and only if $\bk yx=0$ for lifts with $0\le t_x-t_y\le D-1$. The roots $d_a$ of the lifts $a$ of an $m$-cluster in a window of $D$ consecutive times are independent, and so are the $l_a$. Among $2h$ consecutive times each root is $d_x$ for exactly one place $x$. The times $0,\dots,h-1$ give the positive roots, and for $1\le t\le h$ the roots $c_0d_x$ with $t_x=t$ run through the positive roots once.

**Status:** proved. **Assumptions:** none.

`PLZ5.sign_rules`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.sign_rules {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (x y : ℤ × B) (hx : FUSSPL.IsPl χ x)
  (hy : FUSSPL.IsPl χ y) :
  (0 ≤ y.1 - x.1 → y.1 - x.1 ≤ ↑χ.order - 1 → 0 ≤ VIII11M.bk χ y x) ∧
    (x.1 = y.1 → VIII11M.bk χ y x = if x = y then 1 else 0) ∧
      (1 ≤ x.1 - y.1 → x.1 - y.1 ≤ ↑χ.order + 1 → VIII11M.bk χ y x ≤ 0) ∧
        (↑χ.order + 1 ≤ x.1 - y.1 → x.1 - y.1 ≤ 2 * ↑χ.order + 1 → 0 ≤ VIII11M.bk χ y x)
```

```text
'PLZ5.sign_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `FUSSPL.IsPl χ x` (named `hx`)
  - `FUSSPL.IsPl χ y` (named `hy`)

`PLZ5.pair_gamma`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.pair_gamma {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (x y : ℤ × B) (hx : FUSSPL.IsPl χ x)
  (hy : FUSSPL.IsPl χ y) :
  ((VIII11M.ip M) (FUSSPL.dv χ x))
      (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) (FUSSPL.lv χ y)) =
    -VIII11M.bk χ y x
```

```text
'PLZ5.pair_gamma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `FUSSPL.IsPl χ x` (named `hx`)
  - `FUSSPL.IsPl χ y` (named `hy`)

`PLZ5.compat_iff`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.compat_iff {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (a b : ℤ × B) (ha : FUSSPL.IsPl χ a) (hb : FUSSPL.IsPl χ b) :
  (∃ (x : ℤ × B) (y : ℤ × B),
      VIII11M.SL χ st m a x ∧ VIII11M.SL χ st m b y ∧ 0 ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ VIII11M.Lp χ m - 1) ∧
    (∀ (x y : ℤ × B),
        VIII11M.SL χ st m a x →
          VIII11M.SL χ st m b y →
            0 ≤ x.1 - y.1 → x.1 - y.1 ≤ VIII11M.Lp χ m - 1 → (VIII11M.Cp χ st m a b ↔ VIII11M.bk χ y x = 0)) ∧
      (VIII11M.Cp χ st m a b ↔ VIII11M.Cp χ st m b a)
```

```text
'PLZ5.compat_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSPL.IsPl χ a` (named `ha`)
  - `FUSSPL.IsPl χ b` (named `hb`)

`PLZ5.window_independent`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.window_independent {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (st : B → B) (C : Set (ℤ × B))
  (hC : VIII11M.IsCl χ st m C) (s : ℤ) :
  (LinearIndependent ℝ fun (a : { a : ℤ × B // a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + VIII11M.Lp χ m - 1 }) ↦ FUSSPL.dv χ ↑a) ∧
    LinearIndependent ℝ fun (a : { a : ℤ × B // a ∈ C ∧ s ≤ a.1 ∧ a.1 ≤ s + VIII11M.Lp χ m - 1 }) ↦ FUSSPL.lv χ ↑a
```

```text
'PLZ5.window_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `VIII11M.IsCl χ st m C` (named `hC`)

`PLZ5.root_clock`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.root_clock {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (s : ℤ) :
  (∀ (x : ℤ × B), FUSSPL.IsPl χ x → FUSSPL.dv χ x ∈ F16.roots cs) ∧
    ∀ β ∈ F16.roots cs, ∃! x : ℤ × B, FUSSPL.IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + 2 * ↑χ.order - 1 ∧ FUSSPL.dv χ x = β
```

```text
'PLZ5.root_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`PLZ5.positive_times`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.positive_times {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  Set.BijOn (FUSSPL.dv χ) {x : ℤ × B | FUSSPL.IsPl χ x ∧ 0 ≤ x.1 ∧ x.1 ≤ ↑χ.order - 1} (F16.positiveRoots cs)
```

```text
'PLZ5.positive_times' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`PLZ5.positive_times_shifted`, file `Library/MilnorSteps/FanSigns.lean`

```lean
theorem PLZ5.positive_times_shifted {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  Set.BijOn (fun (x : ℤ × B) ↦ ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FUSSPL.dv χ x))
    {x : ℤ × B | FUSSPL.IsPl χ x ∧ 1 ≤ x.1 ∧ x.1 ≤ ↑χ.order} (F16.positiveRoots cs)
```

```text
'PLZ5.positive_times_shifted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk), [`VIII11M.ip`](VERIFY.md#def-viii11m-ip), [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](VERIFY.md#def-f16-bicolouring-prod), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`VIII11M.Cp`](VERIFY.md#def-viii11m-cp), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`F16.roots`](VERIFY.md#def-f16-roots), [`F16.positiveRoots`](VERIFY.md#def-f16-positiveroots).

### A.0 (F1), fact

Heading in `CORRESPONDENCE.md`: Appendix A, fact (F1)

**Printed text.**

> Call an ordered pair $(A,B)$ of facets \emph{linked} if the following holds for all $v\in A$ and $v'\in B$. Let $x$ and $x'$ be lifts of the labels of $v$ and $v'$ with $0\le t_{x'}-t_x\le D-1$. Then there is $w\in W$ with $v=[x;wl_x]$ and $v'=[x';wl_{x'}]$, and $t_{x'}-t_x\le h$ or $\bk x{x'}=0$. This does not depend on $x$: if we shift both places, we replace $w$ by $w\gamma^{-1}$. The cones $\tau(A,B)$ spanned by $\rho_1(A)$ and $\rho_2(B)$, for the linked pairs $(A,B)$, are the maximal cones of the fan $\cM$. The pairs $(A,A)$ are linked. We have
> \[
> w\,\tau(A,B)=\tau(wA,wB),\qquad\zeta\,\tau(A,B)=\tau(RB,A),\qquad\overline{\tau(A,B)}=\tau(S_1A,S_2B).
> \]

**Status:** proved. **Assumptions:** none; linked_fan_all and linked_lifts are for every m >= 1, linked_fan is for m >= 2.

`PLZ5.linked_fan`, file `Library/MilnorSteps/LinkedFan.lean`

```lean
theorem PLZ5.linked_fan {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  VIII11J.IsCSFan (VIII11M.Fanm χ st m) ∧
    (∀ (T : Set ((B →₀ ℝ) × (B →₀ ℝ))),
        T ∈ VIII11J.maxC (VIII11M.Fanm χ st m) ↔
          ∃ A ∈ VIII11M.Fcs χ st m,
            ∃ A' ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A' ∧ T = ↑(VIII11M.tau χ m A A')) ∧
      (∀ A ∈ VIII11M.Fcs χ st m,
          ∀ A' ∈ VIII11M.Fcs χ st m,
            (VIII11M.Linked χ st m A A' ↔ ↑(VIII11M.tau χ m A A') ∈ VIII11J.maxC (VIII11M.Fanm χ st m)) ∧
              ∀ E ∈ VIII11M.Fcs χ st m,
                ∀ E' ∈ VIII11M.Fcs χ st m,
                  VIII11M.Linked χ st m E E' → ↑(VIII11M.tau χ m A A') = ↑(VIII11M.tau χ m E E') → A = E ∧ A' = E') ∧
        (∀ A ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A) ∧
          ∀ A ∈ VIII11M.Fcs χ st m,
            ∀ A' ∈ VIII11M.Fcs χ st m,
              VIII11M.Linked χ st m A A' →
                (∀ (w : W),
                    VIII11M.Wa cs w '' A ∈ VIII11M.Fcs χ st m ∧
                      VIII11M.Wa cs w '' A' ∈ VIII11M.Fcs χ st m ∧
                        VIII11M.Linked χ st m (VIII11M.Wa cs w '' A) (VIII11M.Wa cs w '' A') ∧
                          ⇑(FUSSRAY.wL cs w) '' ↑(VIII11M.tau χ m A A') =
                            ↑(VIII11M.tau χ m (VIII11M.Wa cs w '' A) (VIII11M.Wa cs w '' A'))) ∧
                  (VIII11M.Rm χ st '' A' ∈ VIII11M.Fcs χ st m ∧
                      VIII11M.Linked χ st m (VIII11M.Rm χ st '' A') A ∧
                        ⇑(VIII11M.ze χ m) '' ↑(VIII11M.tau χ m A A') = ↑(VIII11M.tau χ m (VIII11M.Rm χ st '' A') A)) ∧
                    VIII11M.S1 '' A ∈ VIII11M.Fcs χ st m ∧
                      VIII11M.S2 χ st '' A' ∈ VIII11M.Fcs χ st m ∧
                        VIII11M.Linked χ st m (VIII11M.S1 '' A) (VIII11M.S2 χ st '' A') ∧
                          ⇑(VIII11M.cjL B) '' ↑(VIII11M.tau χ m A A') =
                            ↑(VIII11M.tau χ m (VIII11M.S1 '' A) (VIII11M.S2 χ st '' A'))
```

```text
'PLZ5.linked_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.LinkedFanAllLevels.linked_fan_all`, file `MilnorFibres/ShortProofs/LinkedFanAllLevels.lean`

```lean
theorem MilnorFibres.LinkedFanAllLevels.linked_fan_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  VIII11J.IsCSFan (VIII11M.Fanm χ st m) ∧
    (∀ (T : Set ((B →₀ ℝ) × (B →₀ ℝ))),
        T ∈ VIII11J.maxC (VIII11M.Fanm χ st m) ↔
          ∃ A ∈ VIII11M.Fcs χ st m,
            ∃ A' ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A' ∧ T = ↑(VIII11M.tau χ m A A')) ∧
      (∀ A ∈ VIII11M.Fcs χ st m,
          ∀ A' ∈ VIII11M.Fcs χ st m,
            (VIII11M.Linked χ st m A A' ↔ ↑(VIII11M.tau χ m A A') ∈ VIII11J.maxC (VIII11M.Fanm χ st m)) ∧
              ∀ E ∈ VIII11M.Fcs χ st m,
                ∀ E' ∈ VIII11M.Fcs χ st m,
                  VIII11M.Linked χ st m E E' → ↑(VIII11M.tau χ m A A') = ↑(VIII11M.tau χ m E E') → A = E ∧ A' = E') ∧
        (∀ A ∈ VIII11M.Fcs χ st m, VIII11M.Linked χ st m A A) ∧
          ∀ A ∈ VIII11M.Fcs χ st m,
            ∀ A' ∈ VIII11M.Fcs χ st m,
              VIII11M.Linked χ st m A A' →
                (∀ (w : W),
                    VIII11M.Wa cs w '' A ∈ VIII11M.Fcs χ st m ∧
                      VIII11M.Wa cs w '' A' ∈ VIII11M.Fcs χ st m ∧
                        VIII11M.Linked χ st m (VIII11M.Wa cs w '' A) (VIII11M.Wa cs w '' A') ∧
                          ⇑(FUSSRAY.wL cs w) '' ↑(VIII11M.tau χ m A A') =
                            ↑(VIII11M.tau χ m (VIII11M.Wa cs w '' A) (VIII11M.Wa cs w '' A'))) ∧
                  (VIII11M.Rm χ st '' A' ∈ VIII11M.Fcs χ st m ∧
                      VIII11M.Linked χ st m (VIII11M.Rm χ st '' A') A ∧
                        ⇑(VIII11M.ze χ m) '' ↑(VIII11M.tau χ m A A') = ↑(VIII11M.tau χ m (VIII11M.Rm χ st '' A') A)) ∧
                    VIII11M.S1 '' A ∈ VIII11M.Fcs χ st m ∧
                      VIII11M.S2 χ st '' A' ∈ VIII11M.Fcs χ st m ∧
                        VIII11M.Linked χ st m (VIII11M.S1 '' A) (VIII11M.S2 χ st '' A') ∧
                          ⇑(VIII11M.cjL B) '' ↑(VIII11M.tau χ m A A') =
                            ↑(VIII11M.tau χ m (VIII11M.S1 '' A) (VIII11M.S2 χ st '' A'))
```

```text
'MilnorFibres.LinkedFanAllLevels.linked_fan_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)

`MilnorFibres.LinkedLifts.linked_lifts`, file `MilnorFibres/ShortProofs/LinkedLifts.lean`

```lean
theorem MilnorFibres.LinkedLifts.linked_lifts {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∀ (x x' : ℤ × B) (k : ℤ) (w : W),
      VIII11M.cl χ st m (FUSSPL.shk χ st m k x)
            (((F16.CoxeterSystem.geometricRepresentation cs) (w * (χ.prod false * χ.prod true) ^ (-k)))
              (FUSSPL.lv χ (FUSSPL.shk χ st m k x))) =
          VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSPL.lv χ x)) ∧
        (FUSSPL.shk χ st m k x').1 - (FUSSPL.shk χ st m k x).1 = x'.1 - x.1 ∧
          VIII11M.bk χ (FUSSPL.shk χ st m k x) (FUSSPL.shk χ st m k x') = VIII11M.bk χ x x') ∧
    (∀ (v v' : Set ((ℤ × B) × (B →₀ ℝ))) (x x' z z' : ℤ × B),
        MilnorFibres.LinkedLifts.IsLift χ st m v x →
          MilnorFibres.LinkedLifts.IsLift χ st m v' x' →
            MilnorFibres.LinkedLifts.IsLift χ st m v z →
              MilnorFibres.LinkedLifts.IsLift χ st m v' z' →
                0 ≤ x'.1 - x.1 →
                  x'.1 - x.1 ≤ VIII11M.Lp χ m - 1 →
                    0 ≤ z'.1 - z.1 →
                      z'.1 - z.1 ≤ VIII11M.Lp χ m - 1 →
                        (MilnorFibres.LinkedLifts.LinkAt χ st m v v' x x' ↔
                          MilnorFibres.LinkedLifts.LinkAt χ st m v v' z z')) ∧
      ∀ A ∈ VIII11M.Fcs χ st m,
        ∀ A' ∈ VIII11M.Fcs χ st m,
          (∀ v ∈ A,
              ∀ v' ∈ A',
                (∃ (x : ℤ × B), MilnorFibres.LinkedLifts.IsLift χ st m v x) ∧
                  ∀ (x : ℤ × B),
                    MilnorFibres.LinkedLifts.IsLift χ st m v x →
                      ∃! x' : ℤ × B,
                        MilnorFibres.LinkedLifts.IsLift χ st m v' x' ∧
                          0 ≤ x'.1 - x.1 ∧ x'.1 - x.1 ≤ VIII11M.Lp χ m - 1) ∧
            (VIII11M.Linked χ st m A A' ↔
                ∀ v ∈ A,
                  ∀ v' ∈ A',
                    ∀ (x x' : ℤ × B),
                      MilnorFibres.LinkedLifts.IsLift χ st m v x →
                        MilnorFibres.LinkedLifts.IsLift χ st m v' x' →
                          0 ≤ x'.1 - x.1 →
                            x'.1 - x.1 ≤ VIII11M.Lp χ m - 1 → MilnorFibres.LinkedLifts.LinkAt χ st m v v' x x') ∧
              (VIII11M.Linked χ st m A A' ↔
                ∀ v ∈ A,
                  ∀ v' ∈ A',
                    ∃ (x : ℤ × B) (x' : ℤ × B),
                      MilnorFibres.LinkedLifts.IsLift χ st m v x ∧
                        MilnorFibres.LinkedLifts.IsLift χ st m v' x' ∧
                          0 ≤ x'.1 - x.1 ∧
                            x'.1 - x.1 ≤ VIII11M.Lp χ m - 1 ∧ MilnorFibres.LinkedLifts.LinkAt χ st m v v' x x')
```

```text
'MilnorFibres.LinkedLifts.linked_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11J.IsCSFan`](VERIFY-DEFINITIONS.md#def-viii11j-iscsfan), [`VIII11M.Fanm`](VERIFY-DEFINITIONS.md#def-viii11m-fanm), [`VIII11J.maxC`](VERIFY-DEFINITIONS.md#def-viii11j-maxc), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY.md#def-viii11m-linked), [`VIII11M.tau`](VERIFY-DEFINITIONS.md#def-viii11m-tau), [`VIII11M.Wa`](VERIFY-DEFINITIONS.md#def-viii11m-wa), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`VIII11M.Rm`](VERIFY-DEFINITIONS.md#def-viii11m-rm), [`VIII11M.ze`](VERIFY-DEFINITIONS.md#def-viii11m-ze), [`VIII11M.S1`](VERIFY-DEFINITIONS.md#def-viii11m-s1), [`VIII11M.S2`](VERIFY-DEFINITIONS.md#def-viii11m-s2), [`VIII11M.cjL`](VERIFY-DEFINITIONS.md#def-viii11m-cjl), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk), [`F16.Bicolouring.prod`](VERIFY.md#def-f16-bicolouring-prod), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk), [`MilnorFibres.LinkedLifts.IsLift`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-linkedlifts-islift), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`MilnorFibres.LinkedLifts.LinkAt`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-linkedlifts-linkat).

### A.0 (F2), fact

Heading in `CORRESPONDENCE.md`: Appendix A, fact (F2)

**Printed text.**

> Let $(A,B)$ be linked, and let $y_v$ be the vector of a vertex $v$ for a chosen lift. The two matrices below expand the roots of one of the two facets in those of the other, and in each of them we sum over the first index. For a lift $b$ of a vertex of $B$ we have $d_b=\sum_aG_{ab}d_a$ and $y_b=\sum_aG_{ab}y_a$ over the lifts $a$ of vertices of $A$ with $t_b-h\le t_a\le t_b$. The matrix $G=G^{(A,B)}$ is invertible. For $H=H^{(A,B)}=G^{-1}$ we have $d_a=\sum_bH_{ba}d_b$ and $y_a=\sum_bH_{ba}y_b$ over the lifts $b$ with $t_a\le t_b\le t_a+h$. Each row of $H$ has one sign.

**Status:** proved. **Assumptions:** none; linked_matrices_all is for every m >= 1, linked_matrices is for m >= 2.

`PLZ5.linked_matrices`, file `Library/MilnorSteps/FanFacts.lean`

```lean
theorem PLZ5.linked_matrices {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : A ∈ VIII11M.Fcs χ st m) (hA' : A' ∈ VIII11M.Fcs χ st m)
  (hl : VIII11M.Linked χ st m A A') :
  (∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W), VIII11M.Fct χ st m C y f A) ∧
    (∃ (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W), VIII11M.Fct χ st m D y' f' A') ∧
      ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W),
        VIII11M.Fct χ st m C y f A →
          VIII11M.Fct χ st m D y' f' A' →
            (∃ (G : ℤ × B → ℤ × B → ℝ), PLZ5.MatG χ m C D G) ∧
              (∃ (H : ℤ × B → ℤ × B → ℝ), PLZ5.MatH χ m C D H) ∧
                (∃ (x : B → ℤ × B), VIII11M.Enu χ st m C x) ∧
                  (∃ (z : B → ℤ × B), VIII11M.Enu χ st m D z) ∧
                    ∀ (G H : ℤ × B → ℤ × B → ℝ),
                      PLZ5.MatG χ m C D G →
                        PLZ5.MatH χ m C D H →
                          (∀ b ∈ D,
                              FUSSPL.dv χ b = ∑ a ∈ PLZ5.Hw χ C (b.1 - ↑χ.order), G a b • FUSSPL.dv χ a ∧
                                y' b = ∑ a ∈ PLZ5.Hw χ C (b.1 - ↑χ.order), G a b • y a) ∧
                            (∀ (x z : B → ℤ × B),
                                VIII11M.Enu χ st m C x →
                                  VIII11M.Enu χ st m D z →
                                    VIII11M.Gm χ st m G x z * VIII11M.Km χ st m H x z = 1 ∧
                                      VIII11M.Km χ st m H x z * VIII11M.Gm χ st m G x z = 1) ∧
                              (∀ a ∈ C,
                                  FUSSPL.dv χ a = ∑ b ∈ PLZ5.Hw χ D a.1, H b a • FUSSPL.dv χ b ∧
                                    y a = ∑ b ∈ PLZ5.Hw χ D a.1, H b a • y' b) ∧
                                (∀ b ∈ D, FIVEFLIPS.RowNN χ m C H b ∨ FIVEFLIPS.RowNP χ m C H b) ∧
                                  ∀ a ∈ C,
                                    ∀ b ∈ D,
                                      0 ≤ b.1 - a.1 →
                                        b.1 - a.1 ≤ VIII11M.Lp χ m - 1 →
                                          (∀ (k : ℤ),
                                              G (FUSSPL.shk χ st m k a) (FUSSPL.shk χ st m k b) = G a b ∧
                                                H (FUSSPL.shk χ st m k b) (FUSSPL.shk χ st m k a) = H b a) ∧
                                            (∀ (G' : ℤ × B → ℤ × B → ℝ), PLZ5.MatG χ m C D G' → G' a b = G a b) ∧
                                              ∀ (H' : ℤ × B → ℤ × B → ℝ), PLZ5.MatH χ m C D H' → H' b a = H b a
```

```text
'PLZ5.linked_matrices' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `A ∈ VIII11M.Fcs χ st m` (named `hA`)
  - `A' ∈ VIII11M.Fcs χ st m` (named `hA'`)
  - `VIII11M.Linked χ st m A A'` (named `hl`)

`MilnorFibres.FanFactsAllLevels.linked_matrices_all`, file `MilnorFibres/ShortProofs/FanFactsAllLevels.lean`

```lean
theorem MilnorFibres.FanFactsAllLevels.linked_matrices_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : A ∈ VIII11M.Fcs χ st m) (hA' : A' ∈ VIII11M.Fcs χ st m)
  (hl : VIII11M.Linked χ st m A A') :
  (∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W), VIII11M.Fct χ st m C y f A) ∧
    (∃ (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W), VIII11M.Fct χ st m D y' f' A') ∧
      ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W),
        VIII11M.Fct χ st m C y f A →
          VIII11M.Fct χ st m D y' f' A' →
            (∃ (G : ℤ × B → ℤ × B → ℝ), PLZ5.MatG χ m C D G) ∧
              (∃ (H : ℤ × B → ℤ × B → ℝ), PLZ5.MatH χ m C D H) ∧
                (∃ (x : B → ℤ × B), VIII11M.Enu χ st m C x) ∧
                  (∃ (z : B → ℤ × B), VIII11M.Enu χ st m D z) ∧
                    ∀ (G H : ℤ × B → ℤ × B → ℝ),
                      PLZ5.MatG χ m C D G →
                        PLZ5.MatH χ m C D H →
                          (∀ b ∈ D,
                              FUSSPL.dv χ b = ∑ a ∈ PLZ5.Hw χ C (b.1 - ↑χ.order), G a b • FUSSPL.dv χ a ∧
                                y' b = ∑ a ∈ PLZ5.Hw χ C (b.1 - ↑χ.order), G a b • y a) ∧
                            (∀ (x z : B → ℤ × B),
                                VIII11M.Enu χ st m C x →
                                  VIII11M.Enu χ st m D z →
                                    VIII11M.Gm χ st m G x z * VIII11M.Km χ st m H x z = 1 ∧
                                      VIII11M.Km χ st m H x z * VIII11M.Gm χ st m G x z = 1) ∧
                              (∀ a ∈ C,
                                  FUSSPL.dv χ a = ∑ b ∈ PLZ5.Hw χ D a.1, H b a • FUSSPL.dv χ b ∧
                                    y a = ∑ b ∈ PLZ5.Hw χ D a.1, H b a • y' b) ∧
                                (∀ b ∈ D, FIVEFLIPS.RowNN χ m C H b ∨ FIVEFLIPS.RowNP χ m C H b) ∧
                                  ∀ a ∈ C,
                                    ∀ b ∈ D,
                                      0 ≤ b.1 - a.1 →
                                        b.1 - a.1 ≤ VIII11M.Lp χ m - 1 →
                                          (∀ (k : ℤ),
                                              G (FUSSPL.shk χ st m k a) (FUSSPL.shk χ st m k b) = G a b ∧
                                                H (FUSSPL.shk χ st m k b) (FUSSPL.shk χ st m k a) = H b a) ∧
                                            (∀ (G' : ℤ × B → ℤ × B → ℝ), PLZ5.MatG χ m C D G' → G' a b = G a b) ∧
                                              ∀ (H' : ℤ × B → ℤ × B → ℝ), PLZ5.MatH χ m C D H' → H' b a = H b a
```

```text
'MilnorFibres.FanFactsAllLevels.linked_matrices_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `A` and `A'` are facets, and `VIII11M.Linked χ st m A A'`

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`VIII11M.Linked`](VERIFY.md#def-viii11m-linked), [`VIII11M.Fct`](VERIFY.md#def-viii11m-fct), [`PLZ5.MatG`](VERIFY-DEFINITIONS.md#def-plz5-matg), [`PLZ5.MatH`](VERIFY-DEFINITIONS.md#def-plz5-math), [`VIII11M.Enu`](VERIFY.md#def-viii11m-enu), [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`PLZ5.Hw`](VERIFY-DEFINITIONS.md#def-plz5-hw), [`VIII11M.Gm`](VERIFY.md#def-viii11m-gm), [`VIII11M.Km`](VERIFY-DEFINITIONS.md#def-viii11m-km), [`FIVEFLIPS.RowNN`](VERIFY-DEFINITIONS.md#def-fiveflips-rownn), [`FIVEFLIPS.RowNP`](VERIFY-DEFINITIONS.md#def-fiveflips-rownp), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk).

### A.0 (F3), fact

Heading in `CORRESPONDENCE.md`: Appendix A, fact (F3)

**Printed text.**

> Let $b$ be a lift of an $m$-label of an $m$-cluster $C$, and let $N$ be the set of the other $m$-labels of $C$. There is a \emph{next complement} $b_1$ of $N$ with $t_b<t_{b_1}\le t_b+h$ such that $N$ and $b_1$ form an $m$-cluster, no other complement of $N$ has a time in $[t_b,t_{b_1})$, and
> \begin{equation}
> d_b+d_{b_1}=\sum_ec_ed_e,\qquad c_e\ge0,
> \end{equation}
> where $e$ runs through the lifts of $N$ with $t_b<t_e<t_{b_1}$. We call $b$ the \emph{previous complement} of $b_1$. For a facet over $C$ with the vectors $y$, there is a facet over the $m$-cluster of $N$ and $b_1$ that has the same vertices over $N$ and the vertex $[b_1;\sum c_ey_e-y_b]$.

**Status:** proved. **Assumptions:** none; next_complement_all and SignRule.next_facet are for every m >= 1, the other two are for m >= 2.

`PLZ5.next_complement`, file `Library/MilnorSteps/FanFacts.lean`

```lean
theorem PLZ5.next_complement {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (C : Set (ℤ × B)) (hC : VIII11M.IsCl χ st m C) (b : ℤ × B) (hb : b ∈ C) :
  (∃! b₁ : ℤ × B, PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁) ∧
    (∃! b₀ : ℤ × B, PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b₀ b) ∧
      ∀ (b₁ : ℤ × B),
        PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁ →
          ∃ (c : ℤ × B →₀ ℝ),
            PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c ∧
              (∀ (c' : ℤ × B →₀ ℝ), PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c' → c' = c) ∧
                ∀ (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                  VIII11M.Fct χ st m C y f A →
                    ∃ (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                      VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b₁) y₁ f₁ E ∧
                        (∀ e ∈ FIVEFLIPS.Rem χ st m C b, y₁ e = y e) ∧
                          y₁ b₁ = (c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • y e) - y b ∧
                            (∀ a ∈ VIII11M.Wn χ m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b₁) b.1,
                                y₁ a = ((F16.CoxeterSystem.geometricRepresentation cs) (f b.1)) (FUSSPL.lv χ a)) ∧
                              E = A \ {VIII11M.cl χ st m b (y b)} ∪ {VIII11M.cl χ st m b₁ (y₁ b₁)} ∧
                                E ≠ A ∧
                                  VIII11M.Linked χ st m A E ∧
                                    ∀ E' ∈ VIII11M.Fcs χ st m,
                                      VIII11M.Linked χ st m A E' →
                                        E' ≠ A → A \ {VIII11M.cl χ st m b (y b)} ⊆ E' → E' = E
```

```text
'PLZ5.next_complement' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.IsCl χ st m C` (named `hC`)
  - `b ∈ C` (named `hb`)

`MilnorFibres.FacetDescriptions.next_facet`, file `MilnorFibres/ShortProofs/FacetDescriptions.lean`

```lean
theorem MilnorFibres.FacetDescriptions.next_facet {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : A ∈ VIII11M.Fcs χ st m) :
  ∃ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W),
    VIII11M.Fct χ st m C y f A ∧
      ∀ b ∈ C,
        ∃ (b₁ : ℤ × B),
          PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁ ∧
            (∀ (b' : ℤ × B), PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b' → b' = b₁) ∧
              ∃ (c : ℤ × B →₀ ℝ),
                PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c ∧
                  ∃ (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W),
                    ∃ E ∈ VIII11M.Fcs χ st m,
                      VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b₁) y₁ f₁ E ∧
                        (∀ e ∈ FIVEFLIPS.Rem χ st m C b, y₁ e = y e) ∧
                          y₁ b₁ = (c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • y e) - y b ∧
                            E = A \ {VIII11M.cl χ st m b (y b)} ∪ {VIII11M.cl χ st m b₁ (y₁ b₁)} ∧
                              E ≠ A ∧ VIII11M.Linked χ st m A E
```

```text
'MilnorFibres.FacetDescriptions.next_facet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `A ∈ VIII11M.Fcs χ st m` (named `hA`)

`SignRule.next_facet`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.next_facet {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ))))
  (hA : VIII11M.Fct χ st m C y f A) (b b₁ : ℤ × B) (hb : b ∈ C) (c : ℤ × B →₀ ℝ)
  (hn : PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁) (hc : PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c) :
  ∃ (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
    VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b₁) y₁ f₁ E ∧
      (∀ e ∈ FIVEFLIPS.Rem χ st m C b, y₁ e = y e) ∧ y₁ b₁ = (c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • y e) - y b
```

```text
'SignRule.next_facet' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.Fct χ st m C y f A` (named `hA`)
  - `b ∈ C` (named `hb`)
  - `PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁` (named `hn`)
  - `PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c` (named `hc`)

`MilnorFibres.FanFactsAllLevels.next_complement_all`, file `MilnorFibres/ShortProofs/FanFactsAllLevels.lean`

```lean
theorem MilnorFibres.FanFactsAllLevels.next_complement_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (C : Set (ℤ × B)) (hC : VIII11M.IsCl χ st m C) (b : ℤ × B) (hb : b ∈ C) :
  (∃! b₁ : ℤ × B, PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁) ∧
    (∃! b₀ : ℤ × B, PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b₀ b) ∧
      ∀ (b₁ : ℤ × B),
        PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m C b) b b₁ →
          ∃ (c : ℤ × B →₀ ℝ),
            PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c ∧
              (∀ (c' : ℤ × B →₀ ℝ), PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m C b) b b₁ c' → c' = c) ∧
                ∀ (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                  VIII11M.Fct χ st m C y f A →
                    ∃ (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
                      VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b₁) y₁ f₁ E ∧
                        (∀ e ∈ FIVEFLIPS.Rem χ st m C b, y₁ e = y e) ∧
                          y₁ b₁ = (c.sum fun (e : ℤ × B) (r : ℝ) => r • y e) - y b ∧
                            (∀ a ∈ VIII11M.Wn χ m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m C b) b₁) b.1,
                                y₁ a = ((F16.CoxeterSystem.geometricRepresentation cs) (f b.1)) (FUSSPL.lv χ a)) ∧
                              E = A \ {VIII11M.cl χ st m b (y b)} ∪ {VIII11M.cl χ st m b₁ (y₁ b₁)} ∧
                                E ≠ A ∧
                                  VIII11M.Linked χ st m A E ∧
                                    ∀ E' ∈ VIII11M.Fcs χ st m,
                                      VIII11M.Linked χ st m A E' →
                                        E' ≠ A → A \ {VIII11M.cl χ st m b (y b)} ⊆ E' → E' = E
```

```text
'MilnorFibres.FanFactsAllLevels.next_complement_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - the conditions in the statement

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`PLZ5.NextCompl`](VERIFY-DEFINITIONS.md#def-plz5-nextcompl), [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`PLZ5.ExRel`](VERIFY-DEFINITIONS.md#def-plz5-exrel), [`VIII11M.Fct`](VERIFY.md#def-viii11m-fct), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add), [`VIII11M.Wn`](VERIFY.md#def-viii11m-wn), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`VIII11M.Linked`](VERIFY.md#def-viii11m-linked), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs).

### A.0 (F4), fact

Heading in `CORRESPONDENCE.md`: Appendix A, fact (F4)

**Printed text.**

> Let $(A,B)$ be linked, $b\in B$ and $N=B\setminus\{b\}$. There is exactly one facet $B'\ne B$ with $N\subset B'$ that is linked with $A$. We write $b$ also for a lift of the vertex $b$. If the row $b$ of $H$ is $\ge0$, let $b^*$ be the next complement of $b$, and if it is $\le0$, let $b^*$ be the previous one. Then
> \begin{equation}
> B'=N\cup\{[b^*;y_{b^*}]\},\qquad y_{b^*}=\sum_ec_ey_e-y_b ,
> \end{equation}
> with the $c_e$ of (A.4) for the pair of $b$ and $b^*$. The column $b^*$ of $G^{(A,B')}$ is the negative of the column $b$ of $G^{(A,B)}$ plus $\sum c_e$ times the column $e$, and the other columns agree.

**Status:** proved. **Assumptions:** none; the first two are for every m >= 1, PLZ5.linked_flip is for m >= 2.

`SignRule.linked_flip`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.linked_flip {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hl : VIII11M.Linked χ st m A A') (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ)
  (f : ℤ → W) (hA : VIII11M.Fct χ st m C y f A) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W)
  (hA' : VIII11M.Fct χ st m D y' f' A') (G H : ℤ × B → ℤ × B → ℝ) (hG : PLZ5.MatG χ m C D G)
  (hH : PLZ5.MatH χ m C D H) (b : ℤ × B) (hb : b ∈ D) :
  (FIVEFLIPS.RowNN χ m C H b ∨ FIVEFLIPS.RowNP χ m C H b) ∧
    ¬(FIVEFLIPS.RowNN χ m C H b ∧ FIVEFLIPS.RowNP χ m C H b) ∧
      ∃ (q : ℤ × B) (c : ℤ × B →₀ ℝ) (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
        (FIVEFLIPS.RowNN χ m C H b →
            PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m D b) b q ∧ PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m D b) b q c) ∧
          (FIVEFLIPS.RowNP χ m C H b →
              PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m D b) q b ∧ PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m D b) q b c) ∧
            VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) q) y₁ f₁ E ∧
              (∀ e ∈ FIVEFLIPS.Rem χ st m D b, y₁ e = y' e) ∧
                y₁ q = (c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • y' e) - y' b ∧
                  E ∈ VIII11M.Fcs χ st m ∧
                    E = A' \ {VIII11M.cl χ st m b (y' b)} ∪ {VIII11M.cl χ st m q (y₁ q)} ∧
                      E ≠ A' ∧
                        VIII11M.Linked χ st m A E ∧
                          (∀ E' ∈ VIII11M.Fcs χ st m,
                              VIII11M.Linked χ st m A E' →
                                E' ≠ A' → A' \ {VIII11M.cl χ st m b (y' b)} ⊆ E' → E' = E) ∧
                            ∀ (G₁ : ℤ × B → ℤ × B → ℝ),
                              PLZ5.MatG χ m C (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) q) G₁ →
                                (∀ e ∈ FIVEFLIPS.Rem χ st m D b,
                                    ∀ a ∈ C,
                                      G₁ (VIII11M.lif χ st m (e.1 - VIII11M.Lp χ m + 1) a) e =
                                        G (VIII11M.lif χ st m (e.1 - VIII11M.Lp χ m + 1) a) e) ∧
                                  ∀ a ∈ C,
                                    G₁ (VIII11M.lif χ st m (q.1 - VIII11M.Lp χ m + 1) a) q =
                                      -G (VIII11M.lif χ st m (b.1 - VIII11M.Lp χ m + 1) a) b +
                                        c.sum fun (e : ℤ × B) (r : ℝ) ↦
                                          r * G (VIII11M.lif χ st m (e.1 - VIII11M.Lp χ m + 1) a) e
```

```text
'SignRule.linked_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.Linked χ st m A A'` (named `hl`)
  - `VIII11M.Fct χ st m C y f A` (named `hA`)
  - `VIII11M.Fct χ st m D y' f' A'` (named `hA'`)
  - `PLZ5.MatG χ m C D G` (named `hG`)
  - `PLZ5.MatH χ m C D H` (named `hH`)
  - `b ∈ D` (named `hb`)

`SignRule.sign_rule`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.sign_rule {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {C D : Set (ℤ × B)} {y y' : ℤ × B → B →₀ ℝ} {f f' : ℤ → W} {A A' E : Set (Set ((ℤ × B) × (B →₀ ℝ)))}
  {H : ℤ × B → ℤ × B → ℝ} {b : ℤ × B} (hA : VIII11M.Fct χ st m C y f A) (hA' : VIII11M.Fct χ st m D y' f' A')
  (h : VIII11M.Linked χ st m A A') (hH : PLZ5.MatH χ m C D H) (hb : b ∈ D) (hF : E ∈ VIII11M.Fcs χ st m)
  (hl : VIII11M.Linked χ st m A E) (h2 : E ≠ A') (h3 : A' \ {VIII11M.cl χ st m b (y' b)} ⊆ E) :
  ∃ (b' : ℤ × B) (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (c : ℤ × B →₀ ℝ),
    VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) b') y₁ f₁ E ∧
      (∀ e ∈ FIVEFLIPS.Rem χ st m D b, y₁ e = y' e) ∧
        y₁ b' = (c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • y' e) - y' b ∧
          (FIVEFLIPS.RowNN χ m C H b ∧
              PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m D b) b b' ∧ PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m D b) b b' c ∨
            FIVEFLIPS.RowNP χ m C H b ∧
              PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m D b) b' b ∧ PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m D b) b' b c)
```

```text
'SignRule.sign_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.Fct χ st m C y f A` (named `hA`)
  - `VIII11M.Fct χ st m D y' f' A'` (named `hA'`)
  - `VIII11M.Linked χ st m A A'` (named `h`)
  - `PLZ5.MatH χ m C D H` (named `hH`)
  - `b ∈ D` (named `hb`)
  - `E ∈ VIII11M.Fcs χ st m` (named `hF`)
  - `VIII11M.Linked χ st m A E` (named `hl`)
  - `E ≠ A'` (named `h2`)
  - `A' \ {VIII11M.cl χ st m b (y' b)} ⊆ E` (named `h3`)

`PLZ5.linked_flip`, file `Library/MilnorSteps/FanFacts.lean`

```lean
theorem PLZ5.linked_flip {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hl : VIII11M.Linked χ st m A A') (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ)
  (f : ℤ → W) (hA : VIII11M.Fct χ st m C y f A) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W)
  (hA' : VIII11M.Fct χ st m D y' f' A') (G H : ℤ × B → ℤ × B → ℝ) (hG : PLZ5.MatG χ m C D G)
  (hH : PLZ5.MatH χ m C D H) (b : ℤ × B) (hb : b ∈ D) :
  (FIVEFLIPS.RowNN χ m C H b ∨ FIVEFLIPS.RowNP χ m C H b) ∧
    ¬(FIVEFLIPS.RowNN χ m C H b ∧ FIVEFLIPS.RowNP χ m C H b) ∧
      ∃ (q : ℤ × B) (c : ℤ × B →₀ ℝ) (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
        (FIVEFLIPS.RowNN χ m C H b →
            PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m D b) b q ∧ PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m D b) b q c) ∧
          (FIVEFLIPS.RowNP χ m C H b →
              PLZ5.NextCompl χ st m (FIVEFLIPS.Rem χ st m D b) q b ∧ PLZ5.ExRel χ (FIVEFLIPS.Rem χ st m D b) q b c) ∧
            VIII11M.Fct χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) q) y₁ f₁ E ∧
              (∀ e ∈ FIVEFLIPS.Rem χ st m D b, y₁ e = y' e) ∧
                y₁ q = (c.sum fun (e : ℤ × B) (r : ℝ) ↦ r • y' e) - y' b ∧
                  E ∈ VIII11M.Fcs χ st m ∧
                    E = A' \ {VIII11M.cl χ st m b (y' b)} ∪ {VIII11M.cl χ st m q (y₁ q)} ∧
                      E ≠ A' ∧
                        VIII11M.Linked χ st m A E ∧
                          (∀ E' ∈ VIII11M.Fcs χ st m,
                              VIII11M.Linked χ st m A E' →
                                E' ≠ A' → A' \ {VIII11M.cl χ st m b (y' b)} ⊆ E' → E' = E) ∧
                            ∀ (G₁ : ℤ × B → ℤ × B → ℝ),
                              PLZ5.MatG χ m C (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) q) G₁ →
                                (∀ e ∈ FIVEFLIPS.Rem χ st m D b,
                                    ∀ a ∈ C,
                                      G₁ (VIII11M.lif χ st m (e.1 - VIII11M.Lp χ m + 1) a) e =
                                        G (VIII11M.lif χ st m (e.1 - VIII11M.Lp χ m + 1) a) e) ∧
                                  ∀ a ∈ C,
                                    G₁ (VIII11M.lif χ st m (q.1 - VIII11M.Lp χ m + 1) a) q =
                                      -G (VIII11M.lif χ st m (b.1 - VIII11M.Lp χ m + 1) a) b +
                                        c.sum fun (e : ℤ × B) (r : ℝ) ↦
                                          r * G (VIII11M.lif χ st m (e.1 - VIII11M.Lp χ m + 1) a) e
```

```text
'PLZ5.linked_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.Linked χ st m A A'` (named `hl`)
  - `VIII11M.Fct χ st m C y f A` (named `hA`)
  - `VIII11M.Fct χ st m D y' f' A'` (named `hA'`)
  - `PLZ5.MatG χ m C D G` (named `hG`)
  - `PLZ5.MatH χ m C D H` (named `hH`)
  - `b ∈ D` (named `hb`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Linked`](VERIFY.md#def-viii11m-linked), [`VIII11M.Fct`](VERIFY.md#def-viii11m-fct), [`PLZ5.MatG`](VERIFY-DEFINITIONS.md#def-plz5-matg), [`PLZ5.MatH`](VERIFY-DEFINITIONS.md#def-plz5-math), [`FIVEFLIPS.RowNN`](VERIFY-DEFINITIONS.md#def-fiveflips-rownn), [`FIVEFLIPS.RowNP`](VERIFY-DEFINITIONS.md#def-fiveflips-rownp), [`PLZ5.NextCompl`](VERIFY-DEFINITIONS.md#def-plz5-nextcompl), [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`PLZ5.ExRel`](VERIFY-DEFINITIONS.md#def-plz5-exrel), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`VIII11M.lif`](VERIFY.md#def-viii11m-lif), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp).

### A.2, lemma, in the proof of (F4)

Heading in `CORRESPONDENCE.md`: Lemma A.2

**Printed text.**

> Let $C$ be an $m$-cluster, and let $b$ be one of its lifts in a window of $D$ consecutive times. In each interval of $h$ consecutive times there is a place $x$ such that $\bk bx\ne0$ and $\bk ex=0$ for all other lifts $e$ of $C$ in the window.

**Status:** proved. **Assumptions:** none.

`SignRule.wall_place`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.wall_place {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {D : Set (ℤ × B)} {b : ℤ × B} {s : ℤ} (hD : VIII11M.IsCl χ st m D) (hb : b ∈ VIII11M.Wn χ m D s) (u : ℤ) :
  ∃ (x : ℤ × B),
    FUSSPL.IsPl χ x ∧
      u ≤ x.1 ∧
        x.1 ≤ u + ↑χ.order - 1 ∧ (∀ e ∈ VIII11M.Wn χ m D s, e ≠ b → VIII11M.bk χ e x = 0) ∧ VIII11M.bk χ b x ≠ 0
```

```text
'SignRule.wall_place' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.IsCl χ st m D` (named `hD`)
  - `b ∈ VIII11M.Wn χ m D s` (named `hb`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`VIII11M.Wn`](VERIFY.md#def-viii11m-wn), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk).

### A.3, lemma, in the proof of (F4)

Heading in `CORRESPONDENCE.md`: Lemma A.3

**Printed text.**

> Let $N$ be the set of all but one of the $m$-labels of an $m$-cluster, let $p$ be a complement of $N$ and $p_1$ the next complement. Let $a$ be a place with $t_a\le t_p$ and $t_{p_1}\le t_a+h+1$. We expand $d_a$ in roots of lifts in the window $[t_a,t_a+D-1]$. In the expansion over $N$ and $p$ the coefficient of $d_p$ is $\ge0$. In the expansion over $N$ and $p_1$ the coefficient of $d_{p_1}$ is $\le0$.

**Status:** proved. **Assumptions:** none.

`SignRule.coefficient_sign`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.coefficient_sign {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (N : Set (ℤ × B)) (b b₁ : ℤ × B) (hN : VIII11M.IsPC χ st m N) (hb : b ∉ N) (hn : PLZ5.NextCompl χ st m N b b₁)
  (a : ℤ × B) (ha : FUSSPL.IsPl χ a) (h1 : a.1 ≤ b.1) (h2 : b₁.1 ≤ a.1 + ↑χ.order + 1) :
  (∀ (k : ℤ × B → ℝ),
      FUSSPL.dv χ a = ∑ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Add χ st m N b) a.1, k e • FUSSPL.dv χ e → 0 ≤ k b) ∧
    ∀ (k : ℤ × B → ℝ),
      FUSSPL.dv χ a = ∑ e ∈ VIII11M.Wn χ m (FIVEFLIPS.Add χ st m N b₁) a.1, k e • FUSSPL.dv χ e → k b₁ ≤ 0
```

```text
'SignRule.coefficient_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.IsPC χ st m N` (named `hN`)
  - `b ∉ N` (named `hb`)
  - `PLZ5.NextCompl χ st m N b b₁` (named `hn`)
  - `FUSSPL.IsPl χ a` (named `ha`)
  - `a.1 ≤ b.1` (named `h1`)
  - `b₁.1 ≤ a.1 + ↑χ.order + 1` (named `h2`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.IsPC`](VERIFY.md#def-viii11m-ispc), [`PLZ5.NextCompl`](VERIFY-DEFINITIONS.md#def-plz5-nextcompl), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.Wn`](VERIFY.md#def-viii11m-wn), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add).

### A.0 (F4), sentence in the proof: the complements near b

Heading in `CORRESPONDENCE.md`: Appendix A, fact (F4)

**Printed text.**

> Let $(A,B)$ be linked, $b\in B$ and $N=B\setminus\{b\}$. There is exactly one facet $B'\ne B$ with $N\subset B'$ that is linked with $A$. We write $b$ also for a lift of the vertex $b$. If the row $b$ of $H$ is $\ge0$, let $b^*$ be the next complement of $b$, and if it is $\le0$, let $b^*$ be the previous one. Then
> \begin{equation}
> B'=N\cup\{[b^*;y_{b^*}]\},\qquad y_{b^*}=\sum_ec_ey_e-y_b ,
> \end{equation}
> with the $c_e$ of (A.4) for the pair of $b$ and $b^*$. The column $b^*$ of $G^{(A,B')}$ is the negative of the column $b$ of $G^{(A,B)}$ plus $\sum c_e$ times the column $e$, and the other columns agree.

**Status:** proved. **Assumptions:** none.

`SignRule.near_next`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.near_next {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {D : Set (ℤ × B)} {b b₁ q : ℤ × B} {c : ℝ} {g : ℤ × B →₀ ℝ} (hD : VIII11M.IsCl χ st m D) (hb : b ∈ D)
  (hn : FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m D b) b b₁ c g)
  (hq : VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) q)) (h0 : b.1 ≤ q.1)
  (h1 : q.1 ≤ b.1 + ↑χ.order + 1) : q = b ∨ q = b₁
```

```text
'SignRule.near_next' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.IsCl χ st m D` (named `hD`)
  - `b ∈ D` (named `hb`)
  - `FIVEFLIPS.IsNext χ st m (FIVEFLIPS.Rem χ st m D b) b b₁ c g` (named `hn`)
  - `VIII11M.IsCl χ st m (FIVEFLIPS.Add χ st m (FIVEFLIPS.Rem χ st m D b) q)` (named `hq`)
  - `b.1 ≤ q.1` (named `h0`)
  - `q.1 ≤ b.1 + ↑χ.order + 1` (named `h1`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`FIVEFLIPS.IsNext`](VERIFY-DEFINITIONS-2.md#def-fiveflips-isnext), [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`FIVEFLIPS.Add`](VERIFY-DEFINITIONS-2.md#def-fiveflips-add).

### A.4, lemma, in the proof of (F4)

Heading in `CORRESPONDENCE.md`: Lemma A.4

**Printed text.**

> Let $A$ be a facet over the $m$-cluster $C$, with the vectors $y_p$ for the lifts $p$ of $C$. Let $w_p$ be numbers for the lifts $p$ of $C$ with times in an interval of $2D$ consecutive integers. If $\sum w_pd_p=0$ and $\sum w_py_p=0$, then all $w_p$ are $0$.

**Status:** proved. **Assumptions:** none.

`SignRule.kernel`, file `MilnorFibres/ShortProofs/SignRule.lean`

```lean
theorem SignRule.kernel {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W} {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))}
  (hA : VIII11M.Fct χ st m C y f A) {s : ℤ} (w : ℤ × B →₀ ℝ)
  (hs : ∀ (p : ℤ × B), w p ≠ 0 → p ∈ C ∧ s ≤ p.1 ∧ p.1 ≤ s + 2 * VIII11M.Lp χ m - 1)
  (h1 : (Finsupp.linearCombination ℝ (FUSSPL.dv χ)) w = 0) (h2 : (Finsupp.linearCombination ℝ y) w = 0) : w = 0
```

```text
'SignRule.kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `VIII11M.Fct χ st m C y f A` (named `hA`)
  - `∀ (p : ℤ × B), w p ≠ 0 → p ∈ C ∧ s ≤ p.1 ∧ p.1 ≤ s + 2 * VIII11M.Lp χ m - 1` (named `hs`)
  - `(Finsupp.linearCombination ℝ (FUSSPL.dv χ)) w = 0` (named `h1`)
  - `(Finsupp.linearCombination ℝ y) w = 0` (named `h2`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Fct`](VERIFY.md#def-viii11m-fct), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv).

### A.1, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.1

**Printed text.**

> In the situation above there is an admissible coordinate $P=(P_c)$ at $z$ whose differential at $z$ is $\pr_{V'}$ and such that $f'\mapsto f'\circ P$ is an isomorphism from the local system of the flat functions of $W'$ onto the flat functions of $W$ near $z$ that vanish on $Y_\C$. The isomorphism commutes with $\Br(W')$.

**Status:** proved. **Assumptions:** none.

`MilnorFibres.PeriodAppendix.normal_coordinate`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.normal_coordinate {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (z : B → ℂ) :
  ∃ (g : W) (N : Finset B) (r : ℕ) (P : Fin r → Set B),
    FUSSLINK.Comps M N P ∧
      (∀ b ∈ CLSOL.RR cs, (CLFOLDOPP.pr M b) ((CLHREAL.wC cs g) z) = 0 ↔ ∀ i ∈ N, b i = 0) ∧
        PLZ5.NormalPt cs χ m g P z
```

```text
'MilnorFibres.PeriodAppendix.normal_coordinate' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`CLSOL.RR`](VERIFY-DEFINITIONS-2.md#def-clsol-rr), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`CLHREAL.wC`](VERIFY-DEFINITIONS-2.md#def-clhreal-wc), [`PLZ5.NormalPt`](VERIFY-DEFINITIONS.md#def-plz5-normalpt).

### A.5, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.5

**Printed text.**

> For a facet $A$ the cones $G^{(A,B)}(\R_{\ge0}^B)$, over the facets $B$ linked with $A$, are the maximal cones of a complete simplicial fan in $\R^A$. For a facet $B$ the cones $H^{(A,B)}(\R_{\ge0}^A)$, over the facets $A$ linked with $B$, are the maximal cones of a complete simplicial fan in $\R^B$.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.PeriodAppendix.local_fans`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.local_fans {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A ∈ VIII11M.Fcs χ st m →
        PLZ5.MaxOfFan
            {T : Set (↥A → ℝ) |
              ∃ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), FLATCHARTS.LK χ st m A A' ∧ T = FLATCHARTS.CG χ st m A A'} ∧
          ∀ (A' A'' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            FLATCHARTS.LK χ st m A A' →
              FLATCHARTS.LK χ st m A A'' → FLATCHARTS.CG χ st m A A' = FLATCHARTS.CG χ st m A A'' → A' = A'') ∧
    ∀ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A' ∈ VIII11M.Fcs χ st m →
        PLZ5.MaxOfFan
            {T : Set (↥A' → ℝ) |
              ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), FLATCHARTS.LK χ st m A A' ∧ T = FLATCHARTS.CH χ st m A A'} ∧
          ∀ (A A'' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            FLATCHARTS.LK χ st m A A' →
              FLATCHARTS.LK χ st m A'' A' → FLATCHARTS.CH χ st m A A' = FLATCHARTS.CH χ st m A'' A' → A = A''
```

```text
'MilnorFibres.PeriodAppendix.local_fans' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.local_fans`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.local_fans {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A ∈ VIII11M.Fcs χ st m →
        PLZ5.MaxOfFan
            {T : Set (↥A → ℝ) |
              ∃ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), FLATCHARTS.LK χ st m A A' ∧ T = FLATCHARTS.CG χ st m A A'} ∧
          ∀ (A' A'' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            FLATCHARTS.LK χ st m A A' →
              FLATCHARTS.LK χ st m A A'' → FLATCHARTS.CG χ st m A A' = FLATCHARTS.CG χ st m A A'' → A' = A'') ∧
    ∀ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A' ∈ VIII11M.Fcs χ st m →
        PLZ5.MaxOfFan
            {T : Set (↥A' → ℝ) |
              ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), FLATCHARTS.LK χ st m A A' ∧ T = FLATCHARTS.CH χ st m A A'} ∧
          ∀ (A A'' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            FLATCHARTS.LK χ st m A A' →
              FLATCHARTS.LK χ st m A'' A' → FLATCHARTS.CH χ st m A A' = FLATCHARTS.CH χ st m A'' A' → A = A''
```

```text
'AllLevels.local_fans' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`PLZ5.MaxOfFan`](VERIFY-DEFINITIONS.md#def-plz5-maxoffan), [`FLATCHARTS.LK`](VERIFY-DEFINITIONS.md#def-flatcharts-lk), [`FLATCHARTS.CG`](VERIFY-DEFINITIONS.md#def-flatcharts-cg), [`FLATCHARTS.CH`](VERIFY-DEFINITIONS.md#def-flatcharts-ch).

### A.6, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.6

**Printed text.**

> \begin{enumerate}
> \item $x$ is compatible with $a$ if and only if $c_0d_x\in V'$.
> \item There is a bijection $x\mapsto x'$ from the $m$-labels compatible with $a$ to the disjoint union of the $m$-labels of the $W_c$ such that $d'_{x'}=s_id_x$ and $x'$ is in the block with the same number. It maps $(0,i')$ to $(0,i')$.
> \item $l'_{x'}=\pr_{V'}l_x$ and $\bk{x'}{y'}=\bk xy$. The labels $x,y$ are compatible if and only if $x',y'$ are, where labels of different components are compatible.
> \item Let $C\ni a$ be an $m$-cluster, $b\in C$, $b\ne a$, and let $b_1$ be the next complement of $b$. Then $b_1'$ is the next complement of $b'$ in $(C\setminus\{a\})'$, with the same $c_e$ for $e\ne a$, and $c_e=0$ if $e'$ and $b'$ are in different components.
> \item $[x;y]\mapsto[x';\pr_{V'}y]$ is a $W'$-equivariant isomorphism from the link of $v_i$ onto the complex of $W'$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`MilnorFibres.WindowStars.star_new`, file `MilnorFibres/ShortProofs/WindowStars.lean`

```lean
theorem MilnorFibres.WindowStars.star_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (j : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot j) =
        -F16.simpleRoot (st j))
  (i : B) (r : ℕ) (P : Fin r → Set B) (hP : FUSSLINK.Comps M {i} P) (s' : (c : Fin r) → ↑(P c) → ↑(P c))
  (hs :
    ∀ (c : Fin r) (j : ↑(P c)),
      ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
            (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
          (F16.simpleRoot j) =
        -F16.simpleRoot (s' c j)) :
  ∃ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ),
    LINKM.LABELS cs χ st m i P s' κ τ ∧
      LINKM.CLUSTERS cs χ st m i P s' κ ∧
        LINKM.FACETS cs χ st m i P s' κ τ ∧
          LINKM.WALLS cs χ st m i P s' κ τ ∧
            PLZ5.NEXT cs χ st m i P s' κ ∧
              PLZ5.BLK cs χ m P κ ∧
                (χ.colour i = false → PLZ5.ST1 cs χ st m i ∧ PLZ5.DV cs χ m i P κ ∧ PLZ5.BKX cs χ m P κ)
```

```text
'MilnorFibres.WindowStars.star_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (j : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot j) = -F16.simpleRoot (st j)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`MilnorFibres.PeriodAppendix.star_lemma`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.star_lemma {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ),
    LINKM.LABELS cs χ st m i P s' κ τ ∧
      LINKM.CLUSTERS cs χ st m i P s' κ ∧
        LINKM.FACETS cs χ st m i P s' κ τ ∧
          LINKM.WALLS cs χ st m i P s' κ τ ∧
            PLZ5.NEXT cs χ st m i P s' κ ∧
              PLZ5.BLK cs χ m P κ ∧
                (χ.colour i = false → PLZ5.ST1 cs χ st m i ∧ PLZ5.DV cs χ m i P κ ∧ PLZ5.BKX cs χ m P κ)
```

```text
'MilnorFibres.PeriodAppendix.star_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`LINKM.LABELS`](VERIFY-DEFINITIONS-2.md#def-linkm-labels), [`LINKM.CLUSTERS`](VERIFY-DEFINITIONS-2.md#def-linkm-clusters), [`LINKM.FACETS`](VERIFY-DEFINITIONS-2.md#def-linkm-facets), [`LINKM.WALLS`](VERIFY-DEFINITIONS-2.md#def-linkm-walls), [`PLZ5.NEXT`](VERIFY-DEFINITIONS.md#def-plz5-next), [`PLZ5.BLK`](VERIFY-DEFINITIONS.md#def-plz5-blk), [`PLZ5.ST1`](VERIFY-DEFINITIONS.md#def-plz5-st1), [`PLZ5.DV`](VERIFY-DEFINITIONS.md#def-plz5-dv), [`PLZ5.BKX`](VERIFY-DEFINITIONS.md#def-plz5-bkx).

### A.7, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.7

**Printed text.**

> Let $m\ge1$. Each $m$-cluster has $n$ elements, and no $n+1$ different $m$-labels are pairwise compatible.

**Status:** proved. **Assumptions:** none; cluster_card is the first claim and card_le the second.

`MilnorFibres.SmallFacts.cluster_card`: see its first entry in this part of the guide.

`VIII11M.card_le`, file `Library/MilnorTools/RhoSimple.lean`

```lean
theorem VIII11M.card_le {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} {s : ℤ} {Z : Finset (ℤ × B)}
  (hZ : FUSSPL.Cmp χ m s Z) : Z.card ≤ Fintype.card B
```

```text
'VIII11M.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `FUSSPL.Cmp χ m s Z`: `Z` is a set of pairwise compatible places in the window of length `D` from `s`

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.Cmp`](VERIFY.md#def-fusspl-cmp).

### A.8, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.8

**Printed text.**

> Let $A$ be a facet and $v\in A$. There is a root $b_v$ with $\ip{b_v}{y_e}=0$ for all $e\in A\setminus\{v\}$ and $\ip{b_v}{y_v}\ne0$. The roots $b_v$, $v\in A$, are independent.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.PeriodAppendix.wall_roots`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.wall_roots {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : ↑A ∈ VIII11M.Fcs χ st m) :
  (∀ v ∈ A, ∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.WallVec M A v b) ∧
    ∀ (b : ↥A → B →₀ ℝ), (∀ (v : ↥A), PLZ5.WallVec M A (↑v) (b v)) → LinearIndependent ℝ b
```

```text
'MilnorFibres.PeriodAppendix.wall_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `↑A ∈ VIII11M.Fcs χ st m` (named `hA`)

`AllLevels.wall_roots`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.wall_roots {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : ↑A ∈ VIII11M.Fcs χ st m) :
  (∀ v ∈ A, ∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.WallVec M A v b) ∧
    ∀ (b : ↥A → B →₀ ℝ), (∀ (v : ↥A), PLZ5.WallVec M A (↑v) (b v)) → LinearIndependent ℝ b
```

```text
'AllLevels.wall_roots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `↑A ∈ VIII11M.Fcs χ st m` (named `hA`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`PLZ5.IsRoot`](VERIFY-DEFINITIONS.md#def-plz5-isroot), [`PLZ5.WallVec`](VERIFY-DEFINITIONS.md#def-plz5-wallvec).

### A.9, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.9

**Printed text.**

> If $A$ is at $z$, $a\in A\setminus\supp\psi(z)$ and $\Im Q^A(z)_a=0$, then $z$ is on the mirror of the root $b_a$ of Lemma A.8. If $z$ is on a mirror, there are such $A$ and $a$. The same holds for the facets $B$ with $z\in\St'(B)$, $b\in B\setminus\supp\varphi(z)$ and $\Re Q_{(B)}(z)_b$.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.PeriodAppendix.mirror_criterion`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.mirror_criterion {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (z : (B →₀ ℝ) × (B →₀ ℝ)) :
  (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      z ∈ FLATCHARTS.Stc χ st m A →
        ∀ a ∈ A,
          FLATCHARTS.psiV χ st m z a = 0 →
            (FLATCHARTS.QU χ st m A z a).im = 0 →
              (∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.WallVec M A a b) ∧
                ∀ (b : B →₀ ℝ), PLZ5.WallVec M A a b → PLZ5.OnM M b z) ∧
    ((∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.OnM M b z) →
        ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z ∈ FLATCHARTS.Stc χ st m A ∧
            ∃ a ∈ A, FLATCHARTS.psiV χ st m z a = 0 ∧ (FLATCHARTS.QU χ st m A z a).im = 0) ∧
      (∀ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z ∈ FLATCHARTS.Std χ st m A' →
            ∀ a ∈ A',
              FLATCHARTS.phiV χ st m z a = 0 →
                (FLATCHARTS.QL χ st m A' z a).re = 0 →
                  (∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.WallVec M A' a b) ∧
                    ∀ (b : B →₀ ℝ), PLZ5.WallVec M A' a b → PLZ5.OnM M b z) ∧
        ((∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.OnM M b z) →
          ∃ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            z ∈ FLATCHARTS.Std χ st m A' ∧
              ∃ a ∈ A', FLATCHARTS.phiV χ st m z a = 0 ∧ (FLATCHARTS.QL χ st m A' z a).re = 0)
```

```text
'MilnorFibres.PeriodAppendix.mirror_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.mirror_criterion`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.mirror_criterion {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (z : (B →₀ ℝ) × (B →₀ ℝ)) :
  (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      z ∈ FLATCHARTS.Stc χ st m A →
        ∀ a ∈ A,
          FLATCHARTS.psiV χ st m z a = 0 →
            (FLATCHARTS.QU χ st m A z a).im = 0 →
              (∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.WallVec M A a b) ∧
                ∀ (b : B →₀ ℝ), PLZ5.WallVec M A a b → PLZ5.OnM M b z) ∧
    ((∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.OnM M b z) →
        ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z ∈ FLATCHARTS.Stc χ st m A ∧
            ∃ a ∈ A, FLATCHARTS.psiV χ st m z a = 0 ∧ (FLATCHARTS.QU χ st m A z a).im = 0) ∧
      (∀ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z ∈ FLATCHARTS.Std χ st m A' →
            ∀ a ∈ A',
              FLATCHARTS.phiV χ st m z a = 0 →
                (FLATCHARTS.QL χ st m A' z a).re = 0 →
                  (∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.WallVec M A' a b) ∧
                    ∀ (b : B →₀ ℝ), PLZ5.WallVec M A' a b → PLZ5.OnM M b z) ∧
        ((∃ (b : B →₀ ℝ), PLZ5.IsRoot cs b ∧ PLZ5.OnM M b z) →
          ∃ (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
            z ∈ FLATCHARTS.Std χ st m A' ∧
              ∃ a ∈ A', FLATCHARTS.phiV χ st m z a = 0 ∧ (FLATCHARTS.QL χ st m A' z a).re = 0)
```

```text
'AllLevels.mirror_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FLATCHARTS.Stc`](VERIFY-DEFINITIONS.md#def-flatcharts-stc), [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`PLZ5.IsRoot`](VERIFY-DEFINITIONS.md#def-plz5-isroot), [`PLZ5.WallVec`](VERIFY-DEFINITIONS.md#def-plz5-wallvec), [`PLZ5.OnM`](VERIFY-DEFINITIONS.md#def-plz5-onm), [`FLATCHARTS.Std`](VERIFY-DEFINITIONS.md#def-flatcharts-std), [`FLATCHARTS.phiV`](VERIFY-DEFINITIONS.md#def-flatcharts-phiv), [`FLATCHARTS.QL`](VERIFY-DEFINITIONS.md#def-flatcharts-ql).

### A.10, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.10

**Printed text.**

> Let $z_0\in\cM^\circ$ and let $A_*$ be a facet at $z_0$. Near $z_0$ there is exactly one continuous map $Q$ with $Q=Q^{A_*}$ on $\St(A_*)$ and $Q=T_AQ^A$ on $\St(A)$, with a real invertible matrix $T_A$, for each facet $A$ at $z_0$. It is a homeomorphism from a neighbourhood of $z_0$ onto an open set of $\C^n$. Its real part depends only on the $\psi$-part of $z$ and its imaginary part only on the $\varphi$-part.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* and LV1.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.FlatCoordinates.flatchart_new`, file `MilnorFibres/ShortProofs/FlatCoordinates.lean`

```lean
theorem MilnorFibres.FlatCoordinates.flatchart_new : FLATCHARTS.UNIT_FLATCH4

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

```text
'MilnorFibres.FlatCoordinates.flatchart_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `2 ≤ m`

`MilnorFibres.PeriodAppendix.flat_chart`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.flat_chart {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A ∈ VIII11M.Fcs χ st m → (∀ a ∈ A, 0 < FLATCHARTS.psiV χ st m z₀ a) → ¬FLATCHARTS.OnMir cs z₀) ∧
    ∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)),
      ¬FLATCHARTS.OnMir cs z₀ →
        ∀ (As : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z₀ ∈ FLATCHARTS.Stc χ st m As →
            ∃ (T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  z₀ ∈ FLATCHARTS.Stc χ st m A →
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
                                    z ∈ FLATCHARTS.Stc χ st m As →
                                      ∀ (a' : ↥As), Q' z a' = FLATCHARTS.QU χ st m As z ↑a') →
                                  (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                                      z₀ ∈ FLATCHARTS.Stc χ st m A →
                                        ∃ (T' : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                                          ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
                                            z ∈ FLATCHARTS.Stc χ st m A →
                                              ∀ (a' : ↥As),
                                                Q' z a' = ∑ a ∈ A, ↑(T' (↑a') a) * FLATCHARTS.QU χ st m A z a) →
                                    ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, Q' z = ↑e z
```

```text
'MilnorFibres.PeriodAppendix.flat_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.flat_chart`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.flat_chart {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A ∈ VIII11M.Fcs χ st m → (∀ a ∈ A, 0 < FLATCHARTS.psiV χ st m z₀ a) → ¬FLATCHARTS.OnMir cs z₀) ∧
    ∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)),
      ¬FLATCHARTS.OnMir cs z₀ →
        ∀ (As : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
          z₀ ∈ FLATCHARTS.Stc χ st m As →
            ∃ (T : Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  z₀ ∈ FLATCHARTS.Stc χ st m A →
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
                                    z ∈ FLATCHARTS.Stc χ st m As →
                                      ∀ (a' : ↥As), Q' z a' = FLATCHARTS.QU χ st m As z ↑a') →
                                  (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                                      z₀ ∈ FLATCHARTS.Stc χ st m A →
                                        ∃ (T' : Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                                          ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
                                            z ∈ FLATCHARTS.Stc χ st m A →
                                              ∀ (a' : ↥As),
                                                Q' z a' = ∑ a ∈ A, ↑(T' (↑a') a) * FLATCHARTS.QU χ st m A z a) →
                                    ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, Q' z = ↑e z
```

```text
'AllLevels.flat_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`LV1.MilnorFibres.FlatCoordinates.flatchart_new`, file `MilnorFibres/ShortProofs/AllLevelsCharts.lean`

```lean
theorem LV1.MilnorFibres.FlatCoordinates.flatchart_new : LV1.FLATCHARTS.UNIT_FLATCH4

def LV1.FLATCHARTS.UNIT_FLATCH4 : Prop :=
∀ {B W : Type} [inst : Fintype B] [DecidableEq B] [inst_2 : Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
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

```text
'LV1.MilnorFibres.FlatCoordinates.flatchart_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `1 ≤ m`

Definitions of the project in these statements: [`FLATCHARTS.UNIT_FLATCH4`](VERIFY-DEFINITIONS.md#def-flatcharts-unit-flatch4), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`FLATCHARTS.Stc`](VERIFY-DEFINITIONS.md#def-flatcharts-stc), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`FLATCHARTS.phiV`](VERIFY-DEFINITIONS.md#def-flatcharts-phiv), [`LV1.FLATCHARTS.UNIT_FLATCH4`](VERIFY-DEFINITIONS-2.md#def-lv1-flatcharts-unit-flatch4).

### Section A.6, text of the section: shears, rotations and translations

Heading in `CORRESPONDENCE.md`: Section A.6: shears, rotations and translations

**Printed text.**

> *Shears and rotations.* [...] For $t\in\R$ let $\sigma'_t(z)$ be the point of $\St(A)$, for $A$ at $z$, with $Q^A(\sigma'_tz)=Q^A(z)+\ii t\Re Q^A(z)$. In a change (A.11) at $a$ we have $\psi_a=0$, so the coordinate at $a$ does not change under $\sigma_t'$, and (A.11) is real linear. By (A.12) the definition does not depend on $A$. Let $\sigma_t=\zeta^{-1}\sigma'_{-t}\zeta$. By (A.14) it is $Q_{(B)}\mapsto Q_{(B)}+t\Im Q_{(B)}$. Both are one-parameter groups of homeomorphisms of $\cM$, and by Lemma A.9 they keep each mirror. For $|t|<\pi$ put
> \[
> \varrho_t=\sigma_{-\tan(t/2)}\,\sigma'_{\sin t}\,\sigma_{-\tan(t/2)} .
> \]
> On the plane with the coordinates $\Re,\Im$ this product is the rotation by $t$. So $Q(\varrho_tz)=e^{\ii t}Q(z)$ for $z\in\cM^\circ$, where $Q$ is continued along $t'\mapsto\varrho_{t'}z$. The local maps $Q$ are local homeomorphisms, so a path in $\cM^\circ$ is determined by its start and by the continued values of $Q$. So $\varrho_t\varrho_{t'}=\varrho_{t+t'}$ on $\cM^\circ$ and, by density, on $\cM$. This defines a one-parameter group $\varrho_t$, $t\in\R$, of homeomorphisms of $\cM$ that is holomorphic on $\cM^\circ$, keeps the mirrors, and commutes with $W$ and with scaling, and $\overline{\varrho_t(\overline z)}=\varrho_{-t}(z)$. By the same uniqueness of paths we have
> \[\tag{A.15}
> \begin{aligned}
> &\text{if }e^{\ii t'}Q^A(z)\in(\R_{\ge0}+\ii\R)^A\text{ for all $t'$ between $0$ and $t$, $|t|<\pi/2$,}\\
> &\text{then }\varrho_tz\in\St(A)\text{ and }Q^A(\varrho_tz)=e^{\ii t}Q^A(z).
> \end{aligned}
> \]
> [...] We have $\varrho_{\pi/2}=\zeta$. Indeed, for $z$ in the interior of $\tau(A,A)$ we have $Q_{(A)}(z)=\psi+\ii\varphi$, all coordinates are in the first quadrant, and $\varrho_{\pi/2}z$ is the point of $\St'(A)$ with $Q_{(A)}=-\varphi+\ii\psi$. The point $\zeta z$ has the first part $\varphi$ on $RA$ and the second part $\psi$ on $A$, and $H^{(RA,A)}=-1$ by (A.7), so $Q_{(A)}(\zeta z)=-\varphi+\ii\psi$. The two maps agree on an open set, both are flat, and $\cM^\circ$ is connected. Thus they agree.
>
> *Translations.* Let $A_0$ be a face and $u\in\C^{A_0}$. On the open set of the $z$ with $\supp\psi(z)\supset A_0$ and $\psi_a+\Re u_a>0$ for $a\in A_0$ the formula $Q^A\mapsto Q^A+u$, $A\supset A_0$, defines in the same way a homeomorphism $\tau_u$ onto an open set. It keeps the mirrors, is affine in the flat functions and commutes with the elements of $W$ that fix $A_0$.

**Status:** proved. **Assumptions:** none; the theorems of SymmetriesAllLevels are for every m >= 1, the others are for m >= 2.

`MilnorFibres.ShearProduct.shear_product`, file `MilnorFibres/ShortProofs/ShearProduct.lean`

```lean
theorem MilnorFibres.ShearProduct.shear_product {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (S : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
    MilnorFibres.ShearProduct.IsShearR cs χ st m S ∧
      (∀ (S' : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)),
          (∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              ∀ z ∈ FLATCHARTS.Stc χ st m A,
                S' t z ∈ FLATCHARTS.Stc χ st m A ∧
                  ∀ a ∈ A,
                    FLATCHARTS.QU χ st m A (S' t z) a =
                      FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re) →
            ∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), S' t z = (S t) z) ∧
        ∃ (Sd : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
          (∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.ze χ m) ((Sd t) z) = (S (-t)) ((VIII11M.ze χ m) z)) ∧
            Function.Injective ⇑(VIII11M.ze χ m) ∧
              (∀ (t : ℝ) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  ∀ z ∈ FLATCHARTS.Std χ st m A',
                    (Sd t) z ∈ FLATCHARTS.Std χ st m A' ∧
                      ∀ b ∈ A',
                        FLATCHARTS.QL χ st m A' ((Sd t) z) b =
                          FLATCHARTS.QL χ st m A' z b + ↑t * ↑(FLATCHARTS.QL χ st m A' z b).im) ∧
                ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
                  PLZ5.IsRot cs χ st m ro →
                    ∀ (t : ℝ),
                      |t| < Real.pi →
                        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                          (ro t) z = (Sd (-Real.tan (t / 2))) ((S (Real.sin t)) ((Sd (-Real.tan (t / 2))) z))
```

```text
'MilnorFibres.ShearProduct.shear_product' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.Translations.translations`, file `MilnorFibres/ShortProofs/Translations.lean`

```lean
theorem MilnorFibres.Translations.translations {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ} (hu : ∀ a ∉ A₀, u a = 0) :
  IsOpen (MilnorFibres.Translations.Tr χ st m A₀ u) ∧
    ∃ (τ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) ((B →₀ ℝ) × (B →₀ ℝ))),
      τ.source = MilnorFibres.Translations.Tr χ st m A₀ u ∧
        τ.target = MilnorFibres.Translations.Tr χ st m A₀ (-u) ∧
          ∀ z ∈ MilnorFibres.Translations.Tr χ st m A₀ u,
            (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), z ∈ FLATCHARTS.Stc χ st m A → A₀ ⊆ A) ∧
              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  (↑τ z ∈ FLATCHARTS.Stc χ st m A ↔ z ∈ FLATCHARTS.Stc χ st m A) ∧
                    (z ∈ FLATCHARTS.Stc χ st m A →
                      ∀ a ∈ A, FLATCHARTS.QU χ st m A (↑τ z) a = FLATCHARTS.QU χ st m A z a + u a)) ∧
                (∀ (z' : (B →₀ ℝ) × (B →₀ ℝ)) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                    z ∈ FLATCHARTS.Stc χ st m A →
                      z' ∈ FLATCHARTS.Stc χ st m A →
                        (∀ a ∈ A, FLATCHARTS.QU χ st m A z' a = FLATCHARTS.QU χ st m A z a + u a) → z' = ↑τ z) ∧
                  (∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → (PLZ5.OnM M b (↑τ z) ↔ PLZ5.OnM M b z)) ∧
                    (∀ (w : W),
                        (∀ a ∈ A₀, VIII11M.Wa cs w a = a) →
                          (FUSSRAY.wL cs w) z ∈ MilnorFibres.Translations.Tr χ st m A₀ u ∧
                            ↑τ ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) (↑τ z)) ∧
                      EXTENDM.Aff χ st m (↑τ) z
```

```text
'MilnorFibres.Translations.translations' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ a ∉ A₀, u a = 0` (named `hu`)

`MilnorFibres.ShearMirrors.shears_keep`, file `MilnorFibres/ShortProofs/ShearMirrors.lean`

```lean
theorem MilnorFibres.ShearMirrors.shears_keep {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m)
  (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (S Sd : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ))
  (hS :
    ∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ∀ z ∈ FLATCHARTS.Stc χ st m A,
        (S t) z ∈ FLATCHARTS.Stc χ st m A ∧
          ∀ a ∈ A,
            FLATCHARTS.QU χ st m A ((S t) z) a =
              FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re)
  (hSd : ∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.ze χ m) ((Sd t) z) = (S (-t)) ((VIII11M.ze χ m) z)) (t : ℝ) :
  ((∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (S t) ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) ((S t) z)) ∧
      ∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b ((S t) z) ↔ PLZ5.OnM M b z) ∧
    (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (Sd t) ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) ((Sd t) z)) ∧
      ∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b ((Sd t) z) ↔ PLZ5.OnM M b z
```

```text
'MilnorFibres.ShearMirrors.shears_keep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), ∀ z ∈ FLATCHARTS.Stc χ st m A, (S t) z ∈ FLATCHARTS.Stc χ st m A ∧ ∀ a ∈ A, FLATCHARTS.QU χ st m A ((S t) z) a = FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re` (named `hS`)
  - `∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.ze χ m) ((Sd t) z) = (S (-t)) ((VIII11M.ze χ m) z)` (named `hSd`)

`MilnorFibres.ShearMirrors.rotation_group`, file `MilnorFibres/ShortProofs/ShearMirrors.lean`

```lean
theorem MilnorFibres.ShearMirrors.rotation_group {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m)
  (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
      PLZ5.IsRot cs χ st m ro →
        ∀ (t : ℝ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)),
          ¬FLATCHARTS.OnMir cs z₀ →
            ¬FLATCHARTS.OnMir cs ((ro t) z₀) ∧
              ∃ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) (c' :
                OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                EXTENDM.FCh χ st m z₀ c ∧
                  EXTENDM.FCh χ st m ((ro t) z₀) c' ∧
                    ∃ (L : (B → ℂ) →ₗ[ℂ] B → ℂ),
                      ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
                        z ∈ c.source ∧ (ro t) z ∈ c'.source ∧ ↑c' ((ro t) z) = L (↑c z)
```

```text
'MilnorFibres.ShearMirrors.rotation_group' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.FlatSymmetries.translation_affine`, file `MilnorFibres/ShortProofs/FlatSymmetries.lean`

```lean
theorem MilnorFibres.FlatSymmetries.translation_affine {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ} (hu : ∀ a ∉ A₀, u a = 0)
  (τ : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ))
  (hτ :
    ∀ z ∈ MilnorFibres.Translations.Tr χ st m A₀ u,
      ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
        z ∈ FLATCHARTS.Stc χ st m A →
          τ z ∈ FLATCHARTS.Stc χ st m A ∧ ∀ a ∈ A, FLATCHARTS.QU χ st m A (τ z) a = FLATCHARTS.QU χ st m A z a + u a)
  (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) :
  z₀ ∈ MilnorFibres.Translations.Tr χ st m A₀ u →
    ¬FLATCHARTS.OnMir cs z₀ →
      ¬FLATCHARTS.OnMir cs (τ z₀) ∧
        (∃ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), EXTENDM.FCh χ st m z₀ c) ∧
          (∃ (c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), EXTENDM.FCh χ st m (τ z₀) c') ∧
            ∀ (c c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
              EXTENDM.FCh χ st m z₀ c →
                EXTENDM.FCh χ st m (τ z₀) c' →
                  ∃ (L : (B → ℂ) →ₗ[ℂ] B → ℂ) (b : B → ℂ),
                    ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, z ∈ c.source ∧ τ z ∈ c'.source ∧ ↑c' (τ z) = L (↑c z) + b
```

```text
'MilnorFibres.FlatSymmetries.translation_affine' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ a ∉ A₀, u a = 0` (named `hu`)
  - `∀ z ∈ MilnorFibres.Translations.Tr χ st m A₀ u, ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), z ∈ FLATCHARTS.Stc χ st m A → τ z ∈ FLATCHARTS.Stc χ st m A ∧ ∀ a ∈ A, FLATCHARTS.QU χ st m A (τ z) a = FLATCHARTS.QU χ st m A z a + u a` (named `hτ`)
  - `z₀ ∈ MilnorFibres.Translations.Tr χ st m A₀ u`
  - `¬FLATCHARTS.OnMir cs z₀`

`MilnorFibres.FlatSymmetries.rotation_continued`, file `MilnorFibres/ShortProofs/FlatSymmetries.lean`

```lean
theorem MilnorFibres.FlatSymmetries.rotation_continued {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)} (hR : PLZ5.IsRot cs χ st m ro) {z₀ : (B →₀ ℝ) × (B →₀ ℝ)}
  (hz : ¬FLATCHARTS.OnMir cs z₀) (c : ℝ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))
  (hc : ∀ (s : ℝ), EXTENDM.FCh χ st m ((ro s) z₀) (c s))
  (hcc : ∀ (s : ℝ), ∀ᶠ (s' : ℝ) in nhds s, ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds ((ro s') z₀), ↑(c s') z = ↑(c s) z)
  (t : ℝ) : ↑(c t) ((ro t) z₀) = Complex.exp (↑t * Complex.I) • ↑(c 0) z₀
```

```text
'MilnorFibres.FlatSymmetries.rotation_continued' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)
  - `¬FLATCHARTS.OnMir cs z₀` (named `hz`)
  - `∀ (s : ℝ), EXTENDM.FCh χ st m ((ro s) z₀) (c s)` (named `hc`)
  - `∀ (s : ℝ), ∀ᶠ (s' : ℝ) in nhds s, ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds ((ro s') z₀), ↑(c s') z = ↑(c s) z` (named `hcc`)

`MilnorFibres.ChartContinuation.continued_chart`, file `MilnorFibres/ShortProofs/ChartContinuation.lean`

```lean
theorem MilnorFibres.ChartContinuation.continued_chart {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)} (hR : PLZ5.IsRot cs χ st m ro) {z₀ : (B →₀ ℝ) × (B →₀ ℝ)}
  (hz : ¬FLATCHARTS.OnMir cs z₀) {c₀ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)}
  (h₀ : EXTENDM.FCh χ st m z₀ c₀) :
  ∃ (c : ℝ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
    (∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, ↑(c 0) z = ↑c₀ z) ∧
      (∀ (s : ℝ), EXTENDM.FCh χ st m ((ro s) z₀) (c s)) ∧
        (∀ (s : ℝ), ∀ᶠ (s' : ℝ) in nhds s, ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds ((ro s') z₀), ↑(c s') z = ↑(c s) z) ∧
          ∀ (t : ℝ), ↑(c t) ((ro t) z₀) = Complex.exp (↑t * Complex.I) • ↑c₀ z₀
```

```text
'MilnorFibres.ChartContinuation.continued_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)
  - `¬FLATCHARTS.OnMir cs z₀` (named `hz`)
  - `EXTENDM.FCh χ st m z₀ c₀` (named `h₀`)

`MilnorFibres.SymmetriesAllLevels.shear_product_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.shear_product_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (S : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
    MilnorFibres.ShearProduct.IsShearR cs χ st m S ∧
      (∀ (S' : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ)),
          (∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              ∀ z ∈ FLATCHARTS.Stc χ st m A,
                S' t z ∈ FLATCHARTS.Stc χ st m A ∧
                  ∀ a ∈ A,
                    FLATCHARTS.QU χ st m A (S' t z) a =
                      FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re) →
            ∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), S' t z = (S t) z) ∧
        ∃ (Sd : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
          (∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.ze χ m) ((Sd t) z) = (S (-t)) ((VIII11M.ze χ m) z)) ∧
            Function.Injective ⇑(VIII11M.ze χ m) ∧
              (∀ (t : ℝ) (A' : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  ∀ z ∈ FLATCHARTS.Std χ st m A',
                    (Sd t) z ∈ FLATCHARTS.Std χ st m A' ∧
                      ∀ b ∈ A',
                        FLATCHARTS.QL χ st m A' ((Sd t) z) b =
                          FLATCHARTS.QL χ st m A' z b + ↑t * ↑(FLATCHARTS.QL χ st m A' z b).im) ∧
                ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
                  PLZ5.IsRot cs χ st m ro →
                    ∀ (t : ℝ),
                      |t| < Real.pi →
                        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                          (ro t) z = (Sd (-Real.tan (t / 2))) ((S (Real.sin t)) ((Sd (-Real.tan (t / 2))) z))
```

```text
'MilnorFibres.SymmetriesAllLevels.shear_product_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)

`MilnorFibres.SymmetriesAllLevels.shears_keep_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.shears_keep_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (S Sd : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ))
  (hS :
    ∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ∀ z ∈ FLATCHARTS.Stc χ st m A,
        (S t) z ∈ FLATCHARTS.Stc χ st m A ∧
          ∀ a ∈ A,
            FLATCHARTS.QU χ st m A ((S t) z) a =
              FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re)
  (hSd : ∀ (t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (VIII11M.ze χ m) ((Sd t) z) = (S (-t)) ((VIII11M.ze χ m) z)) (t : ℝ) :
  ((∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (S t) ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) ((S t) z)) ∧
      ∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b ((S t) z) ↔ PLZ5.OnM M b z) ∧
    (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), (Sd t) ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) ((Sd t) z)) ∧
      ∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b ((Sd t) z) ↔ PLZ5.OnM M b z
```

```text
'MilnorFibres.SymmetriesAllLevels.shears_keep_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `S` has the printed formula of `σ'`, and `Sd` the relation `ζ σ_t = σ'_(-t) ζ`

`MilnorFibres.SymmetriesAllLevels.rotation_group_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.rotation_group_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
      PLZ5.IsRot cs χ st m ro →
        ∀ (t : ℝ) (z₀ : (B →₀ ℝ) × (B →₀ ℝ)),
          ¬FLATCHARTS.OnMir cs z₀ →
            ¬FLATCHARTS.OnMir cs ((ro t) z₀) ∧
              ∃ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) (c' :
                OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                EXTENDM.FCh χ st m z₀ c ∧
                  EXTENDM.FCh χ st m ((ro t) z₀) c' ∧
                    ∃ (L : (B → ℂ) →ₗ[ℂ] B → ℂ),
                      ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀,
                        z ∈ c.source ∧ (ro t) z ∈ c'.source ∧ ↑c' ((ro t) z) = L (↑c z)
```

```text
'MilnorFibres.SymmetriesAllLevels.rotation_group_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)

`MilnorFibres.SymmetriesAllLevels.rotation_continued_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.rotation_continued_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)} (hR : PLZ5.IsRot cs χ st m ro) {z₀ : (B →₀ ℝ) × (B →₀ ℝ)}
  (hz : ¬FLATCHARTS.OnMir cs z₀) (c : ℝ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))
  (hc : ∀ (s : ℝ), EXTENDM.FCh χ st m ((ro s) z₀) (c s))
  (hcc : ∀ (s : ℝ), ∀ᶠ (s' : ℝ) in nhds s, ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds ((ro s') z₀), ↑(c s') z = ↑(c s) z)
  (t : ℝ) : ↑(c t) ((ro t) z₀) = Complex.exp (↑t * Complex.I) • ↑(c 0) z₀
```

```text
'MilnorFibres.SymmetriesAllLevels.rotation_continued_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `ro` is the group of the rotations; `z₀` is on no mirror; `c` is a continuation of a flat chart along the path

`MilnorFibres.SymmetriesAllLevels.continued_chart_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.continued_chart_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)} (hR : PLZ5.IsRot cs χ st m ro) {z₀ : (B →₀ ℝ) × (B →₀ ℝ)}
  (hz : ¬FLATCHARTS.OnMir cs z₀) {c₀ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)}
  (h₀ : EXTENDM.FCh χ st m z₀ c₀) :
  ∃ (c : ℝ → OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
    (∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, ↑(c 0) z = ↑c₀ z) ∧
      (∀ (s : ℝ), EXTENDM.FCh χ st m ((ro s) z₀) (c s)) ∧
        (∀ (s : ℝ), ∀ᶠ (s' : ℝ) in nhds s, ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds ((ro s') z₀), ↑(c s') z = ↑(c s) z) ∧
          ∀ (t : ℝ), ↑(c t) ((ro t) z₀) = Complex.exp (↑t * Complex.I) • ↑c₀ z₀
```

```text
'MilnorFibres.SymmetriesAllLevels.continued_chart_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `ro` is the group of the rotations; `z₀` is on no mirror; `c₀` is a flat chart at `z₀`

`MilnorFibres.SymmetriesAllLevels.translations_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.translations_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ} (hu : ∀ a ∉ A₀, u a = 0) :
  IsOpen (MilnorFibres.Translations.Tr χ st m A₀ u) ∧
    ∃ (τ : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) ((B →₀ ℝ) × (B →₀ ℝ))),
      τ.source = MilnorFibres.Translations.Tr χ st m A₀ u ∧
        τ.target = MilnorFibres.Translations.Tr χ st m A₀ (-u) ∧
          ∀ z ∈ MilnorFibres.Translations.Tr χ st m A₀ u,
            (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))), z ∈ FLATCHARTS.Stc χ st m A → A₀ ⊆ A) ∧
              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  (↑τ z ∈ FLATCHARTS.Stc χ st m A ↔ z ∈ FLATCHARTS.Stc χ st m A) ∧
                    (z ∈ FLATCHARTS.Stc χ st m A →
                      ∀ a ∈ A, FLATCHARTS.QU χ st m A (↑τ z) a = FLATCHARTS.QU χ st m A z a + u a)) ∧
                (∀ (z' : (B →₀ ℝ) × (B →₀ ℝ)) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                    z ∈ FLATCHARTS.Stc χ st m A →
                      z' ∈ FLATCHARTS.Stc χ st m A →
                        (∀ a ∈ A, FLATCHARTS.QU χ st m A z' a = FLATCHARTS.QU χ st m A z a + u a) → z' = ↑τ z) ∧
                  (∀ (b : B →₀ ℝ), PLZ5.IsRoot cs b → (PLZ5.OnM M b (↑τ z) ↔ PLZ5.OnM M b z)) ∧
                    (∀ (w : W),
                        (∀ a ∈ A₀, VIII11M.Wa cs w a = a) →
                          (FUSSRAY.wL cs w) z ∈ MilnorFibres.Translations.Tr χ st m A₀ u ∧
                            ↑τ ((FUSSRAY.wL cs w) z) = (FUSSRAY.wL cs w) (↑τ z)) ∧
                      EXTENDM.Aff χ st m (↑τ) z
```

```text
'MilnorFibres.SymmetriesAllLevels.translations_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `u` is `0` outside `A₀`

`MilnorFibres.SymmetriesAllLevels.translation_affine_all`, file `MilnorFibres/ShortProofs/SymmetriesAllLevels.lean`

```lean
theorem MilnorFibres.SymmetriesAllLevels.translation_affine_all {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))} {u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ} (hu : ∀ a ∉ A₀, u a = 0)
  (τ : (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ))
  (hτ :
    ∀ z ∈ MilnorFibres.Translations.Tr χ st m A₀ u,
      ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
        z ∈ FLATCHARTS.Stc χ st m A →
          τ z ∈ FLATCHARTS.Stc χ st m A ∧ ∀ a ∈ A, FLATCHARTS.QU χ st m A (τ z) a = FLATCHARTS.QU χ st m A z a + u a)
  (z₀ : (B →₀ ℝ) × (B →₀ ℝ)) :
  z₀ ∈ MilnorFibres.Translations.Tr χ st m A₀ u →
    ¬FLATCHARTS.OnMir cs z₀ →
      ¬FLATCHARTS.OnMir cs (τ z₀) ∧
        (∃ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), EXTENDM.FCh χ st m z₀ c) ∧
          (∃ (c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), EXTENDM.FCh χ st m (τ z₀) c') ∧
            ∀ (c c' : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
              EXTENDM.FCh χ st m z₀ c →
                EXTENDM.FCh χ st m (τ z₀) c' →
                  ∃ (L : (B → ℂ) →ₗ[ℂ] B → ℂ) (b : B → ℂ),
                    ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, z ∈ c.source ∧ τ z ∈ c'.source ∧ ↑c' (τ z) = L (↑c z) + b
```

```text
'MilnorFibres.SymmetriesAllLevels.translation_affine_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m`
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`; it fixes `st`)
  - `u` is `0` outside `A₀`; `τ` has the printed formula on the open set

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`MilnorFibres.ShearProduct.IsShearR`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-shearproduct-isshearr), [`FLATCHARTS.Stc`](VERIFY-DEFINITIONS.md#def-flatcharts-stc), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`VIII11M.ze`](VERIFY-DEFINITIONS.md#def-viii11m-ze), [`FLATCHARTS.Std`](VERIFY-DEFINITIONS.md#def-flatcharts-std), [`FLATCHARTS.QL`](VERIFY-DEFINITIONS.md#def-flatcharts-ql), [`PLZ5.IsRot`](VERIFY-DEFINITIONS.md#def-plz5-isrot), [`MilnorFibres.Translations.Tr`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-translations-tr), [`PLZ5.IsRoot`](VERIFY-DEFINITIONS.md#def-plz5-isroot), [`PLZ5.OnM`](VERIFY-DEFINITIONS.md#def-plz5-onm), [`VIII11M.Wa`](VERIFY-DEFINITIONS.md#def-viii11m-wa), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`EXTENDM.Aff`](VERIFY-DEFINITIONS.md#def-extendm-aff), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`EXTENDM.FCh`](VERIFY-DEFINITIONS.md#def-extendm-fch).

### A.11, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.11

**Printed text.**

> Let $z\in\cM$. There is a facet $A$ at $z$ with $\Im Q^A(z)_x\ge0$ for all $x\in A\setminus\supp\psi(z)$. For small $\eps>0$ let $z_1=\varrho_{-\eps}z$ and $A_\eps=\supp\psi(z_1)$. Then $Q^{A_1}(z_1)_x=0$ for each facet $A_1$ at $z_1$ and each $x\in A_1\setminus A_\eps$. The smallest flat that contains $z$ is spanned by the $y_v$, $v\in A_\eps$, and has dimension $|A_\eps|$. The face $A_\eps$ is empty only for $z=0$.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.PeriodAppendix.tilt_flat`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.tilt_flat {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
      PLZ5.IsRot cs χ st m ro →
        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
          (∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              z ∈ FLATCHARTS.Stc χ st m A ∧
                ∀ x ∈ A, FLATCHARTS.psiV χ st m z x = 0 → 0 ≤ (FLATCHARTS.QU χ st m A z x).im) ∧
            ∃ ε₀ > 0,
              ∀ (ε : ℝ),
                0 < ε →
                  ε < ε₀ →
                    ∃ (E : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                      (∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), v ∈ E ↔ FLATCHARTS.psiV χ st m ((ro (-ε)) z) v ≠ 0) ∧
                        (∀ (A₁ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                            (ro (-ε)) z ∈ FLATCHARTS.Stc χ st m A₁ →
                              ∀ x ∈ A₁, x ∉ E → FLATCHARTS.QU χ st m A₁ ((ro (-ε)) z) x = 0) ∧
                          PLZ5.FlatOf cs z = PLZ5.SpanY E ∧
                            Module.finrank ℝ ↥(PLZ5.FlatOf cs z) = E.card ∧ (E = ∅ → z = 0)
```

```text
'MilnorFibres.PeriodAppendix.tilt_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.tilt_flat`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.tilt_flat {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
      PLZ5.IsRot cs χ st m ro →
        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
          (∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              z ∈ FLATCHARTS.Stc χ st m A ∧
                ∀ x ∈ A, FLATCHARTS.psiV χ st m z x = 0 → 0 ≤ (FLATCHARTS.QU χ st m A z x).im) ∧
            ∃ ε₀ > 0,
              ∀ (ε : ℝ),
                0 < ε →
                  ε < ε₀ →
                    ∃ (E : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                      (∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), v ∈ E ↔ FLATCHARTS.psiV χ st m ((ro (-ε)) z) v ≠ 0) ∧
                        (∀ (A₁ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                            (ro (-ε)) z ∈ FLATCHARTS.Stc χ st m A₁ →
                              ∀ x ∈ A₁, x ∉ E → FLATCHARTS.QU χ st m A₁ ((ro (-ε)) z) x = 0) ∧
                          PLZ5.FlatOf cs z = PLZ5.SpanY E ∧
                            Module.finrank ℝ ↥(PLZ5.FlatOf cs z) = E.card ∧ (E = ∅ → z = 0)
```

```text
'AllLevels.tilt_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`PLZ5.IsRot`](VERIFY-DEFINITIONS.md#def-plz5-isrot), [`FLATCHARTS.Stc`](VERIFY-DEFINITIONS.md#def-flatcharts-stc), [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`PLZ5.FlatOf`](VERIFY-DEFINITIONS.md#def-plz5-flatof), [`PLZ5.SpanY`](VERIFY-DEFINITIONS.md#def-plz5-spany).

### A.12, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.12

**Printed text.**

> \begin{enumerate}
> \item Let $k\in I_1$ and $b=(-1,k)$. For $0\le j<m$ the previous complement of $b[-j]$ among the complements of $O\setminus\{v_k\}$ is $b[-j-1]$, and the sum in (A.4) is empty. The previous complement of $b[-m]$ is $\sh^{-1}b$, with $c_e=\Gamma_{ik}$ at $e=\sh^{-1}(0,i)$, $i\in I_0$.
> \item Let $i\in I_0$. The previous complement of $(0,i)$ is $(-2,i)$, with $c_e=\Gamma_{ik}$ at $e=(-1,k)$, $k\in I_1$. For $0\le j<m$ the previous complement of $(-2,i)[-j]$ is $(-2,i)[-j-1]$, with an empty sum, and $(-2,i)[-m]=\sh^{-1}(0,i)$.
> \end{enumerate}

**Status:** proved. **Assumptions:** none.

`MilnorFibres.BaseComplements.base_new`, file `MilnorFibres/ShortProofs/BaseComplements.lean`

```lean
theorem MilnorFibres.BaseComplements.base_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  VIII11M.IsCl χ st m (PLZ5.OC χ st m) ∧
    (∀ (k : B),
        χ.colour k = true →
          (∀ j < m,
              PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (-1, k)) ((VIII11M.dn χ st)^[j] (-1, k))
                ((VIII11M.dn χ st)^[j + 1] (-1, k)) ∅ (fun (i : B) ↦ (0, i)) 0) ∧
            PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (-1, k)) ((VIII11M.dn χ st)^[m] (-1, k))
              (FUSSPL.shk χ st m (-1) (-1, k)) {i : B | χ.colour i = false}
              (fun (i : B) ↦ FUSSPL.shk χ st m (-1) (0, i)) fun (i : B) ↦ PLZ5.Gam M i k) ∧
      ∀ (i : B),
        χ.colour i = false →
          (PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (0, i)) (0, i) (-2, i) {k : B | χ.colour k = true}
              (fun (k : B) ↦ (-1, k)) fun (k : B) ↦ PLZ5.Gam M i k) ∧
            (∀ j < m,
                PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (0, i)) ((VIII11M.dn χ st)^[j] (-2, i))
                  ((VIII11M.dn χ st)^[j + 1] (-2, i)) ∅ (fun (k : B) ↦ (-1, k)) 0) ∧
              (VIII11M.dn χ st)^[m] (-2, i) = FUSSPL.shk χ st m (-1) (0, i)
```

```text
'MilnorFibres.BaseComplements.base_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`MilnorFibres.PeriodAppendix.base_complements`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.base_complements {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  VIII11M.IsCl χ st m (PLZ5.OC χ st m) ∧
    (∀ (k : B),
        χ.colour k = true →
          (∀ j < m,
              PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (-1, k)) ((VIII11M.dn χ st)^[j] (-1, k))
                ((VIII11M.dn χ st)^[j + 1] (-1, k)) ∅ (fun (i : B) ↦ (0, i)) 0) ∧
            PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (-1, k)) ((VIII11M.dn χ st)^[m] (-1, k))
              (FUSSPL.shk χ st m (-1) (-1, k)) {i : B | χ.colour i = false}
              (fun (i : B) ↦ FUSSPL.shk χ st m (-1) (0, i)) fun (i : B) ↦ PLZ5.Gam M i k) ∧
      ∀ (i : B),
        χ.colour i = false →
          (PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (0, i)) (0, i) (-2, i) {k : B | χ.colour k = true}
              (fun (k : B) ↦ (-1, k)) fun (k : B) ↦ PLZ5.Gam M i k) ∧
            (∀ j < m,
                PLZ5.Prev χ st m (FIVEFLIPS.Rem χ st m (PLZ5.OC χ st m) (0, i)) ((VIII11M.dn χ st)^[j] (-2, i))
                  ((VIII11M.dn χ st)^[j + 1] (-2, i)) ∅ (fun (k : B) ↦ (-1, k)) 0) ∧
              (VIII11M.dn χ st)^[m] (-2, i) = FUSSPL.shk χ st m (-1) (0, i)
```

```text
'MilnorFibres.PeriodAppendix.base_complements' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`PLZ5.OC`](VERIFY-DEFINITIONS.md#def-plz5-oc), [`PLZ5.Prev`](VERIFY-DEFINITIONS.md#def-plz5-prev), [`FIVEFLIPS.Rem`](VERIFY-DEFINITIONS-2.md#def-fiveflips-rem), [`VIII11M.dn`](VERIFY-DEFINITIONS.md#def-viii11m-dn), [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk), [`PLZ5.Gam`](VERIFY-DEFINITIONS.md#def-plz5-gam).

### A.13, proposition

Heading in `CORRESPONDENCE.md`: Proposition A.13

**Printed text.**

> There is a homeomorphism $\Psi\colon\cM\to\VC$ with $\Psi(0)=0$ and $\Psi(C)=C$ that commutes with $W$, complex conjugation and $\zeta$ and satisfies $\Psi(r^\kappa z)=r\Psi(z)$ for $r>0$ and $\Psi(\varrho_{\kappa t}z)=e^{\ii t}\Psi(z)$ for $t\in\R$. For the functions $q_j$ of Lemma 3.2, scaled suitably, $q_j\circ\Psi=Q_j$ on $C$, with $Q_j$ as in (A.17). The restriction of $\Psi$ to $\cM^\circ$ is a biholomorphic map onto $\Vreg$, and $f\mapsto f\circ\Psi$ is an isomorphism from the local system of the flat functions onto $\cS^{\cM}$ that maps the real flat functions to the real ones. If we join $\inter\St(O)$ with $C$ by the paths of the first line of (A.17), then $\Psi$ carries the loops $T_j$ of (A.16) to the loops $T_j$ of (3.3). If we join it with $\zeta^{-m}C$ by the paths of the second line, then $\Psi$ carries them to the images of the loops $T_j$ of (3.3) under the multiplication by $\zeta^{-m}$.

**Status:** proved. **Assumptions:** none for the theorems in the column lean; the second proof has Proposition A.16 and Lemma A.17 as hypotheses and gives the period map only; the theorems with the names RealForms.* and AllLevels.* and LV1.* are for every m >= 1, the others are for m >= 2; RealForms.full_period_map_real has all of the proposition with the clause on the real flat functions.

`MilnorFibres.BaseLoops.full_loops_new`, file `MilnorFibres/ShortProofs/BaseLoops.lean`

```lean
theorem MilnorFibres.BaseLoops.full_loops_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro) :
  ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
    PLZ5.FullSt cs χ m st ro Ψ ∧
      (∃ (p : B → (B → ℂ) → ℂ),
          PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) p ∧
            ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
              PLZ5.Cham M z →
                ∀ (l : B),
                  PLZ5.QC χ m false z l = ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))) ∧
        ∀ (σ : Bool) (j : B) (x : B → ℝ),
          (∀ (l : B), l ≠ j → 0 < x l) →
            ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
              ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                γ 0 = PLZ5.ZQ χ m σ (Function.update x j δ) 0 ∧
                  γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
                    (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                      (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                          PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                        ∃ (a : PLZ5.Rg cs) (b : PLZ5.Rg cs) (a' : PLZ5.Rg cs) (b' : PLZ5.Rg cs) (κ : Path a b) (g :
                          Path a a') (κ' : Path a' b') (h : Path b b'),
                          (∀ (t : ↑unitInterval),
                              ↑(κ t) =
                                CLFOLDOPP.vc cs
                                  ((CLCHART.toVC cs) (Ψ (PLZ5.ZQ χ m σ (Function.update x j δ) (↑t * ↑m))))) ∧
                            (∀ (t : ↑unitInterval),
                                ↑(g t) =
                                  CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ (γ (↑t * ((↑m + 1) * Real.pi + 1)))))) ∧
                              (∀ (t : ↑unitInterval), ↑(κ' t) = (CLHREAL.wC cs (cs.simple j)) ↑(κ t)) ∧
                                (∀ (t : ↑unitInterval),
                                    ↑(h t) =
                                      PLZ5.zq χ m σ •
                                        PLZ5.hf M j
                                          (CLFOLDOPP.vc cs
                                            ((CLCHART.toVC cs) (Ψ (PLZ5.chP M (Function.update x j δ)))))
                                          ↑t) ∧
                                  ((κ.symm.trans g).trans κ').Homotopic h
```

```text
'MilnorFibres.BaseLoops.full_loops_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)

`MilnorFibres.BaseLoops.full_c_new`, file `MilnorFibres/ShortProofs/BaseLoops.lean`

```lean
theorem MilnorFibres.BaseLoops.full_c_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro) :
  ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
    PLZ5.FullSt cs χ m st ro Ψ ∧
      ∃ (p : B → (B → ℂ) → ℂ),
        PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) p ∧
          ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
            PLZ5.Cham M z →
              ∀ (l : B), PLZ5.QC χ m false z l = ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))
```

```text
'MilnorFibres.BaseLoops.full_c_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)

`MilnorFibres.BaseLoops.qc_path_new`, file `MilnorFibres/ShortProofs/BaseLoops.lean`

```lean
theorem MilnorFibres.BaseLoops.qc_path_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (σ : Bool) {x : B → ℝ} (hx : ∀ (l : B), 0 < x l) :
  (Continuous fun (t : ℝ) ↦ PLZ5.ZQ χ m σ x (t * ↑m)) ∧
    (∀ t ∈ Set.Icc 0 1, PLZ5.ZQ χ m σ x (t * ↑m) ∈ PLZ5.CC χ m ∧ ¬FLATCHARTS.OnMir cs (PLZ5.ZQ χ m σ x (t * ↑m))) ∧
      PLZ5.ZQ χ m σ x (0 * ↑m) = ∑ l : B, x l • VIII11M.rv χ m false (PLZ5.vO cs χ st m l) ∧
        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) (PLZ5.ZQ χ m σ x (0 * ↑m)) ∧
          (∀ (l : B),
              FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) (PLZ5.ZQ χ m σ x (0 * ↑m)) (PLZ5.vO cs χ st m l) = ↑(x l)) ∧
            PLZ5.ZQ χ m σ x (1 * ↑m) = PLZ5.chE χ m σ x ∧
              ∀ (l : B),
                (∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                    PLZ5.FCt χ st m (fun (t : ℝ) ↦ PLZ5.ZQ χ m σ x (t * ↑m)) G ∧
                      G 0 =ᶠ[nhds (PLZ5.ZQ χ m σ x (0 * ↑m))] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                        FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)) ∧
                  ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                    PLZ5.FCt χ st m (fun (t : ℝ) ↦ PLZ5.ZQ χ m σ x (t * ↑m)) G →
                      (G 0 =ᶠ[nhds (PLZ5.ZQ χ m σ x (0 * ↑m))] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                          FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)) →
                        G 1 (PLZ5.chE χ m σ x) = PLZ5.QCc χ m σ l * ↑(x l) ∧
                          ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds (PLZ5.chE χ m σ x),
                            ∀ (y : B → ℝ), (∀ (i : B), 0 < y i) → z = PLZ5.chE χ m σ y → G 1 z = PLZ5.QC χ m σ z l
```

```text
'MilnorFibres.BaseLoops.qc_path_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ (l : B), 0 < x l` (named `hx`)

`MilnorFibres.BaseLoops.loopO_new`, file `MilnorFibres/ShortProofs/BaseLoops.lean`

```lean
theorem MilnorFibres.BaseLoops.loopO_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (j : B) {x : B → ℝ} (hx : ∀ (l : B), l ≠ j → 0 < x l) {z0 : (B →₀ ℝ) × (B →₀ ℝ)}
  (hz0 :
    PLZ5.AtC χ st m (CONFN.vs (PLZ5.vO cs χ st m)) (PLZ5.vO cs χ st m) z0 fun (l : B) ↦ ↑(Function.update x j 0 l))
  {U : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hU : U ∈ nhds z0) :
  ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    ∀ (z1 : (B →₀ ℝ) × (B →₀ ℝ)),
      (PLZ5.AtC χ st m (CONFN.vs (PLZ5.vO cs χ st m)) (PLZ5.vO cs χ st m) z1 fun (l : B) ↦
          ↑(Function.update x j δ l)) →
        ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
          Continuous γ ∧
            γ 0 = z1 ∧
              γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) z1 ∧
                (∀ φ ∈ Set.Icc 0 ((↑m + 1) * Real.pi + 1), ¬FLATCHARTS.OnMir cs (γ φ) ∧ γ φ ∈ U) ∧
                  (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                    (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                      ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                        PLZ5.FCt χ st m (fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi + 1))) G →
                          ∀ (T : B → ℝ),
                            (G 0 =ᶠ[nhds z1] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                                ∑ l : B, ↑(T l) * FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)) →
                              ((∀ t ∈ Set.Icc 0 1,
                                    t * ((↑m + 1) * Real.pi + 1) ≤ (↑m + 1) * Real.pi →
                                      G t (γ (t * ((↑m + 1) * Real.pi + 1))) =
                                        ↑(T j) * (↑δ * Complex.exp (↑(t * ((↑m + 1) * Real.pi + 1)) * Complex.I)) +
                                          ∑ l ∈ Finset.univ.erase j, ↑(T l) * ↑(x l)) ∧
                                  ((∀ (l : B), l ≠ j → T l = 0) →
                                    ∀ t ∈ Set.Icc 0 1,
                                      G t (γ (t * ((↑m + 1) * Real.pi + 1))) =
                                        ↑(T j) *
                                          (↑δ *
                                            Complex.exp (↑(PLZ5.ff m (t * ((↑m + 1) * Real.pi + 1))) * Complex.I)))) ∧
                                ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z1,
                                  G 1 ((FUSSRAY.wL cs (cs.simple j)) z) =
                                    ∑ l : B,
                                      ↑(PLZ5.TO χ m j T (m + 1) l) *
                                        FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)
```

```text
'MilnorFibres.BaseLoops.loopO_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ (l : B), l ≠ j → 0 < x l` (named `hx`)
  - `PLZ5.AtC χ st m (CONFN.vs (PLZ5.vO cs χ st m)) (PLZ5.vO cs χ st m) z0 fun (l : B) ↦ ↑(Function.update x j 0 l)` (named `hz0`)
  - `U ∈ nhds z0` (named `hU`)

`MilnorFibres.BaseLoops.loop_mono_new`, file `MilnorFibres/ShortProofs/BaseLoops.lean`

```lean
theorem MilnorFibres.BaseLoops.loop_mono_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {p : B → (B → ℂ) → ℂ}
  (hp : PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p) (j : B) {x : B → ℝ} (hx : ∀ (l : B), l ≠ j → 0 < x l)
  {U : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hU : U ∈ nhds (PLZ5.ZQ χ m false (Function.update x j 0) 0)) :
  ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
      γ 0 = PLZ5.ZQ χ m false (Function.update x j δ) 0 ∧
        γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
          (∀ φ ∈ Set.Icc 0 ((↑m + 1) * Real.pi + 1), γ φ ∈ U) ∧
            (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
              (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                  PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                ∀ (c : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                  (c = fun (t : ℝ) ↦
                      PLZ5.lpC cs m j (fun (s : ℝ) ↦ PLZ5.ZQ χ m false (Function.update x j δ) (s * ↑m)) γ (t * 3)) →
                    Continuous c ∧
                      (∀ t ∈ Set.Icc 0 1, ¬FLATCHARTS.OnMir cs (c t)) ∧
                        c 0 = PLZ5.chP M (Function.update x j δ) ∧
                          c 1 = (FUSSRAY.wL cs (cs.simple j)) (c 0) ∧
                            ∀ (k : B),
                              (∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                  PLZ5.FCt χ st m c G ∧
                                    G 0 =ᶠ[nhds (c 0)] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                                      ODDPLAN.uS χ m k * p k ((PLZ5.uM Φ') z)) ∧
                                ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                  PLZ5.FCt χ st m c G →
                                    (G 0 =ᶠ[nhds (c 0)] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                                        ODDPLAN.uS χ m k * p k ((PLZ5.uM Φ') z)) →
                                      ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds (c 0),
                                        G 1 ((FUSSRAY.wL cs (cs.simple j)) z) =
                                          Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k
                                            ((PLZ5.uM Φ') z)
```

```text
'MilnorFibres.BaseLoops.loop_mono_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p` (named `hp`)
  - `∀ (l : B), l ≠ j → 0 < x l` (named `hx`)
  - `U ∈ nhds (PLZ5.ZQ χ m false (Function.update x j 0) 0)` (named `hU`)

`MilnorFibres.BaseLoops.hf_dj_new`, file `MilnorFibres/ShortProofs/BaseLoops.lean`

```lean
theorem MilnorFibres.BaseLoops.hf_dj_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (hM : F16.IsIrreducible M) (cs : CoxeterSystem M W) (j : B) {y : B → ℂ}
  (hy : ∀ (l : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot l)) y).re)
  (hy0 : ((CLFOLDOPP.pr M (F16.simpleRoot j)) y).im = 0) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
  PLZ5.hf M j y t ∈ CLHREAL.Dj cs 1 j
```

```text
'MilnorFibres.BaseLoops.hf_dj_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `∀ (l : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot l)) y).re` (named `hy`)
  - `((CLFOLDOPP.pr M (F16.simpleRoot j)) y).im = 0` (named `hy0`)
  - `0 < t` (named `h0`)
  - `t < 1` (named `h1`)

`MilnorFibres.PeriodAppendix.full_period_map`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.full_period_map {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
      PLZ5.IsRot cs χ st m ro →
        ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
          PLZ5.FullSt cs χ m st ro Ψ ∧
            (∃ (p : B → (B → ℂ) → ℂ),
                PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) p ∧
                  ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                    PLZ5.Cham M z →
                      ∀ (l : B),
                        PLZ5.QC χ m false z l = ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))) ∧
              ∀ (σ : Bool) (j : B) (x : B → ℝ),
                (∀ (l : B), l ≠ j → 0 < x l) →
                  ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
                    ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                      γ 0 = PLZ5.ZQ χ m σ (Function.update x j δ) 0 ∧
                        γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
                          (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                            (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                                PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                              ∃ (a : PLZ5.Rg cs) (b : PLZ5.Rg cs) (a' : PLZ5.Rg cs) (b' : PLZ5.Rg cs) (κ : Path a b)
                                (g : Path a a') (κ' : Path a' b') (h : Path b b'),
                                (∀ (t : ↑unitInterval),
                                    ↑(κ t) =
                                      CLFOLDOPP.vc cs
                                        ((CLCHART.toVC cs) (Ψ (PLZ5.ZQ χ m σ (Function.update x j δ) (↑t * ↑m))))) ∧
                                  (∀ (t : ↑unitInterval),
                                      ↑(g t) =
                                        CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ (γ (↑t * ((↑m + 1) * Real.pi + 1)))))) ∧
                                    (∀ (t : ↑unitInterval), ↑(κ' t) = (CLHREAL.wC cs (cs.simple j)) ↑(κ t)) ∧
                                      (∀ (t : ↑unitInterval),
                                          ↑(h t) =
                                            PLZ5.zq χ m σ •
                                              PLZ5.hf M j
                                                (CLFOLDOPP.vc cs
                                                  ((CLCHART.toVC cs) (Ψ (PLZ5.chP M (Function.update x j δ)))))
                                                ↑t) ∧
                                        ((κ.symm.trans g).trans κ').Homotopic h
```

```text
'MilnorFibres.PeriodAppendix.full_period_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`RealForms.full_period_map_real`, file `MilnorFibres/ShortProofs/RealFlatFunctions.lean`

```lean
theorem RealForms.full_period_map_real {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
      Z3Flat.IsRl cs χ m R ∧
        (∀ (R' : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)), Z3Flat.IsRl cs χ m R' → R' = R) ∧
          ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
            PLZ5.IsRot cs χ st m ro →
              ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
                PLZ5.FullSt cs χ m st ro Ψ ∧
                  (∃ (p : B → (B → ℂ) → ℂ),
                      PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))
                          p ∧
                        ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                          PLZ5.Cham M z →
                            ∀ (l : B),
                              PLZ5.QC χ m false z l =
                                ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))) ∧
                    (∀ (σ : Bool) (j : B) (x : B → ℝ),
                        (∀ (l : B), l ≠ j → 0 < x l) →
                          ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
                            ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                              γ 0 = PLZ5.ZQ χ m σ (Function.update x j δ) 0 ∧
                                γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
                                  (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                                    (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                                        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                                      ∃ (a : PLZ5.Rg cs) (b : PLZ5.Rg cs) (a' : PLZ5.Rg cs) (b' : PLZ5.Rg cs) (κ :
                                        Path a b) (g : Path a a') (κ' : Path a' b') (h : Path b b'),
                                        (∀ (t : ↑unitInterval),
                                            ↑(κ t) =
                                              CLFOLDOPP.vc cs
                                                ((CLCHART.toVC cs)
                                                  (Ψ (PLZ5.ZQ χ m σ (Function.update x j δ) (↑t * ↑m))))) ∧
                                          (∀ (t : ↑unitInterval),
                                              ↑(g t) =
                                                CLFOLDOPP.vc cs
                                                  ((CLCHART.toVC cs) (Ψ (γ (↑t * ((↑m + 1) * Real.pi + 1)))))) ∧
                                            (∀ (t : ↑unitInterval), ↑(κ' t) = (CLHREAL.wC cs (cs.simple j)) ↑(κ t)) ∧
                                              (∀ (t : ↑unitInterval),
                                                  ↑(h t) =
                                                    PLZ5.zq χ m σ •
                                                      PLZ5.hf M j
                                                        (CLFOLDOPP.vc cs
                                                          ((CLCHART.toVC cs)
                                                            (Ψ (PLZ5.chP M (Function.update x j δ)))))
                                                        ↑t) ∧
                                                ((κ.symm.trans g).trans κ').Homotopic h) ∧
                      (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                          ¬FLATCHARTS.OnMir cs z ↔ (CLCHART.toVC cs) (Ψ z) ∈ CLCHART.Reg cs) ∧
                        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                            ¬FLATCHARTS.OnMir cs z →
                              ∃ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                                PLZ5.FlatCh cs χ st m c ∧ z ∈ c.source) ∧
                          ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                            PLZ5.FlatCh cs χ st m c →
                              ∀ z ∈ c.source,
                                ∃ (e : ↑(CLCHART.Reg cs)),
                                  ↑e = (CLCHART.toVC cs) (Ψ z) ∧
                                    (∀ (f : (B → ℂ) → ℂ),
                                        SOLM.IsSolm cs χ m f (CLFOLDOPP.vc cs ↑e) ↔
                                          ∃ (d : B → ℂ),
                                            ∀ᶠ (z' : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z,
                                              f (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z'))) =
                                                ∑ i : B, d i * ↑c z' i) ∧
                                      ∀ (f : (B → ℂ) → ℂ),
                                        f ∈ R e ↔
                                          ∃ (d : B → ℝ),
                                            ∀ᶠ (z' : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z,
                                              f (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z'))) =
                                                ∑ i : B, ↑(d i) * ↑c z' i
```

```text
'RealForms.full_period_map_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.full_period_map`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.full_period_map {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
      PLZ5.IsRot cs χ st m ro →
        ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
          PLZ5.FullSt cs χ m st ro Ψ ∧
            (∃ (p : B → (B → ℂ) → ℂ),
                PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) p ∧
                  ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                    PLZ5.Cham M z →
                      ∀ (l : B),
                        PLZ5.QC χ m false z l = ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))) ∧
              ∀ (σ : Bool) (j : B) (x : B → ℝ),
                (∀ (l : B), l ≠ j → 0 < x l) →
                  ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
                    ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                      γ 0 = PLZ5.ZQ χ m σ (Function.update x j δ) 0 ∧
                        γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
                          (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                            (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                                PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                              ∃ (a : PLZ5.Rg cs) (b : PLZ5.Rg cs) (a' : PLZ5.Rg cs) (b' : PLZ5.Rg cs) (κ : Path a b)
                                (g : Path a a') (κ' : Path a' b') (h : Path b b'),
                                (∀ (t : ↑unitInterval),
                                    ↑(κ t) =
                                      CLFOLDOPP.vc cs
                                        ((CLCHART.toVC cs) (Ψ (PLZ5.ZQ χ m σ (Function.update x j δ) (↑t * ↑m))))) ∧
                                  (∀ (t : ↑unitInterval),
                                      ↑(g t) =
                                        CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ (γ (↑t * ((↑m + 1) * Real.pi + 1)))))) ∧
                                    (∀ (t : ↑unitInterval), ↑(κ' t) = (CLHREAL.wC cs (cs.simple j)) ↑(κ t)) ∧
                                      (∀ (t : ↑unitInterval),
                                          ↑(h t) =
                                            PLZ5.zq χ m σ •
                                              PLZ5.hf M j
                                                (CLFOLDOPP.vc cs
                                                  ((CLCHART.toVC cs) (Ψ (PLZ5.chP M (Function.update x j δ)))))
                                                ↑t) ∧
                                        ((κ.symm.trans g).trans κ').Homotopic h
```

```text
'AllLevels.full_period_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`LV1.MilnorFibres.BaseLoops.full_loops_new`, file `MilnorFibres/ShortProofs/AllLevelsLoops.lean`

```lean
theorem LV1.MilnorFibres.BaseLoops.full_loops_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro) :
  ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
    PLZ5.FullSt cs χ m st ro Ψ ∧
      (∃ (p : B → (B → ℂ) → ℂ),
          PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) p ∧
            ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
              PLZ5.Cham M z →
                ∀ (l : B),
                  PLZ5.QC χ m false z l = ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))) ∧
        ∀ (σ : Bool) (j : B) (x : B → ℝ),
          (∀ (l : B), l ≠ j → 0 < x l) →
            ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
              ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                γ 0 = PLZ5.ZQ χ m σ (Function.update x j δ) 0 ∧
                  γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
                    (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                      (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                          PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                        ∃ (a : PLZ5.Rg cs) (b : PLZ5.Rg cs) (a' : PLZ5.Rg cs) (b' : PLZ5.Rg cs) (κ : Path a b) (g :
                          Path a a') (κ' : Path a' b') (h : Path b b'),
                          (∀ (t : ↑unitInterval),
                              ↑(κ t) =
                                CLFOLDOPP.vc cs
                                  ((CLCHART.toVC cs) (Ψ (PLZ5.ZQ χ m σ (Function.update x j δ) (↑t * ↑m))))) ∧
                            (∀ (t : ↑unitInterval),
                                ↑(g t) =
                                  CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ (γ (↑t * ((↑m + 1) * Real.pi + 1)))))) ∧
                              (∀ (t : ↑unitInterval), ↑(κ' t) = (CLHREAL.wC cs (cs.simple j)) ↑(κ t)) ∧
                                (∀ (t : ↑unitInterval),
                                    ↑(h t) =
                                      PLZ5.zq χ m σ •
                                        PLZ5.hf M j
                                          (CLFOLDOPP.vc cs
                                            ((CLCHART.toVC cs) (Ψ (PLZ5.chP M (Function.update x j δ)))))
                                          ↑t) ∧
                                  ((κ.symm.trans g).trans κ').Homotopic h
```

```text
'LV1.MilnorFibres.BaseLoops.full_loops_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)

`LV1.MilnorFibres.BaseLoops.full_c_new`, file `MilnorFibres/ShortProofs/AllLevelsLoops.lean`

```lean
theorem LV1.MilnorFibres.BaseLoops.full_c_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro) :
  ∃ (Ψ : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
    PLZ5.FullSt cs χ m st ro Ψ ∧
      ∃ (p : B → (B → ℂ) → ℂ),
        PLZ5.PNorm cs χ m (fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z))) p ∧
          ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
            PLZ5.Cham M z →
              ∀ (l : B), PLZ5.QC χ m false z l = ODDPLAN.uS χ m l * p l (CLFOLDOPP.vc cs ((CLCHART.toVC cs) (Ψ z)))
```

```text
'LV1.MilnorFibres.BaseLoops.full_c_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)

`LV1.MilnorFibres.BaseLoops.qc_path_new`, file `MilnorFibres/ShortProofs/AllLevelsPaths.lean`

```lean
theorem LV1.MilnorFibres.BaseLoops.qc_path_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (σ : Bool) {x : B → ℝ} (hx : ∀ (l : B), 0 < x l) :
  (Continuous fun (t : ℝ) ↦ PLZ5.ZQ χ m σ x (t * ↑m)) ∧
    (∀ t ∈ Set.Icc 0 1, PLZ5.ZQ χ m σ x (t * ↑m) ∈ PLZ5.CC χ m ∧ ¬FLATCHARTS.OnMir cs (PLZ5.ZQ χ m σ x (t * ↑m))) ∧
      PLZ5.ZQ χ m σ x (0 * ↑m) = ∑ l : B, x l • VIII11M.rv χ m false (PLZ5.vO cs χ st m l) ∧
        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) (PLZ5.ZQ χ m σ x (0 * ↑m)) ∧
          (∀ (l : B),
              FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) (PLZ5.ZQ χ m σ x (0 * ↑m)) (PLZ5.vO cs χ st m l) = ↑(x l)) ∧
            PLZ5.ZQ χ m σ x (1 * ↑m) = PLZ5.chE χ m σ x ∧
              ∀ (l : B),
                (∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                    PLZ5.FCt χ st m (fun (t : ℝ) ↦ PLZ5.ZQ χ m σ x (t * ↑m)) G ∧
                      G 0 =ᶠ[nhds (PLZ5.ZQ χ m σ x (0 * ↑m))] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                        FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)) ∧
                  ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                    PLZ5.FCt χ st m (fun (t : ℝ) ↦ PLZ5.ZQ χ m σ x (t * ↑m)) G →
                      (G 0 =ᶠ[nhds (PLZ5.ZQ χ m σ x (0 * ↑m))] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                          FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)) →
                        G 1 (PLZ5.chE χ m σ x) = PLZ5.QCc χ m σ l * ↑(x l) ∧
                          ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds (PLZ5.chE χ m σ x),
                            ∀ (y : B → ℝ), (∀ (i : B), 0 < y i) → z = PLZ5.chE χ m σ y → G 1 z = PLZ5.QC χ m σ z l
```

```text
'LV1.MilnorFibres.BaseLoops.qc_path_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ (l : B), 0 < x l` (named `hx`)

`LV1.MilnorFibres.BaseLoops.loopO_new`, file `MilnorFibres/ShortProofs/AllLevelsLoops.lean`

```lean
theorem LV1.MilnorFibres.BaseLoops.loopO_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (j : B) {x : B → ℝ} (hx : ∀ (l : B), l ≠ j → 0 < x l) {z0 : (B →₀ ℝ) × (B →₀ ℝ)}
  (hz0 :
    PLZ5.AtC χ st m (CONFN.vs (PLZ5.vO cs χ st m)) (PLZ5.vO cs χ st m) z0 fun (l : B) ↦ ↑(Function.update x j 0 l))
  {U : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hU : U ∈ nhds z0) :
  ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    ∀ (z1 : (B →₀ ℝ) × (B →₀ ℝ)),
      (PLZ5.AtC χ st m (CONFN.vs (PLZ5.vO cs χ st m)) (PLZ5.vO cs χ st m) z1 fun (l : B) ↦
          ↑(Function.update x j δ l)) →
        ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
          Continuous γ ∧
            γ 0 = z1 ∧
              γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) z1 ∧
                (∀ φ ∈ Set.Icc 0 ((↑m + 1) * Real.pi + 1), ¬FLATCHARTS.OnMir cs (γ φ) ∧ γ φ ∈ U) ∧
                  (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
                    (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                      ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                        PLZ5.FCt χ st m (fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi + 1))) G →
                          ∀ (T : B → ℝ),
                            (G 0 =ᶠ[nhds z1] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                                ∑ l : B, ↑(T l) * FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)) →
                              ((∀ t ∈ Set.Icc 0 1,
                                    t * ((↑m + 1) * Real.pi + 1) ≤ (↑m + 1) * Real.pi →
                                      G t (γ (t * ((↑m + 1) * Real.pi + 1))) =
                                        ↑(T j) * (↑δ * Complex.exp (↑(t * ((↑m + 1) * Real.pi + 1)) * Complex.I)) +
                                          ∑ l ∈ Finset.univ.erase j, ↑(T l) * ↑(x l)) ∧
                                  ((∀ (l : B), l ≠ j → T l = 0) →
                                    ∀ t ∈ Set.Icc 0 1,
                                      G t (γ (t * ((↑m + 1) * Real.pi + 1))) =
                                        ↑(T j) *
                                          (↑δ *
                                            Complex.exp (↑(PLZ5.ff m (t * ((↑m + 1) * Real.pi + 1))) * Complex.I)))) ∧
                                ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z1,
                                  G 1 ((FUSSRAY.wL cs (cs.simple j)) z) =
                                    ∑ l : B,
                                      ↑(PLZ5.TO χ m j T (m + 1) l) *
                                        FLATCHARTS.QU χ st m (PLZ5.OF cs χ st m) z (PLZ5.vO cs χ st m l)
```

```text
'LV1.MilnorFibres.BaseLoops.loopO_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `∀ (l : B), l ≠ j → 0 < x l` (named `hx`)
  - `PLZ5.AtC χ st m (CONFN.vs (PLZ5.vO cs χ st m)) (PLZ5.vO cs χ st m) z0 fun (l : B) ↦ ↑(Function.update x j 0 l)` (named `hz0`)
  - `U ∈ nhds z0` (named `hU`)

`LV1.MilnorFibres.BaseLoops.loop_mono_new`, file `MilnorFibres/ShortProofs/AllLevelsLoops.lean`

```lean
theorem LV1.MilnorFibres.BaseLoops.loop_mono_new {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') {p : B → (B → ℂ) → ℂ}
  (hp : PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p) (j : B) {x : B → ℝ} (hx : ∀ (l : B), l ≠ j → 0 < x l)
  {U : Set ((B →₀ ℝ) × (B →₀ ℝ))} (hU : U ∈ nhds (PLZ5.ZQ χ m false (Function.update x j 0) 0)) :
  ∀ᶠ (δ : ℝ) in nhdsWithin 0 (Set.Ioi 0),
    ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
      γ 0 = PLZ5.ZQ χ m false (Function.update x j δ) 0 ∧
        γ ((↑m + 1) * Real.pi + 1) = (FUSSRAY.wL cs (cs.simple j)) (γ 0) ∧
          (∀ φ ∈ Set.Icc 0 ((↑m + 1) * Real.pi + 1), γ φ ∈ U) ∧
            (PLZ5.IsLoop cs χ st m j fun (t : ℝ) ↦ γ (t * ((↑m + 1) * Real.pi))) ∧
              (∀ φ ∈ Set.Icc ((↑m + 1) * Real.pi) ((↑m + 1) * Real.pi + 1),
                  PLZ5.Inn χ st m (PLZ5.OF cs χ st m) ((FUSSRAY.wL cs (cs.simple j)) (γ φ))) ∧
                ∀ (c : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                  (c = fun (t : ℝ) ↦
                      PLZ5.lpC cs m j (fun (s : ℝ) ↦ PLZ5.ZQ χ m false (Function.update x j δ) (s * ↑m)) γ (t * 3)) →
                    Continuous c ∧
                      (∀ t ∈ Set.Icc 0 1, ¬FLATCHARTS.OnMir cs (c t)) ∧
                        c 0 = PLZ5.chP M (Function.update x j δ) ∧
                          c 1 = (FUSSRAY.wL cs (cs.simple j)) (c 0) ∧
                            ∀ (k : B),
                              (∃ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                  PLZ5.FCt χ st m c G ∧
                                    G 0 =ᶠ[nhds (c 0)] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                                      ODDPLAN.uS χ m k * p k ((PLZ5.uM Φ') z)) ∧
                                ∀ (G : ℝ → (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                  PLZ5.FCt χ st m c G →
                                    (G 0 =ᶠ[nhds (c 0)] fun (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
                                        ODDPLAN.uS χ m k * p k ((PLZ5.uM Φ') z)) →
                                      ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds (c 0),
                                        G 1 ((FUSSRAY.wL cs (cs.simple j)) z) =
                                          Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k
                                            ((PLZ5.uM Φ') z)
```

```text
'LV1.MilnorFibres.BaseLoops.loop_mono_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `EXTENDM.IsHolForm cs χ st m Φ'` (named `hH`)
  - `PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p` (named `hp`)
  - `∀ (l : B), l ≠ j → 0 < x l` (named `hx`)
  - `U ∈ nhds (PLZ5.ZQ χ m false (Function.update x j 0) 0)` (named `hU`)

`MilnorFibres.PeriodMap.period_of` (a second proof), file `MilnorFibres/ShortProofs/PeriodMap.lean`

```lean
theorem MilnorFibres.PeriodMap.period_of {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)}
  {𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))} (hR : PLZ5.IsRot cs χ st m ro)
  (hW : ∀ (w : W), PLZ5.Hol 𝒜 ⇑(FUSSRAY.wL cs w)) (hC : PLZ5.AHol 𝒜 ⇑(VIII11M.cjL B))
  (hL : MilnorFibres.PeriodMap.LocalModels cs χ st m 𝒜) {u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)}
  (hu : MilnorFibres.EvaluationMap.Eval χ m ro 𝒜 u) :
  ∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs), EXTENDM.IsHolForm cs χ st m Φ'
```

```text
'MilnorFibres.PeriodMap.period_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)
  - `∀ (w : W), PLZ5.Hol 𝒜 ⇑(FUSSRAY.wL cs w)` (named `hW`)
  - `PLZ5.AHol 𝒜 ⇑(VIII11M.cjL B)` (named `hC`)
  - `MilnorFibres.PeriodMap.LocalModels cs χ st m 𝒜` (named `hL`)
  - `MilnorFibres.EvaluationMap.Eval χ m ro 𝒜 u` (named `hu`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`PLZ5.IsRot`](VERIFY-DEFINITIONS.md#def-plz5-isrot), [`PLZ5.FullSt`](VERIFY-DEFINITIONS.md#def-plz5-fullst), [`PLZ5.PNorm`](VERIFY-DEFINITIONS.md#def-plz5-pnorm), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instAddCommGroupVC`](VERIFY.md#def-clchart-instaddcommgroupvc), [`CLCHART.instModuleRealVC`](VERIFY.md#def-clchart-instmodulerealvc), [`CLCHART.toVC`](VERIFY.md#def-clchart-tovc), [`PLZ5.Cham`](VERIFY-DEFINITIONS.md#def-plz5-cham), [`PLZ5.QC`](VERIFY-DEFINITIONS.md#def-plz5-qc), [`ODDPLAN.uS`](VERIFY.md#def-oddplan-us), [`PLZ5.ZQ`](VERIFY-DEFINITIONS.md#def-plz5-zq), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`PLZ5.IsLoop`](VERIFY-DEFINITIONS.md#def-plz5-isloop), [`PLZ5.Inn`](VERIFY-DEFINITIONS.md#def-plz5-inn), [`PLZ5.OF`](VERIFY-DEFINITIONS.md#def-plz5-of), [`PLZ5.Rg`](VERIFY-DEFINITIONS.md#def-plz5-rg), [`F16.roots`](VERIFY.md#def-f16-roots), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`CLHREAL.wC`](VERIFY-DEFINITIONS-2.md#def-clhreal-wc), [`PLZ5.zq`](VERIFY-DEFINITIONS.md#def-plz5-zq-2), [`PLZ5.hf`](VERIFY-DEFINITIONS.md#def-plz5-hf), [`PLZ5.chP`](VERIFY-DEFINITIONS.md#def-plz5-chp), [`PLZ5.CC`](VERIFY-DEFINITIONS.md#def-plz5-cc), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`VIII11M.rv`](VERIFY.md#def-viii11m-rv), [`PLZ5.vO`](VERIFY-DEFINITIONS.md#def-plz5-vo), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`PLZ5.chE`](VERIFY-DEFINITIONS.md#def-plz5-che), [`PLZ5.FCt`](VERIFY-DEFINITIONS.md#def-plz5-fct), [`PLZ5.QCc`](VERIFY-DEFINITIONS.md#def-plz5-qcc), [`PLZ5.AtC`](VERIFY-DEFINITIONS.md#def-plz5-atc), [`CONFN.vs`](VERIFY-DEFINITIONS.md#def-confn-vs), [`PLZ5.ff`](VERIFY-DEFINITIONS.md#def-plz5-ff), [`PLZ5.TO`](VERIFY-DEFINITIONS.md#def-plz5-to), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`PLZ5.uM`](VERIFY-DEFINITIONS.md#def-plz5-um), [`PLZ5.lpC`](VERIFY-DEFINITIONS.md#def-plz5-lpc), [`Z3Wall.Tq`](VERIFY-DEFINITIONS.md#def-z3wall-tq), [`CLHREAL.Dj`](VERIFY-DEFINITIONS-2.md#def-clhreal-dj), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`PLZ5.FlatCh`](VERIFY-DEFINITIONS.md#def-plz5-flatch), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`PLZ5.Hol`](VERIFY-DEFINITIONS.md#def-plz5-hol), [`PLZ5.AHol`](VERIFY-DEFINITIONS.md#def-plz5-ahol), [`VIII11M.cjL`](VERIFY-DEFINITIONS.md#def-viii11m-cjl), [`MilnorFibres.PeriodMap.LocalModels`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-periodmap-localmodels), [`MilnorFibres.EvaluationMap.Eval`](VERIFY-DEFINITIONS-2.md#def-milnorfibres-evaluationmap-eval).

### A.14, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.14

**Printed text.**

> \begin{enumerate}
> \item $P_v$ is well defined, continuous and $W'$-equivariant. If $P_v(z)\in\St((A\setminus v)')$, then $z\in\St(A)$. So the fibre over a point $p\in\St((A\setminus v)')$ is the set of the points of $\St(A)$ with $Q^A|_{A\setminus v}=Q^{(A\setminus v)'}(p)$ and $Q^A_v\in\R_{>0}+\ii\R$.
> \item $z$ is on a mirror of $W$ if and only if $P_v(z)$ is on a mirror of $W'$.
> \item $P_v$ induces a homotopy equivalence $\St(v)^\circ/W'\to(\cM')^\circ/W'$, where $^\circ$ means without the mirrors, and carries the loops $T_l$, $l\ne j$, of (A.16) to those of $W'$.
> \item Let $\omega_l'$, $l\neq j$, be the dual basis for $W'$, and let $\zeta'$ be multiplication by $e^{\pi\ii/D_c}$ on each $V_c$. For $x_l>0$ we have $P_v(\sum x_l\omega_l)=\sum_{l\ne j}x_l\omega_l'$ if $j\in I_0$, and $P_v(\zeta^{-m}\sum x_l\omega_l)=\zeta'^{-m}\sum_{l\ne j}x_l\omega'_l$ if $j\in I_1$. At these points $Q_l=Q_l'\circ P_v$ for $l\neq j$, with the branches (A.17).
> \end{enumerate}

**Status:** proved. **Assumptions:** projW_new has the data of Lemma A.6 as hypotheses (LABELS, FACETS, WALLS), which star_new proves; the other two: none; the theorems with the names LV1.* are for every m >= 1, the others are for m >= 2.

`MilnorFibres.LoopProjection.proj_full_new`, file `MilnorFibres/ShortProofs/LoopProjection.lean`

```lean
theorem MilnorFibres.LoopProjection.proj_full_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
    PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∀ (c : Fin r) (k : ↑(P c)),
          e c (PLZ5.vO (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m k) = PLZ5.vO cs χ st m ↑k) ∧
        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
            PLZ5.Inn χ st m (PLZ5.OF cs χ st m) z →
              ∀ (c : Fin r),
                PLZ5.Inn (FUSSLINK.pchi χ (P c)) (s' c) m
                  (PLZ5.OF (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m) (Pv z c)) ∧
          ∀ (l : B),
            l ≠ i →
              ∀ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                PLZ5.IsLoop cs χ st m l γ →
                  (∀ t ∈ Set.Icc 0 1,
                      0 < FLATCHARTS.psiV χ st m (γ t) (LINKM.vt χ st m i 1) ∧ ¬FLATCHARTS.OnMir cs (γ t)) ∧
                    ∀ (c : Fin r),
                      (∀ (hc : l ∈ P c),
                          PLZ5.IsLoop (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m ⟨l, hc⟩ fun (t : ℝ) ↦
                            Pv (γ t) c) ∧
                        (l ∉ P c → ∀ t ∈ Set.Icc 0 1, Pv (γ t) c = Pv (γ 0) c)
```

```text
'MilnorFibres.LoopProjection.proj_full_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`MilnorFibres.LoopProjection.projW_new`, file `MilnorFibres/ShortProofs/LoopProjection.lean`

```lean
theorem MilnorFibres.LoopProjection.projW_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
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
  (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (hL : LINKM.LABELS cs χ st m i P s' κ τ)
  (hF : LINKM.FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) :
  PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs (LINKM.ph cs i κ τ 1)
    (fun (c : Fin r) (A : Finset (TUBE.Vx B)) ↦ FANVM.lnk χ hm2 hP hs i κ τ 1 c A)
    fun (z : (B →₀ ℝ) × (B →₀ ℝ)) (c : Fin r) ↦ FANVM.pz hM χ hm2 hst hP hs hF hW 1 c z
```

```text
'MilnorFibres.LoopProjection.projW_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)
  - `LINKM.LABELS cs χ st m i P s' κ τ` (named `hL`)
  - `LINKM.FACETS cs χ st m i P s' κ τ` (named `hF`)
  - `LINKM.WALLS cs χ st m i P s' κ τ` (named `hW`)

`MilnorFibres.LoopProjection.loops_exist_new`, file `MilnorFibres/ShortProofs/LoopProjection.lean`

```lean
theorem MilnorFibres.LoopProjection.loops_exist_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (l : B) : ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.IsLoop cs χ st m l γ
```

```text
'MilnorFibres.LoopProjection.loops_exist_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`PLZ5.vertex_projection`, file `MilnorFibres/ShortProofs/StarProjection.lean`

```lean
theorem PLZ5.vertex_projection {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  (∃ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ), PLZ5.StarData cs χ st m i P s' κ τ) ∧
    ∀ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ),
      PLZ5.StarData cs χ st m i P s' κ τ →
        ∃ (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c))) (Pv :
          (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
          (∀ (A : Finset (TUBE.Vx B)),
              ↑A ∈ VIII11M.Fcs χ st m →
                LINKM.vt χ st m i 1 ∈ A → PLZ5.LinkFacet cs χ st m i P s' κ τ A fun (c : Fin r) ↦ Lk c A) ∧
            PLZ5.IsStarProj cs χ st m i P s' κ τ Pv ∧
              (∀ (Pv' : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                  PLZ5.IsStarProj cs χ st m i P s' κ τ Pv' → ∀ z ∈ PLZ5.StV cs χ st m i, Pv' z = Pv z) ∧
                PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs (LINKM.ph cs i κ τ 1) Lk Pv ∧
                  (∀ (c : Fin r) (k : ↑(P c)),
                      LINKM.ph cs i κ τ 1 c (PLZ5.vO (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m k) =
                        PLZ5.vO cs χ st m ↑k) ∧
                    (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) z →
                          ∀ (c : Fin r),
                            PLZ5.Inn (FUSSLINK.pchi χ (P c)) (s' c) m
                              (PLZ5.OF (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m) (Pv z c)) ∧
                      ∀ (l : B),
                        l ≠ i →
                          ∀ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                            PLZ5.IsLoop cs χ st m l γ →
                              (∀ t ∈ Set.Icc 0 1, γ t ∈ PLZ5.StV cs χ st m i ∧ ¬FLATCHARTS.OnMir cs (γ t)) ∧
                                ∀ (c : Fin r),
                                  (∀ (hc : l ∈ P c),
                                      PLZ5.IsLoop (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m ⟨l, hc⟩
                                        fun (t : ℝ) ↦ Pv (γ t) c) ∧
                                    (l ∉ P c → ∀ t ∈ Set.Icc 0 1, Pv (γ t) c = Pv (γ 0) c)
```

```text
'PLZ5.vertex_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`LV1.MilnorFibres.LoopProjection.proj_full_new`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.MilnorFibres.LoopProjection.proj_full_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
    LV1.PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∀ (c : Fin r) (k : ↑(P c)),
          e c (PLZ5.vO (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m k) = PLZ5.vO cs χ st m ↑k) ∧
        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
            PLZ5.Inn χ st m (PLZ5.OF cs χ st m) z →
              ∀ (c : Fin r),
                PLZ5.Inn (FUSSLINK.pchi χ (P c)) (s' c) m
                  (PLZ5.OF (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m) (Pv z c)) ∧
          ∀ (l : B),
            l ≠ i →
              ∀ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                PLZ5.IsLoop cs χ st m l γ →
                  (∀ t ∈ Set.Icc 0 1,
                      0 < FLATCHARTS.psiV χ st m (γ t) (LINKM.vt χ st m i 1) ∧ ¬FLATCHARTS.OnMir cs (γ t)) ∧
                    ∀ (c : Fin r),
                      (∀ (hc : l ∈ P c),
                          PLZ5.IsLoop (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m ⟨l, hc⟩ fun (t : ℝ) ↦
                            Pv (γ t) c) ∧
                        (l ∉ P c → ∀ t ∈ Set.Icc 0 1, Pv (γ t) c = Pv (γ 0) c)
```

```text
'LV1.MilnorFibres.LoopProjection.proj_full_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`LV1.MilnorFibres.LoopProjection.projW_new`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.MilnorFibres.LoopProjection.projW_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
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
  (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (hL : LINKM.LABELS cs χ st m i P s' κ τ)
  (hF : LINKM.FACETS cs χ st m i P s' κ τ) (hW : LINKM.WALLS cs χ st m i P s' κ τ) :
  LV1.PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs (LINKM.ph cs i κ τ 1)
    (fun (c : Fin r) (A : Finset (TUBE.Vx B)) ↦ K1.FANVM.lnk χ hm2 hP hs i κ τ 1 c A)
    fun (z : (B →₀ ℝ) × (B →₀ ℝ)) (c : Fin r) ↦ K1.FANVM.pz hM χ hm2 hst hP hs hF hW 1 c z
```

```text
'LV1.MilnorFibres.LoopProjection.projW_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)
  - `LINKM.LABELS cs χ st m i P s' κ τ` (named `hL`)
  - `LINKM.FACETS cs χ st m i P s' κ τ` (named `hF`)
  - `LINKM.WALLS cs χ st m i P s' κ τ` (named `hW`)

`LV1.MilnorFibres.LoopProjection.loops_exist_new`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.MilnorFibres.LoopProjection.loops_exist_new {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (l : B) : ∃ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.IsLoop cs χ st m l γ
```

```text
'LV1.MilnorFibres.LoopProjection.loops_exist_new' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`LV1.PLZ5.vertex_projection`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.PLZ5.vertex_projection {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  (∃ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ), PLZ5.StarData cs χ st m i P s' κ τ) ∧
    ∀ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ),
      PLZ5.StarData cs χ st m i P s' κ τ →
        ∃ (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c))) (Pv :
          (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
          (∀ (A : Finset (TUBE.Vx B)),
              ↑A ∈ VIII11M.Fcs χ st m →
                LINKM.vt χ st m i 1 ∈ A → PLZ5.LinkFacet cs χ st m i P s' κ τ A fun (c : Fin r) ↦ Lk c A) ∧
            PLZ5.IsStarProj cs χ st m i P s' κ τ Pv ∧
              (∀ (Pv' : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                  PLZ5.IsStarProj cs χ st m i P s' κ τ Pv' → ∀ z ∈ PLZ5.StV cs χ st m i, Pv' z = Pv z) ∧
                LV1.PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs (LINKM.ph cs i κ τ 1) Lk Pv ∧
                  (∀ (c : Fin r) (k : ↑(P c)),
                      LINKM.ph cs i κ τ 1 c (PLZ5.vO (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m k) =
                        PLZ5.vO cs χ st m ↑k) ∧
                    (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                        PLZ5.Inn χ st m (PLZ5.OF cs χ st m) z →
                          ∀ (c : Fin r),
                            PLZ5.Inn (FUSSLINK.pchi χ (P c)) (s' c) m
                              (PLZ5.OF (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m) (Pv z c)) ∧
                      ∀ (l : B),
                        l ≠ i →
                          ∀ (γ : ℝ → (B →₀ ℝ) × (B →₀ ℝ)),
                            PLZ5.IsLoop cs χ st m l γ →
                              (∀ t ∈ Set.Icc 0 1, γ t ∈ PLZ5.StV cs χ st m i ∧ ¬FLATCHARTS.OnMir cs (γ t)) ∧
                                ∀ (c : Fin r),
                                  (∀ (hc : l ∈ P c),
                                      PLZ5.IsLoop (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m ⟨l, hc⟩
                                        fun (t : ℝ) ↦ Pv (γ t) c) ∧
                                    (l ∉ P c → ∀ t ∈ Set.Icc 0 1, Pv (γ t) c = Pv (γ 0) c)
```

```text
'LV1.PLZ5.vertex_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`PLZ5.ProjSt`](VERIFY-DEFINITIONS.md#def-plz5-projst), [`PLZ5.vO`](VERIFY-DEFINITIONS.md#def-plz5-vo), [`PLZ5.Inn`](VERIFY-DEFINITIONS.md#def-plz5-inn), [`PLZ5.OF`](VERIFY-DEFINITIONS.md#def-plz5-of), [`PLZ5.IsLoop`](VERIFY-DEFINITIONS.md#def-plz5-isloop), [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`LINKM.vt`](VERIFY-DEFINITIONS-2.md#def-linkm-vt), [`FLATCHARTS.OnMir`](VERIFY-DEFINITIONS-2.md#def-flatcharts-onmir), [`LINKM.LABELS`](VERIFY-DEFINITIONS-2.md#def-linkm-labels), [`LINKM.FACETS`](VERIFY-DEFINITIONS-2.md#def-linkm-facets), [`LINKM.WALLS`](VERIFY-DEFINITIONS-2.md#def-linkm-walls), [`LINKM.ph`](VERIFY-DEFINITIONS-2.md#def-linkm-ph), [`FANVM.lnk`](VERIFY-DEFINITIONS.md#def-fanvm-lnk), [`FANVM.pz`](VERIFY-DEFINITIONS.md#def-fanvm-pz), [`PLZ5.StarData`](VERIFY-DEFINITIONS-2.md#def-plz5-stardata), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`PLZ5.LinkFacet`](VERIFY-DEFINITIONS-2.md#def-plz5-linkfacet), [`PLZ5.IsStarProj`](VERIFY-DEFINITIONS-2.md#def-plz5-isstarproj), [`PLZ5.StV`](VERIFY-DEFINITIONS.md#def-plz5-stv), [`LV1.PLZ5.ProjSt`](VERIFY-DEFINITIONS-2.md#def-lv1-plz5-projst), [`K1.FANVM.lnk`](VERIFY-DEFINITIONS.md#def-k1-fanvm-lnk), [`K1.FANVM.pz`](VERIFY-DEFINITIONS.md#def-k1-fanvm-pz).

### A.15, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.15

**Printed text.**

> Let $N_v=\{z\in\St(v):\widetilde P_v(z)\in B'\}$. The function $h=Q_j-g\circ\widetilde P_v$, with the branches given on $C^j$, is single-valued and $W'$-invariant on $N_v^\circ$ and extends continuously to $N_v$.

**Status:** proved. **Assumptions:** none; the theorems with the names LV1.* are for every m >= 1, the others are for m >= 2.

`PLZ5.lem_h_ball`, file `Library/MilnorSteps/LemHBall.lean`

```lean
theorem PLZ5.lem_h_ball {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
    PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs), EXTENDM.IsHolForm cs χ st m Φ') ∧
        (∀ (c : Fin r),
            ∃ (Φ : CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
              EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m Φ) ∧
          ∀ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs)
            (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
            EXTENDM.IsHolForm cs χ st m Φ' →
              (∀ (c : Fin r), EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m (Φ c)) →
                (∃ (p : B → (B → ℂ) → ℂ), PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p) ∧
                  (∀ (c : Fin r),
                      ∃ (p' : ↑(P c) → (↑(P c) → ℂ) → ℂ),
                        PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) p') ∧
                    ∀ (p : B → (B → ℂ) → ℂ) (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ),
                      PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p →
                        (∀ (c : Fin r),
                            PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) (p' c)) →
                          (∃ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0) ∧
                            ∀ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0 →
                                (∃ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s) ∧
                                  ∀ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s →
                                      ∃ (B0 : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                        PLZ5.IsBl cs B0 ∧
                                          ∀ B' ⊆ B0,
                                            PLZ5.IsBl cs B' →
                                              PLZ5.IsLemH cs χ st m i Φ Pv p P0 s B' h ∧
                                                PLZ5.Reach cs χ st m i Φ Pv B'
```

```text
'PLZ5.lem_h_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`PLZ5.lem_h`, file `Library/MilnorSteps/LemHPz.lean`

```lean
theorem PLZ5.lem_h {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
    PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs), EXTENDM.IsHolForm cs χ st m Φ') ∧
        (∀ (c : Fin r),
            ∃ (Φ : CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
              EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m Φ) ∧
          ∀ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs)
            (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
            EXTENDM.IsHolForm cs χ st m Φ' →
              (∀ (c : Fin r), EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m (Φ c)) →
                (∃ (p : B → (B → ℂ) → ℂ), PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p) ∧
                  (∀ (c : Fin r),
                      ∃ (p' : ↑(P c) → (↑(P c) → ℂ) → ℂ),
                        PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) p') ∧
                    ∀ (p : B → (B → ℂ) → ℂ) (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ),
                      PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p →
                        (∀ (c : Fin r),
                            PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) (p' c)) →
                          (∃ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0) ∧
                            ∀ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0 →
                                (∃ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s) ∧
                                  ∀ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s →
                                      ∃ (N : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                        PLZ5.IsLemH cs χ st m i Φ Pv p P0 s N h
```

```text
'PLZ5.lem_h' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`PLZ5.height_function`, file `MilnorFibres/ShortProofs/StarProjection.lean`

```lean
theorem PLZ5.height_function {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  (∃ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ), PLZ5.StarData cs χ st m i P s' κ τ) ∧
    (∃ (p : B → (B → ℂ) → ℂ), PLZ5.IsWall cs χ m p) ∧
      (∀ (c : Fin r),
          ∃ (Φ : CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
            EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m Φ) ∧
        ∀ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ),
          PLZ5.StarData cs χ st m i P s' κ τ →
            ∃ (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
              PLZ5.IsStarProj cs χ st m i P s' κ τ Pv ∧
                (∀ (Pv' : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                    PLZ5.IsStarProj cs χ st m i P s' κ τ Pv' → ∀ z ∈ PLZ5.StV cs χ st m i, Pv' z = Pv z) ∧
                  ∀ (p : B → (B → ℂ) → ℂ),
                    PLZ5.IsWall cs χ m p →
                      ∀ (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
                        (∀ (c : Fin r),
                            EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m (Φ c)) →
                          (∀ (c : Fin r) (ro : ℝ → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) ≃ₜ (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                              PLZ5.IsRot (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m ro →
                                ∃ (Ψ : (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) ≃ₜ (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                                  PLZ5.FullSt (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (s' c) ro Ψ ∧
                                    ∀ (z : (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                                      CLFOLDOPP.vc (FUSSLINK.pcs cs (P c))
                                          ((CLCHART.toVC (FUSSLINK.pcs cs (P c))) (Ψ z)) =
                                        (PLZ5.uM (Φ c)) z) ∧
                            (∀ (c : Fin r),
                                ∃ (p' : ↑(P c) → (↑(P c) → ℂ) → ℂ),
                                  PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c)))
                                    p') ∧
                              ∀ (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ),
                                (∀ (c : Fin r),
                                    PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c)))
                                      (p' c)) →
                                  (∃ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                                      PLZ5.IsPc cs χ m i P p p' t P0) ∧
                                    ∀ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                                      PLZ5.IsPc cs χ m i P p p' t P0 →
                                        (∃ (s : VTX.US P → B → ℂ),
                                            VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0
                                              s) ∧
                                          ∀ (s : VTX.US P → B → ℂ),
                                            VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0
                                                s →
                                              ∃ (B0 : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                                PLZ5.IsBl cs B0 ∧
                                                  ∀ B' ⊆ B0,
                                                    PLZ5.IsBl cs B' →
                                                      PLZ5.IsLemH cs χ st m i Φ Pv p P0 s B' h ∧
                                                        PLZ5.Reach cs χ st m i Φ Pv B'
```

```text
'PLZ5.height_function' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`LV1.PLZ5.lem_h_ball`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.PLZ5.lem_h_ball {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
    LV1.PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs), EXTENDM.IsHolForm cs χ st m Φ') ∧
        (∀ (c : Fin r),
            ∃ (Φ : CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
              EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m Φ) ∧
          ∀ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs)
            (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
            EXTENDM.IsHolForm cs χ st m Φ' →
              (∀ (c : Fin r), EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m (Φ c)) →
                (∃ (p : B → (B → ℂ) → ℂ), PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p) ∧
                  (∀ (c : Fin r),
                      ∃ (p' : ↑(P c) → (↑(P c) → ℂ) → ℂ),
                        PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) p') ∧
                    ∀ (p : B → (B → ℂ) → ℂ) (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ),
                      PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p →
                        (∀ (c : Fin r),
                            PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) (p' c)) →
                          (∃ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0) ∧
                            ∀ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0 →
                                (∃ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s) ∧
                                  ∀ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s →
                                      ∃ (B0 : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                        PLZ5.IsBl cs B0 ∧
                                          ∀ B' ⊆ B0,
                                            PLZ5.IsBl cs B' →
                                              PLZ5.IsLemH cs χ st m i Φ Pv p P0 s B' h ∧
                                                PLZ5.Reach cs χ st m i Φ Pv B'
```

```text
'LV1.PLZ5.lem_h_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`LV1.PLZ5.lem_h`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.PLZ5.lem_h {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  ∃ (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
    LV1.PLZ5.ProjSt cs hM χ m hm2 st hst i r P hP s' hs e Lk Pv ∧
      (∃ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs), EXTENDM.IsHolForm cs χ st m Φ') ∧
        (∀ (c : Fin r),
            ∃ (Φ : CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
              EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m Φ) ∧
          ∀ (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs)
            (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
            EXTENDM.IsHolForm cs χ st m Φ' →
              (∀ (c : Fin r), EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m (Φ c)) →
                (∃ (p : B → (B → ℂ) → ℂ), PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p) ∧
                  (∀ (c : Fin r),
                      ∃ (p' : ↑(P c) → (↑(P c) → ℂ) → ℂ),
                        PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) p') ∧
                    ∀ (p : B → (B → ℂ) → ℂ) (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ),
                      PLZ5.PNorm cs χ m (⇑(PLZ5.uM Φ')) p →
                        (∀ (c : Fin r),
                            PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c))) (p' c)) →
                          (∃ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0) ∧
                            ∀ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                              PLZ5.IsPc cs χ m i P p p' t P0 →
                                (∃ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s) ∧
                                  ∀ (s : VTX.US P → B → ℂ),
                                    VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0 s →
                                      ∃ (N : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                        PLZ5.IsLemH cs χ st m i Φ Pv p P0 s N h
```

```text
'LV1.PLZ5.lem_h' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

`LV1.PLZ5.height_function`, file `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

```lean
theorem LV1.PLZ5.height_function {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
        -F16.simpleRoot (s' c j)) :
  (∃ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ), PLZ5.StarData cs χ st m i P s' κ τ) ∧
    (∃ (p : B → (B → ℂ) → ℂ), PLZ5.IsWall cs χ m p) ∧
      (∀ (c : Fin r),
          ∃ (Φ : CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
            EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m Φ) ∧
        ∀ (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ),
          PLZ5.StarData cs χ st m i P s' κ τ →
            ∃ (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
              PLZ5.IsStarProj cs χ st m i P s' κ τ Pv ∧
                (∀ (Pv' : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                    PLZ5.IsStarProj cs χ st m i P s' κ τ Pv' → ∀ z ∈ PLZ5.StV cs χ st m i, Pv' z = Pv z) ∧
                  ∀ (p : B → (B → ℂ) → ℂ),
                    PLZ5.IsWall cs χ m p →
                      ∀ (Φ : (c : Fin r) → CLCHART.VC (FUSSLINK.pcs cs (P c)) ≃ₜ CLCHART.VC (FUSSLINK.pcs cs (P c))),
                        (∀ (c : Fin r),
                            EXTENDM.IsHolForm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m (Φ c)) →
                          (∀ (c : Fin r) (ro : ℝ → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) ≃ₜ (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                              PLZ5.IsRot (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) (s' c) m ro →
                                ∃ (Ψ : (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ) ≃ₜ (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                                  PLZ5.FullSt (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (s' c) ro Ψ ∧
                                    ∀ (z : (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                                      CLFOLDOPP.vc (FUSSLINK.pcs cs (P c))
                                          ((CLCHART.toVC (FUSSLINK.pcs cs (P c))) (Ψ z)) =
                                        (PLZ5.uM (Φ c)) z) ∧
                            (∀ (c : Fin r),
                                ∃ (p' : ↑(P c) → (↑(P c) → ℂ) → ℂ),
                                  PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c)))
                                    p') ∧
                              ∀ (p' : (c : Fin r) → ↑(P c) → (↑(P c) → ℂ) → ℂ),
                                (∀ (c : Fin r),
                                    PLZ5.PNorm (FUSSLINK.pcs cs (P c)) (FUSSLINK.pchi χ (P c)) m (⇑(PLZ5.uM (Φ c)))
                                      (p' c)) →
                                  (∃ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                                      PLZ5.IsPc cs χ m i P p p' t P0) ∧
                                    ∀ (t : Fin r → ℂ) (P0 : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ),
                                      PLZ5.IsPc cs χ m i P p p' t P0 →
                                        (∃ (s : VTX.US P → B → ℂ),
                                            VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0
                                              s) ∧
                                          ∀ (s : VTX.US P → B → ℂ),
                                            VTX.IsSec cs (PLZ5.zq χ m (χ.colour i) • OBEDGE.re2c ⇑(TWM.fundW M i)) P0
                                                s →
                                              ∃ (B0 : Set (VTX.US P)) (h : (B →₀ ℝ) × (B →₀ ℝ) → ℂ),
                                                PLZ5.IsBl cs B0 ∧
                                                  ∀ B' ⊆ B0,
                                                    PLZ5.IsBl cs B' →
                                                      PLZ5.IsLemH cs χ st m i Φ Pv p P0 s B' h ∧
                                                        PLZ5.Reach cs χ st m i Φ Pv B'
```

```text
'LV1.PLZ5.height_function' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `FUSSLINK.Comps M {i} P` (named `hP`)
  - `∀ (c : Fin r) (j : ↑(P c)), ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order)) (F16.simpleRoot j) = -F16.simpleRoot (s' c j)` (named `hs`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FUSSLINK.Comps`](VERIFY-DEFINITIONS-2.md#def-fusslink-comps), [`F13.parabolic`](VERIFY-DEFINITIONS-2.md#def-f13-parabolic), [`F13.restrictMatrix`](VERIFY-DEFINITIONS-2.md#def-f13-restrictmatrix), [`FUSSLINK.pcs`](VERIFY-DEFINITIONS-2.md#def-fusslink-pcs), [`FUSSLINK.setFin`](VERIFY-DEFINITIONS-2.md#def-fusslink-setfin), [`FUSSLINK.pchi`](VERIFY-DEFINITIONS-2.md#def-fusslink-pchi), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`PLZ5.ProjSt`](VERIFY-DEFINITIONS.md#def-plz5-projst), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`PLZ5.PNorm`](VERIFY-DEFINITIONS.md#def-plz5-pnorm), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`PLZ5.uM`](VERIFY-DEFINITIONS.md#def-plz5-um), [`PLZ5.IsPc`](VERIFY-DEFINITIONS.md#def-plz5-ispc), [`VTX.US`](VERIFY-DEFINITIONS-2.md#def-vtx-us), [`VTX.IsSec`](VERIFY-DEFINITIONS-2.md#def-vtx-issec), [`PLZ5.zq`](VERIFY-DEFINITIONS.md#def-plz5-zq-2), [`OBEDGE.re2c`](VERIFY-DEFINITIONS-2.md#def-obedge-re2c), [`TWM.fundW`](VERIFY.md#def-twm-fundw), [`PLZ5.IsBl`](VERIFY-DEFINITIONS.md#def-plz5-isbl), [`PLZ5.IsLemH`](VERIFY-DEFINITIONS.md#def-plz5-islemh), [`PLZ5.Reach`](VERIFY-DEFINITIONS.md#def-plz5-reach), [`PLZ5.StarData`](VERIFY-DEFINITIONS-2.md#def-plz5-stardata), [`PLZ5.IsWall`](VERIFY-DEFINITIONS-2.md#def-plz5-iswall), [`PLZ5.IsStarProj`](VERIFY-DEFINITIONS-2.md#def-plz5-isstarproj), [`PLZ5.StV`](VERIFY-DEFINITIONS.md#def-plz5-stv), [`PLZ5.IsRot`](VERIFY-DEFINITIONS.md#def-plz5-isrot), [`PLZ5.FullSt`](VERIFY-DEFINITIONS.md#def-plz5-fullst), [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`CLCHART.instAddCommGroupVC`](VERIFY.md#def-clchart-instaddcommgroupvc), [`CLCHART.instModuleRealVC`](VERIFY.md#def-clchart-instmodulerealvc), [`CLCHART.toVC`](VERIFY.md#def-clchart-tovc), [`LV1.PLZ5.ProjSt`](VERIFY-DEFINITIONS-2.md#def-lv1-plz5-projst).

### A.16, proposition

Heading in `CORRESPONDENCE.md`: Proposition A.16

**Printed text.**

> $\cM\setminus\{0\}$ has exactly one structure of a complex manifold that extends that of $\cM^\circ$. The group $W$, the maps $\varrho_t$ and $\zeta$ act on it by holomorphic maps, and complex conjugation by an antiholomorphic map. Each $z\in\cM\setminus\{0\}$ has a neighbourhood that is isomorphic, together with the action of $W_z$ and the affine structure of the regular part, to a neighbourhood of a point of $\VC$ whose stabiliser is conjugate to $W_z$.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* and LV1.* are for every m >= 1, the others are for m >= 2.

`PLZ5.mfd`, file `Library/MilnorSteps/CKApply.lean`

```lean
theorem PLZ5.mfd {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro) :
  ∃ (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))),
    PLZ5.IsCx cs χ st m 𝒜 ∧
      (∀ (𝒜' : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))), PLZ5.IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
        (∀ (w : W), PLZ5.Hol 𝒜 ⇑(FUSSRAY.wL cs w)) ∧
          (∀ (t : ℝ), PLZ5.Hol 𝒜 ⇑(ro t)) ∧
            PLZ5.Hol 𝒜 ⇑(VIII11M.ze χ m) ∧
              PLZ5.AHol 𝒜 ⇑(VIII11M.cjL B) ∧
                ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)),
                  u 0 = 0 ∧
                    (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), u ((FUSSRAY.wL cs w) z) = (LINEZ.gC cs w) (u z)) ∧
                      (∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                          c ∈ 𝒜 ↔
                            0 ∉ c.source ∧
                              ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c (u.symm x)) (⇑u.symm ⁻¹' c.source) ∧
                                ContDiffOn ℂ 1 (fun (y : B → ℂ) ↦ u (↑c.symm y)) c.target) ∧
                        ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                          PLZ5.FlatCh cs χ st m c →
                            ∀ z ∈ c.source,
                              ∃ (G : (B → ℂ) → B → ℂ),
                                ENDN.IsFramem cs χ m G (u z) ∧
                                  ∃ (L : Matrix B B ℂ) (L' : Matrix B B ℂ) (b : B → ℂ) (b' : B → ℂ),
                                    (∀ᶠ (x : B → ℂ) in nhds (u z), ↑c (u.symm x) = L.mulVec (G x) + b) ∧
                                      ∀ᶠ (x : B → ℂ) in nhds (u z), G x = L'.mulVec (↑c (u.symm x)) + b'
```

```text
'PLZ5.mfd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)

`MilnorFibres.PeriodAppendix.complex_structure`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.complex_structure {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∃ (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))),
      PLZ5.IsCx cs χ st m 𝒜 ∧
        (∀ (𝒜' : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))), PLZ5.IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
          (∀ (w : W), PLZ5.Hol 𝒜 ⇑(FUSSRAY.wL cs w)) ∧
            (∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
                PLZ5.IsRot cs χ st m ro → ∀ (t : ℝ), PLZ5.Hol 𝒜 ⇑(ro t)) ∧
              PLZ5.Hol 𝒜 ⇑(VIII11M.ze χ m) ∧
                PLZ5.AHol 𝒜 ⇑(VIII11M.cjL B) ∧
                  ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)),
                    u 0 = 0 ∧
                      (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), u ((FUSSRAY.wL cs w) z) = (LINEZ.gC cs w) (u z)) ∧
                        (∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                            c ∈ 𝒜 ↔
                              0 ∉ c.source ∧
                                ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c (u.symm x)) (⇑u.symm ⁻¹' c.source) ∧
                                  ContDiffOn ℂ 1 (fun (y : B → ℂ) ↦ u (↑c.symm y)) c.target) ∧
                          ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                            PLZ5.FlatCh cs χ st m c →
                              ∀ z ∈ c.source,
                                ∃ (G : (B → ℂ) → B → ℂ),
                                  ENDN.IsFramem cs χ m G (u z) ∧
                                    ∃ (L : Matrix B B ℂ) (L' : Matrix B B ℂ) (b : B → ℂ) (b' : B → ℂ),
                                      (∀ᶠ (x : B → ℂ) in nhds (u z), ↑c (u.symm x) = L.mulVec (G x) + b) ∧
                                        ∀ᶠ (x : B → ℂ) in nhds (u z), G x = L'.mulVec (↑c (u.symm x)) + b'
```

```text
'MilnorFibres.PeriodAppendix.complex_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.complex_structure`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.complex_structure {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    ∃ (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))),
      PLZ5.IsCx cs χ st m 𝒜 ∧
        (∀ (𝒜' : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))), PLZ5.IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
          (∀ (w : W), PLZ5.Hol 𝒜 ⇑(FUSSRAY.wL cs w)) ∧
            (∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
                PLZ5.IsRot cs χ st m ro → ∀ (t : ℝ), PLZ5.Hol 𝒜 ⇑(ro t)) ∧
              PLZ5.Hol 𝒜 ⇑(VIII11M.ze χ m) ∧
                PLZ5.AHol 𝒜 ⇑(VIII11M.cjL B) ∧
                  ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)),
                    u 0 = 0 ∧
                      (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), u ((FUSSRAY.wL cs w) z) = (LINEZ.gC cs w) (u z)) ∧
                        (∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                            c ∈ 𝒜 ↔
                              0 ∉ c.source ∧
                                ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c (u.symm x)) (⇑u.symm ⁻¹' c.source) ∧
                                  ContDiffOn ℂ 1 (fun (y : B → ℂ) ↦ u (↑c.symm y)) c.target) ∧
                          ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                            PLZ5.FlatCh cs χ st m c →
                              ∀ z ∈ c.source,
                                ∃ (G : (B → ℂ) → B → ℂ),
                                  ENDN.IsFramem cs χ m G (u z) ∧
                                    ∃ (L : Matrix B B ℂ) (L' : Matrix B B ℂ) (b : B → ℂ) (b' : B → ℂ),
                                      (∀ᶠ (x : B → ℂ) in nhds (u z), ↑c (u.symm x) = L.mulVec (G x) + b) ∧
                                        ∀ᶠ (x : B → ℂ) in nhds (u z), G x = L'.mulVec (↑c (u.symm x)) + b'
```

```text
'AllLevels.complex_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`LV1.PLZ5.mfd`, file `MilnorFibres/ShortProofs/AllLevelsCharts.lean`

```lean
theorem LV1.PLZ5.mfd {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro) :
  ∃ (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))),
    PLZ5.IsCx cs χ st m 𝒜 ∧
      (∀ (𝒜' : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))), PLZ5.IsCx cs χ st m 𝒜' → 𝒜' = 𝒜) ∧
        (∀ (w : W), PLZ5.Hol 𝒜 ⇑(FUSSRAY.wL cs w)) ∧
          (∀ (t : ℝ), PLZ5.Hol 𝒜 ⇑(ro t)) ∧
            PLZ5.Hol 𝒜 ⇑(VIII11M.ze χ m) ∧
              PLZ5.AHol 𝒜 ⇑(VIII11M.cjL B) ∧
                ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)),
                  u 0 = 0 ∧
                    (∀ (w : W) (z : (B →₀ ℝ) × (B →₀ ℝ)), u ((FUSSRAY.wL cs w) z) = (LINEZ.gC cs w) (u z)) ∧
                      (∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                          c ∈ 𝒜 ↔
                            0 ∉ c.source ∧
                              ContDiffOn ℂ 1 (fun (x : B → ℂ) ↦ ↑c (u.symm x)) (⇑u.symm ⁻¹' c.source) ∧
                                ContDiffOn ℂ 1 (fun (y : B → ℂ) ↦ u (↑c.symm y)) c.target) ∧
                        ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                          PLZ5.FlatCh cs χ st m c →
                            ∀ z ∈ c.source,
                              ∃ (G : (B → ℂ) → B → ℂ),
                                ENDN.IsFramem cs χ m G (u z) ∧
                                  ∃ (L : Matrix B B ℂ) (L' : Matrix B B ℂ) (b : B → ℂ) (b' : B → ℂ),
                                    (∀ᶠ (x : B → ℂ) in nhds (u z), ↑c (u.symm x) = L.mulVec (G x) + b) ∧
                                      ∀ᶠ (x : B → ℂ) in nhds (u z), G x = L'.mulVec (↑c (u.symm x)) + b'
```

```text
'LV1.PLZ5.mfd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`PLZ5.IsRot`](VERIFY-DEFINITIONS.md#def-plz5-isrot), [`PLZ5.IsCx`](VERIFY-DEFINITIONS.md#def-plz5-iscx), [`PLZ5.Hol`](VERIFY-DEFINITIONS.md#def-plz5-hol), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`VIII11M.ze`](VERIFY-DEFINITIONS.md#def-viii11m-ze), [`PLZ5.AHol`](VERIFY-DEFINITIONS.md#def-plz5-ahol), [`VIII11M.cjL`](VERIFY-DEFINITIONS.md#def-viii11m-cjl), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`PLZ5.FlatCh`](VERIFY-DEFINITIONS.md#def-plz5-flatch), [`ENDN.IsFramem`](VERIFY-DEFINITIONS.md#def-endn-isframem).

### A.17, lemma

Heading in `CORRESPONDENCE.md`: Lemma A.17

**Printed text.**

> $\mathcal B(X)$ is isomorphic to $\PP^{k-1}$, and $\cO(1)$ is the hyperplane bundle.

**Status:** proved. **Assumptions:** none; the theorems with the names AllLevels.* and LV1.* are for every m >= 1, the others are for m >= 2.

`PLZ5.Pk`, file `Library/MilnorSteps/DimTwo.lean`

```lean
theorem PLZ5.Pk {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro)
  (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (hA : PLZ5.IsCx cs χ st m 𝒜) (S : Set (B →₀ ℝ))
  (hS : ∀ b ∈ S, PLZ5.IsRoot cs b) :
  (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), z ≠ 0 → ∀ (t : ℂ), PLZ5.stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
    ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu :
      ∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0),
      PLZ5.u0 u ∈ 𝒜 ∧
        𝒜 = PLZ5.At0 u ∧
          (∀ (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)), u (PLZ5.stA χ m ro t z) = Complex.exp t • u z) ∧
            Module.finrank ℂ ↥(PLZ5.XC M S) = Module.finrank ℝ ↥(PLZ5.XR M S) ∧
              (∃ (e : Quot (PLZ5.OrbR S χ m ro) ≃ₜ Projectivization ℂ ↥(PLZ5.XC M S)),
                  ∀ (z : PLZ5.XMo M S),
                    e (Quot.mk (PLZ5.OrbR S χ m ro) z) =
                      Projectivization.mk ℂ (↑((PLZ5.uX S u h0 hu) z)) ((PLZ5.uX S u h0 hu) z).property) ∧
                ∀ (f : PLZ5.XMo M S → ℂ),
                  (DifferentiableOn ℂ (PLZ5.exF S u h0 hu f) {0}ᶜ ∧
                      ∀ (t : ℂ) (z z' : PLZ5.XMo M S), ↑z' = PLZ5.stA χ m ro t ↑z → f z' = Complex.exp t * f z) ↔
                    ∃ (ℓ : ↥(PLZ5.XC M S) →ₗ[ℂ] ℂ), ∀ (z : PLZ5.XMo M S), f z = ℓ ↑((PLZ5.uX S u h0 hu) z)
```

```text
'PLZ5.Pk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)
  - `PLZ5.IsCx cs χ st m 𝒜` (named `hA`)
  - `∀ b ∈ S, PLZ5.IsRoot cs b` (named `hS`)

`MilnorFibres.PeriodAppendix.quotient_projective`, file `MilnorFibres/ShortProofs/PeriodAppendix.lean`

```lean
theorem MilnorFibres.PeriodAppendix.quotient_projective {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W]
  {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    (∃! 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), PLZ5.IsCx cs χ st m 𝒜) ∧
      ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
        PLZ5.IsRot cs χ st m ro →
          ∀ (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))),
            PLZ5.IsCx cs χ st m 𝒜 →
              (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), z ≠ 0 → ∀ (t : ℂ), PLZ5.stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
                ∀ (S : Set (B →₀ ℝ)),
                  (∀ b ∈ S, PLZ5.IsRoot cs b) →
                    ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu :
                      ∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0),
                      PLZ5.u0 u ∈ 𝒜 ∧
                        𝒜 = PLZ5.At0 u ∧
                          (∀ (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)), u (PLZ5.stA χ m ro t z) = Complex.exp t • u z) ∧
                            Module.finrank ℂ ↥(PLZ5.XC M S) = Module.finrank ℝ ↥(PLZ5.XR M S) ∧
                              (∃ (e : Quot (PLZ5.OrbR S χ m ro) ≃ₜ Projectivization ℂ ↥(PLZ5.XC M S)),
                                  (∀ (z : PLZ5.XMo M S),
                                      e (Quot.mk (PLZ5.OrbR S χ m ro) z) =
                                        Projectivization.mk ℂ (↑((PLZ5.uX S u h0 hu) z))
                                          ((PLZ5.uX S u h0 hu) z).property) ∧
                                    ∀ (l : ℤ) (U : Set (Projectivization ℂ ↥(PLZ5.XC M S))),
                                      IsOpen U →
                                        ∀ (f : PLZ5.XMo M S → ℂ),
                                          PLZ5.SecB 𝒜 S χ m ro l (⇑e ⁻¹' U) f ↔
                                            PLZ5.SecP l U (PLZ5.exF S u h0 hu f)) ∧
                                ∀ (f : PLZ5.XMo M S → ℂ),
                                  (DifferentiableOn ℂ (PLZ5.exF S u h0 hu f) {0}ᶜ ∧
                                      ∀ (t : ℂ) (z z' : PLZ5.XMo M S),
                                        ↑z' = PLZ5.stA χ m ro t ↑z → f z' = Complex.exp t * f z) ↔
                                    ∃ (ℓ : ↥(PLZ5.XC M S) →ₗ[ℂ] ℂ),
                                      ∀ (z : PLZ5.XMo M S), f z = ℓ ↑((PLZ5.uX S u h0 hu) z)
```

```text
'MilnorFibres.PeriodAppendix.quotient_projective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`AllLevels.quotient_projective`, file `MilnorFibres/ShortProofs/AppendixAllLevels.lean`

```lean
theorem AllLevels.quotient_projective {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  (∃! ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ), PLZ5.IsRot cs χ st m ro) ∧
    (∃! 𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)), PLZ5.IsCx cs χ st m 𝒜) ∧
      ∀ (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)),
        PLZ5.IsRot cs χ st m ro →
          ∀ (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))),
            PLZ5.IsCx cs χ st m 𝒜 →
              (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), z ≠ 0 → ∀ (t : ℂ), PLZ5.stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
                ∀ (S : Set (B →₀ ℝ)),
                  (∀ b ∈ S, PLZ5.IsRoot cs b) →
                    ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu :
                      ∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0),
                      PLZ5.u0 u ∈ 𝒜 ∧
                        𝒜 = PLZ5.At0 u ∧
                          (∀ (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)), u (PLZ5.stA χ m ro t z) = Complex.exp t • u z) ∧
                            Module.finrank ℂ ↥(PLZ5.XC M S) = Module.finrank ℝ ↥(PLZ5.XR M S) ∧
                              (∃ (e : Quot (PLZ5.OrbR S χ m ro) ≃ₜ Projectivization ℂ ↥(PLZ5.XC M S)),
                                  (∀ (z : PLZ5.XMo M S),
                                      e (Quot.mk (PLZ5.OrbR S χ m ro) z) =
                                        Projectivization.mk ℂ (↑((PLZ5.uX S u h0 hu) z))
                                          ((PLZ5.uX S u h0 hu) z).property) ∧
                                    ∀ (l : ℤ) (U : Set (Projectivization ℂ ↥(PLZ5.XC M S))),
                                      IsOpen U →
                                        ∀ (f : PLZ5.XMo M S → ℂ),
                                          PLZ5.SecB 𝒜 S χ m ro l (⇑e ⁻¹' U) f ↔
                                            PLZ5.SecP l U (PLZ5.exF S u h0 hu f)) ∧
                                ∀ (f : PLZ5.XMo M S → ℂ),
                                  (DifferentiableOn ℂ (PLZ5.exF S u h0 hu f) {0}ᶜ ∧
                                      ∀ (t : ℂ) (z z' : PLZ5.XMo M S),
                                        ↑z' = PLZ5.stA χ m ro t ↑z → f z' = Complex.exp t * f z) ↔
                                    ∃ (ℓ : ↥(PLZ5.XC M S) →ₗ[ℂ] ℂ),
                                      ∀ (z : PLZ5.XMo M S), f z = ℓ ↑((PLZ5.uX S u h0 hu) z)
```

```text
'AllLevels.quotient_projective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

`LV1.PLZ5.Pk`, file `MilnorFibres/ShortProofs/AllLevelsCharts.lean`

```lean
theorem LV1.PLZ5.Pk {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) (hR : PLZ5.IsRot cs χ st m ro)
  (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (hA : PLZ5.IsCx cs χ st m 𝒜) (S : Set (B →₀ ℝ))
  (hS : ∀ b ∈ S, PLZ5.IsRoot cs b) :
  (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), z ≠ 0 → ∀ (t : ℂ), PLZ5.stA χ m ro t z = z ↔ Complex.exp t = 1) ∧
    ∃ (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) (h0 : u 0 = 0) (hu :
      ∀ b ∈ S, ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), PLZ5.OnM M b z ↔ (CLFOLDOPP.pr M b) (u z) = 0),
      PLZ5.u0 u ∈ 𝒜 ∧
        𝒜 = PLZ5.At0 u ∧
          (∀ (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)), u (PLZ5.stA χ m ro t z) = Complex.exp t • u z) ∧
            Module.finrank ℂ ↥(PLZ5.XC M S) = Module.finrank ℝ ↥(PLZ5.XR M S) ∧
              (∃ (e : Quot (PLZ5.OrbR S χ m ro) ≃ₜ Projectivization ℂ ↥(PLZ5.XC M S)),
                  ∀ (z : PLZ5.XMo M S),
                    e (Quot.mk (PLZ5.OrbR S χ m ro) z) =
                      Projectivization.mk ℂ (↑((PLZ5.uX S u h0 hu) z)) ((PLZ5.uX S u h0 hu) z).property) ∧
                ∀ (f : PLZ5.XMo M S → ℂ),
                  (DifferentiableOn ℂ (PLZ5.exF S u h0 hu f) {0}ᶜ ∧
                      ∀ (t : ℂ) (z z' : PLZ5.XMo M S), ↑z' = PLZ5.stA χ m ro t ↑z → f z' = Complex.exp t * f z) ↔
                    ∃ (ℓ : ↥(PLZ5.XC M S) →ₗ[ℂ] ℂ), ∀ (z : PLZ5.XMo M S), f z = ℓ ↑((PLZ5.uX S u h0 hu) z)
```

```text
'LV1.PLZ5.Pk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `PLZ5.IsRot cs χ st m ro` (named `hR`)
  - `PLZ5.IsCx cs χ st m 𝒜` (named `hA`)
  - `∀ b ∈ S, PLZ5.IsRoot cs b` (named `hS`)

Definitions of the project in these statements: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`PLZ5.IsRot`](VERIFY-DEFINITIONS.md#def-plz5-isrot), [`PLZ5.IsCx`](VERIFY-DEFINITIONS.md#def-plz5-iscx), [`PLZ5.IsRoot`](VERIFY-DEFINITIONS.md#def-plz5-isroot), [`PLZ5.stA`](VERIFY-DEFINITIONS.md#def-plz5-sta), [`PLZ5.OnM`](VERIFY-DEFINITIONS.md#def-plz5-onm), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`PLZ5.u0`](VERIFY-DEFINITIONS.md#def-plz5-u0), [`PLZ5.At0`](VERIFY-DEFINITIONS.md#def-plz5-at0), [`PLZ5.XC`](VERIFY-DEFINITIONS.md#def-plz5-xc-2), [`PLZ5.XR`](VERIFY-DEFINITIONS.md#def-plz5-xr), [`PLZ5.XMo`](VERIFY-DEFINITIONS.md#def-plz5-xmo), [`PLZ5.OrbR`](VERIFY-DEFINITIONS.md#def-plz5-orbr), [`PLZ5.instTopologicalSpaceXMo`](VERIFY-DEFINITIONS.md#def-plz5-insttopologicalspacexmo), [`PLZ5.uX`](VERIFY-DEFINITIONS.md#def-plz5-ux), [`PLZ5.exF`](VERIFY-DEFINITIONS.md#def-plz5-exf), [`PLZ5.SecB`](VERIFY-DEFINITIONS.md#def-plz5-secb), [`PLZ5.SecP`](VERIFY-DEFINITIONS.md#def-plz5-secp).
