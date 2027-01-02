# Verification guide: *Cluster parking complexes and Milnor fibres of reflection groups*

This guide says, for each theorem of the paper, what Lean has proved and how you can check it yourself. It is for release `milnor-fibres-v1.14` of https://github.com/latitude441/milnor-fibres-lean.
The paper: W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, January 2027.
Lean printed the statements, the definitions and the axiom lists below from the compiled files of `milnor-fibres-v1.5`. The printed text is quoted from `MilnorFibres/CORRESPONDENCE.md`, which also compares each statement with it. After this print only comments in the Lean files changed up to `milnor-fibres-v1.5`; "Status of this release" says what changed after it. The numbers of statements in the comments quoted here are those of the paper. Some comments of the Lean files that are quoted here name numbers of older working texts, such as "(Z1)" or "Lemma 1.2 (a)"; they are not numbers of the paper. `CORRESPONDENCE.md` has a list of the LaTeX macros in the printed text, such as `\CPF` and `\Kper`.

What you must trust, and what you need not:

- **Read these.** The statement of a theorem and the definitions that it uses. Lean cannot tell you if they say what the paper says. Section 3 prints all definitions of the project behind the main theorems, except those of the theorems stated from Mathlib alone, which are in `AuditExtra/Challenge.lean`. `AuditExtra/Challenge.lean` states Theorems 1.1 and 1.2 again, from Mathlib alone, in one file that you can read without the rest; a comparison program confirmed that the theorems of `AuditExtra/Solution.lean` have exactly these statements (Section 5).
- **You need not read the proofs.** Lean checks them. Section 5 has the commands.

| Section | Content |
|---|---|
| 1 | The main theorems: all 19 theorems and corollaries that have a number in the paper, with 48 Lean theorems |
| 2 | The other statements of the paper: in [`VERIFY-OTHER.md`](VERIFY-OTHER.md) and [`VERIFY-OTHER-2.md`](VERIFY-OTHER-2.md) |
| 3 | The 334 definitions that the main theorems use; the 719 other ones are in [`VERIFY-DEFINITIONS.md`](VERIFY-DEFINITIONS.md) and [`VERIFY-DEFINITIONS-2.md`](VERIFY-DEFINITIONS-2.md) |
| 4 | Commit, toolchain and versions |
| 5 | How to repeat the check |
| 6 | What this does not show |

## Status of this release

This release differs from `milnor-fibres-v1.13` only in texts: `README.md`, this guide and its other parts, `CITATION.cff` and `formalization.yaml`. They now say that the author compared the formal statements of the main theorems with the printed ones. All Lean files, the settings and the scripts are those of `milnor-fibres-v1.13`, byte for byte.

**What `milnor-fibres-v1.13` changed.** It differs from `milnor-fibres-v1.12` only in texts: `README.md`, this guide and its other parts, `MilnorFibres/CORRESPONDENCE.md`, `MilnorFibres/CLAIMS.tsv`, `CITATION.cff` and `formalization.yaml`. `CORRESPONDENCE.md` said that all mathematical claims of Remark 6.9 have a Lean theorem; this is corrected, and the entries of Remarks 6.9 and 6.10 now say what is not in Lean. The pages now say how the definition of the complex in `Challenge.lean` is related to the published one (`README.md`, "The definition of the complex"), and which of the two proofs of Theorem 1.1 is compared; the sentences on what was known before are more exact. All Lean files, the settings and the scripts are those of `milnor-fibres-v1.12`, byte for byte.

**What `milnor-fibres-v1.12` changed.** It differs from `milnor-fibres-v1.11` only in texts: `README.md`, this guide and its other parts, `MilnorFibres/CORRESPONDENCE.md`, the licence of the text, `CITATION.cff` and `formalization.yaml`. They now give January 2027 as the date of the paper, and the present title of the paper on parking functions; they say what was known before, with the article of Orlik (1990) as a source, and that some support files in `Library/` have theorems with a published theorem as a named hypothesis. All Lean files, the settings and the scripts are those of `milnor-fibres-v1.11`, byte for byte. The comments inside the `.lean` files are now under the Apache License 2.0, as the code is (`MilnorFibres/LICENSE-TEXT.md`).

**What `milnor-fibres-v1.11` changed.** In `milnor-fibres-v1.10` four published theorems were named hypotheses of five theorems. The theorem of Milnor (1968) on the wedge of spheres was a hypothesis of `PLZ4.prop_crg`, `PLZ4.prop_crg_irr`, `MilnorFibres.QuotientFibre.number_of_spheres` and `MilnorFibres.SpheresAndClusters.spheres_are_clusters` (Remark 9.1 and Proposition 9.2 (2)), and three theorems of Le were hypotheses of `MilnorFibres.QuotedCycles.cycles` (Remark 6.9). These five theorems, and three theorems of `Library/` that the first four use, lost these hypotheses; nothing else in the statements changed. No theorem in `CLAIMS.tsv` has a published theorem as a hypothesis now. A separate reader found the new form of `cycles` the same as its sentence in Remark 6.9. 25 Lean files are new (in `Library/WeightedLevel/`, `Library/PlaneBouquet/` and `Library/LeDirect/`), and nine changed; the other Lean files, among them `Challenge.lean` and `Solution.lean`, and the scripts and settings are those of `milnor-fibres-v1.10`. `milnor-fibres-v1.10` was the first release with a proof of the theorem of Milnor and Orlik (`CRGFIB.milnorOrlik`).

`milnor-fibres-v1.9` has the statements, the definitions and the proof steps of `milnor-fibres-v1.8`, with one exception: a proof step with a search command (`exact?`) is written out. It writes out the compared statements in full and compares one more theorem, `Palomar.setting_exists`; its `lake build` builds all files.

`milnor-fibres-v1.8` is `milnor-fibres-v1.5`, rewritten in the module system of Lean for the Palomar registry: each Lean file has the `module` header; four files of more than 10,000 lines are split; some files have more import lines, a larger limit for the running time of a proof, or a proof step that does not look into a definition of Mathlib; 16 files of `Library/` are in other folders (Section 5 says why). Sections 1 and 3 and the other parts of this guide print what Lean showed for `milnor-fibres-v1.5`; the row "Statements" says how that was compared with the present files. The file names and the line numbers are those of this release. The five theorems named above are quoted in `VERIFY-OTHER.md` and `VERIFY-OTHER-2.md` as Lean prints them for this release. The first six rows of this table are for this release, and the checks in them were run on 1 January 2027; after them only texts changed. The other rows are for `milnor-fibres-v1.8` or an earlier state of it, were run on 31 December 2026 and were not repeated. All runs used the same toolchain and the same Mathlib.

| Check | Result |
|---|---|
| `lake build` from an empty build folder: only the compiled Mathlib was there | no error, 23,553 jobs, 55 minutes, with `LEAN_NUM_THREADS=28`, beside other builds; it covers all 2,695 Lean files: 2,477 in `Library/`, 208 in `MilnorFibres/`, 8 in `AuditExtra/`, `Challenge.lean` and `Solution.lean`. |
| `bash check.sh MilnorFibres`, after this build | `CHECK PASS: MilnorFibres`, 393 theorems. `WLevel.milnorBouquet` uses only the same three axioms. |
| `lake comparator --config comparator.json`, with the further kernels `nanoda` and `con-ron` of this Lean version added to a copy of `comparator.json` | `Your solution is okay!` Each of the three kernels accepted the solution: the default kernel of Lean, `nanoda` and `con-ron`. The run took 29 minutes, after this build. |
| `lake comparator --config comparator.json` with a changed `Challenge.lean` (`1 ≤ m` in place of `2 ≤ m` in Theorem 1.1) | refused, as it must be |
| `leanchecker` on the 34 modules that were new or changed in `milnor-fibres-v1.11`, one call for each module, after this build | it passes on all 34 |
| `sorry` | four, all in `Challenge.lean`, in the place of the proofs that `Solution.lean` gives |
| Axioms (`milnor-fibres-v1.8`) | the 135,206 constants of the 2,630 files in the three folders use only `propext`, `Classical.choice` and `Quot.sound`, and no file declares an axiom |
| `lake comparator --config comparator.json --paranoid` (an earlier state of `milnor-fibres-v1.8`) | `Your solution is okay!` Each of the six kernels accepted the solution: the paranoid and the default kernel of Lean, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. The run took 62 minutes. It was made on an earlier state of the files and was not repeated. After it, 11 of the 1,602 files of this repository that the comparison uses moved to the folders with the ending `Parts`, the import lines that name them changed, and the first comments of four files got notices for third-party parts; a script found no other change in them. |
| `leanchecker` on all 2,632 modules, one call for each module (`milnor-fibres-v1.8`) | it passes on all 2,632 modules |
| `bash replay-three.sh` (an extra check, not needed; `milnor-fibres-v1.8`) | `PASS: 8 of 8`: ordinary copies of eight files compile, and `leanchecker` passes on them. Section 5 says why these eight. |
| Statements (`milnor-fibres-v1.8`) | Lean prints 391 of the 392 theorems quoted in this guide and its other parts as they are quoted. The other one, `MilnorFibres.SingularPoints.make_a3`, and 69 of the 1,064 quoted definitions of the library differ in the text of proofs inside them (numbers and forms of automatic names such as `_proof_1`); the constants outside these proofs are the same. |

The comparison covers Theorem 1.1, its statement on the two-colouring, Theorem 1.2 and, in this release, the statement that the data of these theorems exist for every group of the paper, given as a finite Coxeter system with a connected diagram. It does not cover the remark in brackets in Theorem 1.1 that the diagram is a tree; `MilnorFibres.AuditSolution.printed_1_1` proves it (Section 1.1). The sandbox of the comparison ran through a small wrapper, because plain `bwrap` does not start in the container; Section 5 describes such a wrapper. The hashes of the files of this release are in Section 4.

## 1. The main theorems

Each entry has the same eight parts: the informal statement, the Lean names, the exact Lean statements, the principal definitions, the axioms, the hypotheses, the commit and the toolchain, and the commands.

**The words of the Lean statements.** `cs` is a Coxeter system of the finite group `W` with the matrix `M`, and `B` is the set of the simple reflections. `F16.IsIrreducible M` says that the group is irreducible. The space `V_ℂ` is `B → ℂ`, in the coordinates of the simple roots. `χ` is a two-colouring of the diagram, and `χ.order` is the Coxeter number `h`, given as the order of the product of the two colour classes; so `m * χ.order + 2` is `D = mh + 2`. `MILROT.GG cs D` is the group `W × μ_D`. `MILROT.IsGood cs D P` says that `P` is a good form of degree `D` (Definition 2.4), and `hP.Lev` is the level set `{P = 1}` with the action of this group. `MILROT.VT χ m` is the set of the vertices of the complex `CPF^(m)(W)`, and `MILROT.Kx χ m` is the complex. `MILROT.IsRot` says how the rotation acts. `MILROT.CpfEquiv` says that the realization of the complex and a space are equivariantly homotopy equivalent. The prefixes of the names, for example `MILROT`, `PLUF` or `K1`, are only names.

### 1.1 Theorem 1.1

**1. Informal statement** (the printed text).

> Let $W$ be a finite irreducible real reflection group with a two-colouring of its diagram (one exists, as the diagram is a tree), let $m\ge2$ and $D=mh+2$.
> \begin{enumerate}
> \item There is a good form of degree $D$.
> \item Let $Q$ be a good form, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then $|\CPF^{(m)}(W)|$ and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent.
> \end{enumerate}

**2. Lean names.**

- `MilnorFibres.AuditSolution.printed_1_1`, file `AuditExtra/Solution.lean`
- `MilnorFibres.AuditSolution.theorem_1_1`, file `AuditExtra/Solution.lean`
- `MilnorFibres.AuditSolution.theorem_1_1_colouring`, file `AuditExtra/Solution.lean`
- `MilnorFibres.MainTheorem.main`, file `MilnorFibres/ShortProofs/MainTheorem.lean`
- `PLUF.odd_level`, file `Library/MilnorSteps/OddLevels.lean`
- `MilnorFibres.OddUniform.uniform`, file `MilnorFibres/ShortProofs/OddUniform.lean`

Status: proved. Note: the proof of MainTheorem.main goes by the types of W for odd m, and the proof of OddUniform.uniform does not; PLUF.odd_level is the case of odd m >= 3 and the action by R.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.AuditSolution.printed_1_1 :
  (∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [inst : Group W] [Finite W] (M : CoxeterMatrix ι) (x : CoxeterSystem M W),
      (MilnorFibres.Challenge.diagram M).Connected → (MilnorFibres.Challenge.diagram M).IsTree) ∧
    (∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [inst : Group W] [Finite W] (M : CoxeterMatrix ι)
        (x : CoxeterSystem M W),
        (MilnorFibres.Challenge.diagram M).Connected →
          ∃ (colour : ι → ZMod 2), ∀ (i j : ι), (MilnorFibres.Challenge.diagram M).Adj i j → colour i ≠ colour j) ∧
      ∀ (ι W : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : Group W] [Finite W] (M : CoxeterMatrix ι)
        (cs : CoxeterSystem M W) (S : MilnorFibres.Challenge.Setting cs) (m : ℕ),
        2 ≤ m →
          (∃ (P : MvPolynomial ι ℂ), S.IsGoodForm m P) ∧
            S.RotationActs m ∧
              ∀ (Q : MvPolynomial ι ℂ),
                S.IsGoodForm m Q →
                  ∀ (z : ℂ),
                    z = S.rootD m ∨ z = (S.rootD m)⁻¹ →
                      MilnorFibres.Challenge.EquivariantlyHomotopyEquivalent S.onComplex (S.onSpace z) (S.realization m)
                        (MilnorFibres.Challenge.Setting.fibre Q)
```

```lean
theorem MilnorFibres.AuditSolution.theorem_1_1 : MilnorFibres.Challenge.Theorem_1_1
```

```lean
theorem MilnorFibres.AuditSolution.theorem_1_1_colouring : MilnorFibres.Challenge.Theorem_1_1_colouring
```

The definitions of `AuditExtra/Challenge.lean` that these theorems prove:

```lean
def MilnorFibres.Challenge.Theorem_1_1 : Prop :=
∀ (ι W : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : Group W] [Finite W] (M : CoxeterMatrix ι)
  (cs : CoxeterSystem M W) (S : MilnorFibres.Challenge.Setting cs) (m : ℕ),
  2 ≤ m →
    (∃ (P : MvPolynomial ι ℂ), S.IsGoodForm m P) ∧
      S.RotationActs m ∧
        ∀ (Q : MvPolynomial ι ℂ),
          S.IsGoodForm m Q →
            ∀ (z : ℂ),
              z = S.rootD m ∨ z = (S.rootD m)⁻¹ →
                MilnorFibres.Challenge.EquivariantlyHomotopyEquivalent S.onComplex (S.onSpace z) (S.realization m)
                  (MilnorFibres.Challenge.Setting.fibre Q)
```

```lean
def MilnorFibres.Challenge.Theorem_1_1_colouring : Prop :=
∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [inst : Group W] [Finite W] (M : CoxeterMatrix ι) (x : CoxeterSystem M W),
  (MilnorFibres.Challenge.diagram M).Connected →
    ∃ (colour : ι → ZMod 2), ∀ (i j : ι), (MilnorFibres.Challenge.diagram M).Adj i j → colour i ≠ colour j
```

The other theorems:

```lean
theorem MilnorFibres.MainTheorem.main {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ (s : Bool), ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)), MILROT.IsRot χ m s a) ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool)
        (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
        MILROT.CpfEquiv χ m a h.inv ↥hQ.Lev
```

```lean
theorem PLUF.odd_level {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hA : Fr1G3.IsFull A) (hI : F16.IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m)
  (hL : Fr1G3.IsVC L) {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f] (hf : N3RATL.PolF (m * χ.order + 2) f)
  (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) : N3REC.GEquiv (Fr1G3.GD χ m) (HXP3T95HT.R (Fr1G3.KA A)) (N3RATL.Lv f)
```

```lean
theorem MilnorFibres.OddUniform.uniform {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ (s : Bool), ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)), MILROT.IsRot χ m s a) ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool)
        (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
        MILROT.CpfEquiv χ m a h.inv ↥hQ.Lev
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`printed_1_1`, `theorem_1_1`, `theorem_1_1_colouring`: the printed theorem, stated from Mathlib alone. The definitions are in `AuditExtra/Challenge.lean` and are not printed in Section 3. `Setting cs` is the group with its action on `V` and a two-colouring; `S.IsGoodForm m P` is Definition 2.4; `S.onComplex`, `S.onSpace z` are the actions of `W × μ_D` on the realization and on `V_ℂ`, with `z = e^(2πi/D)` for the action by `R` and its inverse for the action by `R⁻¹`; `Setting.fibre Q` is `{Q = 1}`. `AuditExtra/AllGroups.lean` proves that each group of the paper has a `Setting`, so that the theorems are not empty for any of them.

`main`: `W` is given as a finite irreducible Coxeter group with its simple generators; `V_ℂ = B → ℂ` in the coordinates of the simple roots; `h = χ.order` is the order of the product of the two colour classes. `IsGood` is Definition 2.4, `hQ.Lev` is `{Q = 1}`. `VT χ m` is the set of the vertices of the complex: the coloured almost positive roots with a
point in each class. `IsRot χ m s a` says that the action `a` of `W × μ_D` on the vertices is the action of `W` on the points, that `e^{2πi/D}` acts as the library rotation (`s = true`) or as its inverse (`s = false`), and that faces go to faces. The library rotation is `R⁻¹` of the paper, and the statement has both signs. An action with `IsRot` exists for
both signs, and it is unique, so the statement is for each such action. `CpfEquiv` is an equivariant homotopy equivalence with the geometric realization. There is no hypothesis and no cited theorem. The proof for odd `m` is by types; in the exceptional types it does not follow the proof of the paper in each step. The statement has no difference from the paper.

`odd_level`: Part (2) for odd `m ≥ 3`, for each good form and the action by `R`, with a proof that is the same for all `W`: it follows Section 7 of the paper, and the classification of the finite irreducible Coxeter groups is not among the theorems that it uses. The case `R⁻¹` follows for the form `x ↦ conj f(conj x)`, as in the text. The proof of `main` uses the classification for odd `m`. See also the entry of Theorem 7.1.

`OddUniform.uniform`: the statement of `MainTheorem.main` word for word. Its proof does not go by the types of `W`: for odd `m` it uses `PLUF.odd_level`, for even `m` Theorem 6.2. The group of the action by `R⁻¹` is obtained from the action by `R`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`MILROT.VT`](#def-milrot-vt): The vertices of `CPF^(m)(W)`.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`MILROT.IsRot`](#def-milrot-isrot): `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`).
- [`MILROT.CpfEquiv`](#def-milrot-cpfequiv): The complex `CPF^(m)(W)` with the action `a` is `G`-homotopy equivalent to `Y`.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev): The level `P = 1` with the action of `W × μ_D`.
- [`Fr1G3.GD`](#def-fr1g3-gd): The group `W × μ_D`, the second factor written as `ℤ/D`.
- [`Fr1G3.dg`](#def-fr1g3-dg): `D = m h + 2`.
- [`N3RATL.UA`](#def-n3ratl-ua): A unitary action.
- [`N3Cor.Vx`](#def-n3cor-vx): The vertices of the full complex `Σ = CPF^(m)(W)`.
- [`N3REC.GInv`](#def-n3rec-ginv): `G` acts on the family `L`.
- [`Fr1G3.VA`](#def-fr1g3-va): The vertices with the action.
- [`Fr1G3.instDecidableEqVA`](#def-fr1g3-instdecidableeqva): An instance: `DecidableEq (Fr1G3.VA A)`.
- [`Fr1G3.instMulActionGDVA`](#def-fr1g3-instmulactiongdva): An instance: `MulAction (Fr1G3.GD χ m) (Fr1G3.VA A)`.
- [`Fr1G3.KA`](#def-fr1g3-ka): The complex `CPF^(m)(W)` on these vertices.
- [`ROTHOM.VC`](#def-rothom-vc): The complex space `V_ℂ = ℂ ⊗ V`.
- [`Fr1G3.IsFull`](#def-fr1g3-isfull): `A` is the action of `W × ℤ/D` on the vertices of `CPF^(m)(W)`: `(w, k)` acts as `R^k w`.
- [`Fr1G3.IsVC`](#def-fr1g3-isvc): **`E` is the space `V_ℂ` of the reflection representation**: `L : V_ℂ → E` is an isomorphism, `W` acts on `E` as on `V_ℂ`, and `(1, k)` acts as the scalar `exp(-2πi k/D)`.
- [`N3RATL.Iv`](#def-n3ratl-iv): An invariant function.
- [`N3RATL.PolF`](#def-n3ratl-polf): A polynomial form of degree `D`.
- [`N3REC.GEquiv`](#def-n3rec-gequiv): **`G`-homotopy equivalence** of two spaces with an action of `G`.
- [`HXP3T95HT.R`](#def-hxp3t95ht-r): The realization in coordinates.
- [`N3RATL.Lv`](#def-n3ratl-lv): The level `f = 1`.
- [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord): The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1.
- [`N3RATL.instTopologicalSpaceLv`](#def-n3ratl-insttopologicalspacelv): An instance: `TopologicalSpace (N3RATL.Lv f)`.
- [`N3REC.ractR`](#def-n3rec-ractr): An instance: `MulAction G (HXP3T95HT.R L)`.
- [`Fr1G3.instFintypeVA`](#def-fr1g3-instfintypeva): An instance: `Fintype (Fr1G3.VA A)`.
- [`N3RATL.lvAct`](#def-n3ratl-lvact): An instance: `MulAction G (N3RATL.Lv f)`.

**5. `#print axioms`.**

```text
'MilnorFibres.AuditSolution.printed_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.AuditSolution.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.AuditSolution.theorem_1_1_colouring' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.MainTheorem.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'PLUF.odd_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.OddUniform.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.AuditSolution.printed_1_1`, `MilnorFibres.AuditSolution.theorem_1_1`, `MilnorFibres.AuditSolution.theorem_1_1_colouring`:

- Cited theorems: **none**.
- The theorems have no variables; all conditions are printed in the statement.

`MilnorFibres.MainTheorem.main`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)

`PLUF.odd_level`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)
  - `Fr1G3.IsFull A` (named `hA`)
  - `F16.IsIrreducible M` (named `hI`)
  - `3 ≤ m` (named `hm`)
  - `Odd m` (named `ho`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)

`MilnorFibres.OddUniform.uniform`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.MainTheorem.main` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.2 Theorem 1.2

**1. Informal statement** (the printed text).

> Let $W$ be as in Theorem 1.1, and let $m\ge2$ be even. There is a $W$-equivariant polynomial map $q\colon\VC\to\VC$, homogeneous of degree $D/2$, real on $V$ and zero only at $0$, with the following properties.
> \begin{enumerate}
> \item The function $P(x)=\ip{q(x)}{q(x)}$ is a good form of degree $D$.
> \item The set $Z=\{x\in\VC:q(x)\in V,\ P(x)=1\}$ is a strong deformation retract of $\{P=1\}$ by a homotopy that commutes with $W\times\Dih$.
> \item $Z$ is $W\times\Dih$-homeomorphic to $|\CPF^{(m)}(W)|$, where $e^{2\pi\ii/D}$ acts as $R$ and complex conjugation as $S_1$.
> \end{enumerate}
> In particular $|\CPF^{(m)}(W)|$ and $\{P=1\}$ are $W\times\Dih$-homotopy equivalent.

**2. Lean names.**

- `MilnorFibres.AuditSolution.theorem_1_2`, file `AuditExtra/Solution.lean`
- `MilnorFibres.EvenLevels.even_levels`, file `MilnorFibres/ShortProofs/EvenLevelsTheorem.lean`
- `PLDIH.dihev`, file `Library/MilnorSteps/RealLevelSets.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.AuditSolution.theorem_1_2 : MilnorFibres.Challenge.Theorem_1_2
```

The definitions of `AuditExtra/Challenge.lean` that these theorems prove:

```lean
def MilnorFibres.Challenge.Theorem_1_2 : Prop :=
∀ (ι W : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] [inst_2 : Group W] [Finite W] (M : CoxeterMatrix ι)
  (cs : CoxeterSystem M W) (S : MilnorFibres.Challenge.Setting cs) (m : ℕ),
  2 ≤ m →
    Even m →
      ∃ (q : ι → MvPolynomial ι ℂ),
        (∀ (w : W) (x : ι → ℂ),
            MilnorFibres.Challenge.value q (S.act w x) = S.act w (MilnorFibres.Challenge.value q x)) ∧
          (∃ (e : ℕ), 2 * e = S.D m ∧ ∀ (i : ι), (q i).IsHomogeneous e) ∧
            (∀ (x : ι → ℂ),
                MilnorFibres.Challenge.IsReal x → MilnorFibres.Challenge.IsReal (MilnorFibres.Challenge.value q x)) ∧
              (∀ (x : ι → ℂ), MilnorFibres.Challenge.value q x = 0 ↔ x = 0) ∧
                S.IsGoodForm m (S.square q) ∧
                  S.DihedralActs m ∧
                    MilnorFibres.Challenge.EquivariantStrongDeformationRetract (S.onSpaceDih m)
                        {x : ι → ℂ |
                          MilnorFibres.Challenge.IsReal (MilnorFibres.Challenge.value q x) ∧
                            (MvPolynomial.eval x) (S.square q) = 1}
                        (MilnorFibres.Challenge.Setting.fibre (S.square q)) ∧
                      MilnorFibres.Challenge.EquivariantlyHomeomorphic (S.onSpaceDih m) S.onComplexDih
                          {x : ι → ℂ |
                            MilnorFibres.Challenge.IsReal (MilnorFibres.Challenge.value q x) ∧
                              (MvPolynomial.eval x) (S.square q) = 1}
                          (S.realization m) ∧
                        MilnorFibres.Challenge.EquivariantlyHomotopyEquivalent S.onComplexDih (S.onSpaceDih m)
                          (S.realization m) (MilnorFibres.Challenge.Setting.fibre (S.square q))
```

The other theorems:

```lean
theorem MilnorFibres.EvenLevels.even_levels {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (he : Even m)
  (hm : 2 ≤ m) : ∃ (q : B → MvPolynomial B ℂ), MilnorFibres.EvenLevels.Properties cs χ m q
```

```lean
theorem PLDIH.dihev : PLDIH.UNIT_DIHEV

def PLDIH.UNIT_DIHEV : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      Even m →
        2 ≤ m →
          ∃ (q : B → MvPolynomial B ℂ),
            (∀ (i : B), (q i).IsHomogeneous ((m * χ.order + 2) / 2)) ∧
              (∀ (w : W) (z : B → ℂ),
                  (fun (i : B) ↦ (MvPolynomial.eval ((LINEZ.gC cs w) z)) (q i)) =
                    (LINEZ.gC cs w) fun (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
                (∀ (v : B → ℝ) (i : B), ((MvPolynomial.eval fun (j : B) ↦ ↑(v j)) (q i)).im = 0) ∧
                  (∀ (z : B → ℂ), (∀ (i : B), (MvPolynomial.eval z) (q i) = 0) ↔ z = 0) ∧
                    ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (AC :
                      MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
                      PLDIH.IsCj cs (m * χ.order + 2) AC ∧
                        ∃ (AY : MulAction (PLDIH.DG cs (m * χ.order + 2)) ↥hP.Lev),
                          (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev), ↑(SMul.smul g x) = SMul.smul g ↑x) ∧
                            (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev),
                                (∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) →
                                  ∀ (i : B), ((MvPolynomial.eval ↑(SMul.smul g x)) (q i)).im = 0) ∧
                              (∃ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                                  (∀ (x : ↥hP.Lev), H (0, x) = x) ∧
                                    (∀ (x : ↥hP.Lev) (i : B), ((MvPolynomial.eval ↑(H (1, x))) (q i)).im = 0) ∧
                                      (∀ (t : ↑unitInterval) (x : ↥hP.Lev),
                                          (∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) → H (t, x) = x) ∧
                                        ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : ↑unitInterval) (x : ↥hP.Lev),
                                          H (t, SMul.smul g x) = SMul.smul g (H (t, x))) ∧
                                (∀ (s : Bool),
                                    ∃ (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)),
                                      PLDIH.IsDih χ m s a) ∧
                                  ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m))
                                    (h : PLDIH.IsDih χ m s a),
                                    (∃ (e :
                                        HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ
                                          { x : ↥hP.Lev // ∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0 }),
                                        ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                          ↑(e (g • t)) = SMul.smul g ↑(e t)) ∧
                                      N3REC.GEquiv (PLDIH.DG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m))
                                          ↥hP.Lev ∧
                                        ∃ (hN : MILROT.IsGood cs (m * χ.order + 2) (-EVMIL.sqQ M q)),
                                          (∀ (z : B → ℂ),
                                              (MvPolynomial.eval (MILROT.cjv z)) (-EVMIL.sqQ M q) =
                                                (starRingEnd ℂ) ((MvPolynomial.eval z) (-EVMIL.sqQ M q))) ∧
                                            ¬∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hN.Lev)),
                                                ∀ (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                                  ↑(f ((1, DihedralGroup.sr 0) • t)) = MILROT.cjv ↑(f t)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`theorem_1_2`: the printed theorem, stated from Mathlib alone. The definitions are in `AuditExtra/Challenge.lean` and are not printed in Section 3. `value q` is the polynomial map, `S.square q` is `⟨q, q⟩`; `S.onSpaceDih m` and `S.onComplexDih` are the actions of `W × Dih`, with the printed `R` and `S_1` on the complex.

`W` is given as a finite irreducible Coxeter group with its simple generators, `V_ℂ = B → ℂ` in the coordinates of the simple roots, and `h = χ.order` is the order of the product of the two colour classes. `Dih` of the paper is the group of order `2D` that `e^{2πi/D}` and the conjugation generate; it is `DihedralGroup D`, where
`r 1` acts as `e^{2πi/D}` and `sr 0` as the conjugation (`PLDIH.IsCj`). On the complex (`PLDIH.IsDih`) `r 1` acts as the library rotation (`s = true`) or as its inverse (`s = false`), and `sr 0` as `S_1`, the automorphism with `conj ρ_1(v) = ρ_1(S_1 v)`. The library rotation is the inverse of the `R` of the paper, so `s = false` is the
clause of the paper, and the statement has both signs. The bilinear form `⟨ , ⟩` is that for which the roots have length 1; in the paper they have length `√2`, so the two forms `P` differ by the factor 2, and this changes no property. "For each action" is used where the paper says "the action", as an action with `IsDih` or `IsCj` is unique.
`HXP3T95HT.R (MILROT.Kx χ m)` is the geometric realization; `N3REC.GEquiv` is equivariant homotopy equivalence. There is no hypothesis and no cited theorem. No other difference from the paper.

`PLDIH.dihev`: the same theorem for the group `W × Dih` with conjugation, for both signs of the rotation; the entry of Remark 6.7 explains it.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`MilnorFibres.EvenLevels.Properties`](#def-milnorfibres-evenlevels-properties): The properties of Theorem 1.2 for one polynomial map `q`.
- [`PLDIH.UNIT_DIHEV`](#def-pldih-unit-dihev): The proposition that `PLDIH.dihev` proves.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev): The level `P = 1` with the action of `W × μ_D`.
- [`N3REC.GEquiv`](#def-n3rec-gequiv): **`G`-homotopy equivalence** of two spaces with an action of `G`.
- [`LINEZ.EndV`](#def-linez-endv): `End(V_ℂ)`.
- [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord): The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1.
- [`EVMIL.sqQ`](#def-evmil-sqq): `∑ (α_i, α_j) q_i q_j`, the Coxeter form of the polynomial map `q`.
- [`PLDIH.IsCj`](#def-pldih-iscj): `a` is the action of `W × D_{2D}` on `V_ℂ` in which `W` acts linearly, `r` as the scalar `exp(2πi/D)` and `sr 0` as complex conjugation.
- [`MILROT.instFintypeVT`](#def-milrot-instfintypevt): An instance: `Fintype (MILROT.VT χ m)`.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`LINEZ.gC`](#def-linez-gc): The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).
- [`PLDIH.IsDih`](#def-pldih-isdih): `a` is the action of `W × D_{2D}` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points, `r` acts as the rotation `R` (`s = true`) or as `R⁻¹` (`s = false`), and the reflection `sr 0` acts as `S₁ = R^(D-m) S`, where `S` is the reflection automorphism `R3EVEN.fuS`; the action maps faces to faces.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt): An instance: `DecidableEq (MILROT.VT χ m)`.
- [`HXP3T95HT.R`](#def-hxp3t95ht-r): The realization in coordinates.
- [`MILROT.VT`](#def-milrot-vt): The vertices of `CPF^(m)(W)`.
- [`N3REC.ractR`](#def-n3rec-ractr): An instance: `MulAction G (HXP3T95HT.R L)`.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`MILROT.cjv`](#def-milrot-cjv): Conjugation of the coordinates.
- [`MILROT.Kx`](#def-milrot-kx): The complex `CPF^(m)(W)` as a family of sets of its vertices.
- [`PLDIH.DG`](#def-pldih-dg): The group `W × D_{2D}`; `DihedralGroup D` has order `2D`.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. `#print axioms`.**

```text
'MilnorFibres.AuditSolution.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.EvenLevels.even_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'PLDIH.dihev' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.AuditSolution.theorem_1_2`:

- Cited theorems: **none**.
- The theorems have no variables; all conditions are printed in the statement.

`MilnorFibres.EvenLevels.even_levels`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `Even m` (named `he`)
  - `2 ≤ m` (named `hm`)

`PLDIH.dihev`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `Even m`
  - `2 ≤ m`

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.EvenLevels.even_levels` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.3 Theorem 2.1

**1. Informal statement** (the printed text).

> Let $m\ge1$. There is a complete simplicial fan in the real vector space $\VC$ whose rays are spanned by the pairwise different vectors $\rho_1(v)$ and $\rho_2(v)$, for the vertices $v$ of $\Delta$. For $\nu=1,2$ and a set $A$ of vertices, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of the fan if and only if $A$ is a face of $\Delta$. The fan is stable under $W$, under $\zeta$ and under complex conjugation, and
> \[
> \zeta\rho_1(v)=\rho_2(v),\qquad\zeta\rho_2(v)=\rho_1(Rv),\qquad\overline{\rho_\nu(v)}=\rho_\nu(S_\nu v)
> \]
> for two automorphisms $S_1$ and $S_2=R^{-1}S_1$ of $\Delta$.

**2. Lean names.**

- `MilnorFibres.LevelOneFan.fan_level`, file `MilnorFibres/ShortProofs/LevelOneFan.lean`
- `MilnorFibres.Fan.fan`, file `MilnorFibres/ShortProofs/Fan.lean`
- `FUSSPL.unitProof_FUSSPL`, file `Library/MilnorTools/ColOmOther.lean`

Status: proved. Note: fan_level and FUSSPL.unitProof_FUSSPL are for every m >= 1, Fan.fan is for m >= 2.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.LevelOneFan.fan_level {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) :
  ∃ (Φ : Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
    F74.IsCompleteFan ⊤ (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) Φ ∧
      (∀ (b : Bool) (s : Finset (FUSS.FussVtx B)), Finset.image (FUSSRED.Cop.mk b) s ∈ Φ ↔ s ∈ P1OF.cpfL cs χ m) ∧
        (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
            ∀ (b : Bool),
              FUSSRAY.ray χ m b v ≠ 0 ∧
                ∀ v' ∈ F16.verts (P1OF.cpfL cs χ m),
                  ∀ (b' : Bool) (c : ℝ), 0 < c → FUSSRAY.ray χ m b v = c • FUSSRAY.ray χ m b' v' → b = b' ∧ v = v') ∧
          (∀ c ∈ Φ,
              (∀ (w : W),
                  ∃ c' ∈ Φ,
                    ⇑(FUSSRAY.wL cs w) ''
                        F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c =
                      F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c') ∧
                (∃ c' ∈ Φ,
                    ⇑(ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) ''
                        F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c =
                      F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c') ∧
                  ∃ c' ∈ Φ,
                    FUSSRAY.cj ''
                        F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c =
                      F74.coneOf (fun (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦ FUSSRAY.ray χ m a.cp a.vx) c') ∧
            (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                R3EVEN.fuR χ m v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                  (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m false v) = FUSSRAY.ray χ m true v ∧
                    (ROTCM.rotL B (Real.pi / (↑m * ↑χ.order + 2))) (FUSSRAY.ray χ m true (R3EVEN.fuR χ m v)) =
                        FUSSRAY.ray χ m false v ∧
                      (∀ (b : Bool),
                          FUSSRED.S12 χ m b v ∈ F16.verts (P1OF.cpfL cs χ m) ∧
                            FUSSRAY.cj (FUSSRAY.ray χ m b v) = FUSSRAY.ray χ m b (FUSSRED.S12 χ m b v)) ∧
                        FUSSRED.S12 χ m true v = R3EVEN.fuR χ m (FUSSRED.S12 χ m false v)) ∧
              ∀ (b : Bool),
                (∀ s ∈ P1OF.cpfL cs χ m, Finset.image (FUSSRED.S12 χ m b) s ∈ P1OF.cpfL cs χ m) ∧
                  ∀ v ∈ F16.verts (P1OF.cpfL cs χ m), FUSSRED.S12 χ m b (FUSSRED.S12 χ m b v) = v
```

```lean
theorem MilnorFibres.Fan.fan {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m) :
  ∃ (st : B → B) (V : ℤ × B → (B →₀ ℝ) → FUSS.FussVtx B) (R : FUSS.FussVtx B → FUSS.FussVtx B) (S₁ :
    FUSS.FussVtx B → FUSS.FussVtx B) (S₂ : FUSS.FussVtx B → FUSS.FussVtx B) (Φ :
    Finset (Finset (FUSSRED.Cop Bool (FUSS.FussVtx B)))),
    (∀ (i : B),
        st (st i) = i ∧
          ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
            -F16.simpleRoot (st i)) ∧
      (∀ (v : FUSS.FussVtx B),
          {v} ∈ P1OF.cpfL cs χ m ↔
            ∃ (x : ℤ × B) (g : W),
              FUSSPL.IsPl χ x ∧ v = V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
        (∀ (x x' : ℤ × B),
            FUSSPL.IsPl χ x →
              FUSSPL.IsPl χ x' →
                ∀ (g g' : W),
                  V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) =
                      V x' (((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSPL.lv χ x')) ↔
                    ∃ (k : ℤ),
                      x' = FUSSPL.shk χ st m k x ∧
                        ((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSPL.lv χ x') =
                          FUSSPL.sgv (↑m * k) (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
          (∀ (s : ℤ) (f : Finset (FUSS.FussVtx B)),
              f ∈ P1OF.cpfL cs χ m ↔
                ∃ (C : Finset (ℤ × B)) (g : W),
                  FUSSPL.Cmp χ m s C ∧
                    f =
                      Finset.image
                        (fun (x : ℤ × B) ↦ V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)))
                        C) ∧
            (∀ (x : ℤ × B),
                FUSSPL.IsPl χ x →
                  ∀ (g w : W),
                    R3EVEN.fuAct cs w (V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) =
                      V x
                        (((F16.CoxeterSystem.geometricRepresentation cs) w)
                          (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)))) ∧
              (∀ (x : ℤ × B),
                  FUSSPL.IsPl χ x →
                    ∀ (g : W),
                      R (V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) =
                        V (x.1 - ↑χ.order, st x.2)
                          (-((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
                F74.IsCompleteFan ⊤ (MilnorFibres.Fan.rho χ m) Φ ∧
                  (∀ (x : ℤ × B),
                      FUSSPL.IsPl χ x →
                        ∀ (g : W) (b : Bool),
                          MilnorFibres.Fan.rho χ m
                              { cp := b,
                                vx := V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) } =
                            (ROTCM.rotL B (MilnorFibres.Fan.ang χ m * (↑m * ↑x.1 + if b = true then 1 else 0)))
                              (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x), 0)) ∧
                    (∀ (a : FUSSRED.Cop Bool (FUSS.FussVtx B)), {a} ∈ Φ ↔ {a.vx} ∈ P1OF.cpfL cs χ m) ∧
                      (∀ (a a' : FUSSRED.Cop Bool (FUSS.FussVtx B)),
                          {a} ∈ Φ →
                            {a'} ∈ Φ →
                              MilnorFibres.Fan.rho χ m a ≠ 0 ∧
                                ∀ (c : ℝ),
                                  0 < c → MilnorFibres.Fan.rho χ m a = c • MilnorFibres.Fan.rho χ m a' → a = a') ∧
                        (∀ (b : Bool) (A : Finset (FUSS.FussVtx B)),
                            Finset.image (FUSSRED.Cop.mk b) A ∈ Φ ↔ A ∈ P1OF.cpfL cs χ m) ∧
                          (∀ c ∈ Φ,
                              (∀ (w : W),
                                  ∃ c' ∈ Φ,
                                    ⇑(FUSSRAY.wL cs w) '' F74.coneOf (MilnorFibres.Fan.rho χ m) c =
                                      F74.coneOf (MilnorFibres.Fan.rho χ m) c') ∧
                                (∃ c' ∈ Φ,
                                    ⇑(ROTCM.rotL B (MilnorFibres.Fan.ang χ m)) ''
                                        F74.coneOf (MilnorFibres.Fan.rho χ m) c =
                                      F74.coneOf (MilnorFibres.Fan.rho χ m) c') ∧
                                  ∃ c' ∈ Φ,
                                    ⇑(MilnorFibres.Fan.cjL B) '' F74.coneOf (MilnorFibres.Fan.rho χ m) c =
                                      F74.coneOf (MilnorFibres.Fan.rho χ m) c') ∧
                            MilnorFibres.Fan.IsAut (P1OF.cpfL cs χ m) R ∧
                              MilnorFibres.Fan.IsAut (P1OF.cpfL cs χ m) S₁ ∧
                                MilnorFibres.Fan.IsAut (P1OF.cpfL cs χ m) S₂ ∧
                                  ∀ (v : FUSS.FussVtx B),
                                    {v} ∈ P1OF.cpfL cs χ m →
                                      (ROTCM.rotL B (MilnorFibres.Fan.ang χ m))
                                            (MilnorFibres.Fan.rho χ m { cp := false, vx := v }) =
                                          MilnorFibres.Fan.rho χ m { cp := true, vx := v } ∧
                                        (ROTCM.rotL B (MilnorFibres.Fan.ang χ m))
                                              (MilnorFibres.Fan.rho χ m { cp := true, vx := v }) =
                                            MilnorFibres.Fan.rho χ m { cp := false, vx := R v } ∧
                                          (MilnorFibres.Fan.cjL B)
                                                (MilnorFibres.Fan.rho χ m { cp := false, vx := v }) =
                                              MilnorFibres.Fan.rho χ m { cp := false, vx := S₁ v } ∧
                                            (MilnorFibres.Fan.cjL B)
                                                  (MilnorFibres.Fan.rho χ m { cp := true, vx := v }) =
                                                MilnorFibres.Fan.rho χ m { cp := true, vx := S₂ v } ∧
                                              R (S₂ v) = S₁ v
```

```lean
theorem FUSSPL.unitProof_FUSSPL : FUSSPL.UNIT_FUSSPL

def FUSSPL.UNIT_FUSSPL : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∃ (st : B → B) (V : ℤ × B → (B →₀ ℝ) → FUSS.FussVtx B),
          (∀ (i : B),
              st (st i) = i ∧
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) ∧
            (∀ (x : ℤ × B),
                FUSSPL.IsPl χ x →
                  (FUSSPL.IsPl χ (FUSSPL.up χ st x) ∧
                      FUSSPL.dv χ (FUSSPL.up χ st x) = -FUSSPL.dv χ x ∧
                        FUSSPL.lv χ (FUSSPL.up χ st x) = -FUSSPL.lv χ x) ∧
                    (FUSSPL.dv χ (x.1 + 2, x.2) =
                          ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                            (FUSSPL.dv χ x) ∧
                        FUSSPL.lv χ (x.1 + 2, x.2) =
                            ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                              (FUSSPL.lv χ x) ∧
                          FUSSPL.dv χ x =
                            FUSSPL.lv χ x -
                              ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                                (FUSSPL.lv χ x)) ∧
                      FUSSPL.IsPl χ (FUSSPL.shk χ st m 1 x) ∧
                        FUSSPL.dv χ (FUSSPL.shk χ st m 1 x) =
                            FUSSPL.sgv (↑m)
                              (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                                (FUSSPL.dv χ x)) ∧
                          FUSSPL.lv χ (FUSSPL.shk χ st m 1 x) =
                            FUSSPL.sgv (↑m)
                              (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                                (FUSSPL.lv χ x))) ∧
              (∀ (x y : ℤ × B),
                  FUSSPL.IsPl χ x →
                    FUSSPL.IsPl χ y →
                      ((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ y))
                          (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                            (FUSSPL.lv χ x)) =
                        -((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ x)) (FUSSPL.lv χ y)) ∧
                ((∀ (x : ℤ × B),
                      FUSSPL.IsPl χ x →
                        ∀ (g : W),
                          V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) ∈
                              F16.verts (P1OF.cpfL cs χ m) ∧
                            ∀ (b : Bool),
                              FUSSRAY.ray χ m b
                                  (V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) =
                                (ROTCM.rotL B (Real.pi * (↑m * ↑x.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2)))
                                  (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x), 0)) ∧
                    (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                        ∃ (x : ℤ × B) (g : W),
                          FUSSPL.IsPl χ x ∧
                            0 ≤ x.1 ∧
                              x.1 ≤ ↑m * ↑χ.order + 1 ∧
                                v = V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
                      ∀ (x x' : ℤ × B),
                        FUSSPL.IsPl χ x →
                          FUSSPL.IsPl χ x' →
                            ∀ (g g' : W),
                              V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) =
                                  V x' (((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSPL.lv χ x')) ↔
                                ∃ (k : ℤ),
                                  x' = FUSSPL.shk χ st m k x ∧
                                    ((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSPL.lv χ x') =
                                      FUSSPL.sgv (↑m * k)
                                        (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
                  (∀ (x : ℤ × B),
                      FUSSPL.IsPl χ x →
                        ∀ (g : W) (y : B →₀ ℝ),
                          y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x) →
                            (x.1 = 0 →
                                V x y =
                                  {
                                    root :=
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FUSSPL.dv χ x),
                                    colour := 1, pt := y }) ∧
                              (∀ (k : ℕ),
                                  1 ≤ k →
                                    k ≤ m →
                                      (↑k - 1) * ↑χ.order < x.1 →
                                        x.1 ≤ ↑k * ↑χ.order →
                                          V x y =
                                            {
                                              root :=
                                                FUSSPL.sgv (↑k - 1)
                                                  (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                                    (FUSSPL.dv χ x)),
                                              colour := k, pt := FUSSPL.sgv (↑k - 1) y }) ∧
                                (x.1 = ↑m * ↑χ.order + 1 →
                                  V x y =
                                    {
                                      root :=
                                        FUSSPL.sgv (↑m - 1)
                                          (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                            (FUSSPL.dv χ x)),
                                      colour := 1, pt := FUSSPL.sgv (↑m - 1) y })) ∧
                    (∀ (x : ℤ × B),
                        FUSSPL.IsPl χ x →
                          ∀ (g : W) (y : B →₀ ℝ),
                            y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x) →
                              (∀ (w : W),
                                  R3EVEN.fuAct cs w (V x y) =
                                    V x (((F16.CoxeterSystem.geometricRepresentation cs) w) y)) ∧
                                R3EVEN.fuR χ m (V x y) = V (FUSSPL.up χ st x) (-y) ∧
                                  (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (V x y)) = V (-x.1, x.2) y) ∧
                      (∀ (s : ℤ) (f : Finset (FUSS.FussVtx B)),
                          f ∈ P1OF.cpfL cs χ m ↔
                            ∃ (C : Finset (ℤ × B)) (g : W),
                              FUSSPL.Cmp χ m s C ∧
                                f =
                                  Finset.image
                                    (fun (x : ℤ × B) ↦
                                      V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)))
                                    C) ∧
                        ∀ (s : ℤ) (C : Finset (ℤ × B)),
                          FUSSPL.Cmp χ m s C →
                            (∀ (g : W),
                                Set.InjOn
                                  (fun (x : ℤ × B) ↦
                                    V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)))
                                  ↑C) ∧
                              LinearIndependent ℝ fun (x : ↥C) ↦ FUSSPL.lv χ ↑x
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`fan`: `V_ℂ` is the real vector space `V × V`, `(a, b) = a + i b`; `rotL (ang)` is the multiplication by `ζ = exp(iπ/D)`; `cjL` is the conjugation. `Δ` is `cpfL cs χ m`; the first clauses say that its vertices, their identification and its faces are those of
the paper (`V x y = [x; y]`, places `IsPl`, shift `shk`, vectors `lv`, compatible sets `Cmp` in the window `[s, s + D - 1]`, for every `s`). `Φ` is a set of finite sets of indices `(ν, v)`; `coneOf` is the cone that they span; `IsCompleteFan` says that `Φ` is
closed under subsets, the rays of each cone are independent, cones meet in common faces and cover `V_ℂ`. Difference: roots have length `1` in Lean and length `√2` in the paper, so the `l_x` differ by one common positive factor, which changes no clause. The theorem
says also more: no two of the vectors span the same ray. `m ≥ 2` (the paper has `m ≥ 1`; `LevelOneFan.fan_level` is for `m ≥ 1`) and `W` finite irreducible.

`unitProof_FUSSPL`: The theorem has places `V x y` for the vertices `[x;y]` with the printed vectors `ρ_1` and `ρ_2`. One clause is `R^(D-m) S (V (t,i) y) = V (-t,i) y`, where `S` is the reflection automorphism of the library. So the map `R^(D-m) S`, which the theorems of this folder use for the complex conjugation on the complex, is the printed `S_1[(t,i);y] = [(-t,i);y]` of Section 2.2.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`FUSSRED.Cop`](#def-fussred-cop): A vertex `vx` of `V` in the copy `cp`.
- [`FUSS.FussVtx`](#def-fuss-fussvtx): A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`.
- [`F74.IsCompleteFan`](#def-f74-iscompletefan): The cones that the vectors `ρ_a`, `a ∈ c`, span for the sets `c` of the complex `Φ` form a complete simplicial fan in the subspace `E`: the vectors of each set are in `E` and linearly independent, two cones meet in the cone of the common labels, and the cones cover `E`.
- [`FUSSRED.Cop.linearOrder`](#def-fussred-cop-linearorder): A linear order on `Cop κ V` (any order would do); a local instance.
- [`FUSSRAY.ray`](#def-fussray-ray): The rays of the two copies, in `V ⊗ ℂ = V × V` (real part, imaginary part): with `ζ = exp(πi/(mh + 2))` and the phase number `n` of `v = (a, p)`, the vector `ρ₁(v) = ζ^n p` (`b = false`) and `ρ₂(v) = ζ^(n+1) p` (`b = true`).
- [`P1OF.cpfL`](#def-p1of-cpfl): `CPF^(m)(W)` as in Section 5.1: the faces `[f, z]`, `f` a face of the `m`-cluster complex `gammaP`, `z ∈ W`.
- [`F16.verts`](#def-f16-verts): The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.
- [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder): The linear order of a well-order of the labels.
- [`FUSSRAY.wL`](#def-fussray-wl): `w ∈ W` on `V ⊗ ℂ`.
- [`F74.coneOf`](#def-f74-coneof): The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations.
- [`ROTCM.rotL`](#def-rotcm-rotl): Multiplication by `exp(iθ)` on `V ⊗ ℂ = V × V` (real part, imaginary part).
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`FUSSRAY.cj`](#def-fussray-cj): Complex conjugation on `V ⊗ ℂ`.
- [`R3EVEN.fuR`](#def-r3even-fur): The rotation `R` on the point vertices: the label goes by `P1OF.rotP`; the point is kept, except that it is negated in the two cases `α_j^m ↦ -α_j`, `j ∈ J`, and `-α_i ↦ α_i^1`, `i ∈ K`, where the root is negated.
- [`FUSSRED.S12`](#def-fussred-s12): Two maps of the labels, with `D = mh + 2` and the maps `R` and `S` of the labels: `R^(D-m) S` for `false` and `R^(D-m+1) S` for `true`.
- [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation): **The standard geometric representation of a Coxeter system**: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`FUSSPL.Fw`](#def-fusspl-fw): `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).
- [`F16.simpleRoot`](#def-f16-simpleroot): The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.
- [`FUSSPL.IsPl`](#def-fusspl-ispl): A PLACE `(t, i)`: a time `t ∈ ℤ` and a node `i`, in `K` for even `t` and in `J` for odd `t`.
- [`FUSSPL.lv`](#def-fusspl-lv): `l_x = F_t ω_i`, `ω_i` the fundamental weight.
- [`FUSSPL.shk`](#def-fusspl-shk): `sh_m^k (t, i) = (t + k(mh + 2), i with mk stars)`.
- [`FUSSPL.sgv`](#def-fusspl-sgv): `(-1)^n y`.
- [`FUSSPL.Cmp`](#def-fusspl-cmp): An `m`-COMPATIBLE set of places in the window `[s, s + mh + 1]`: for two different places `x`, `y` of the set with `t_x ≤ t_y`, `⟨d_x, l_y⟩ = 0`.
- [`R3EVEN.fuAct`](#def-r3even-fuact): `w ∈ W` on the point vertices: `(a, p) ↦ (a, w p)`.
- [`MilnorFibres.Fan.rho`](#def-milnorfibres-fan-rho): The vector `ρ₁(v)` (`b = false`) or `ρ₂(v)` (`b = true`) of an element of the two copies.
- [`MilnorFibres.Fan.ang`](#def-milnorfibres-fan-ang): The angle `π/D`, `ζ = exp(iπ/D)`, `D = mh + 2`.
- [`MilnorFibres.Fan.cjL`](#def-milnorfibres-fan-cjl): Complex conjugation as a linear map.
- [`MilnorFibres.Fan.IsAut`](#def-milnorfibres-fan-isaut): `T` is an automorphism of the complex `K`.
- [`FUSSPL.UNIT_FUSSPL`](#def-fusspl-unit-fusspl): The proposition that `FUSSPL.unitProof_FUSSPL` proves.
- [`FUSSPL.dv`](#def-fusspl-dv): `d_x = F_t α_i`.
- [`R3EVEN.fuS`](#def-r3even-fus): The reflection `S` on the point vertices `(a, p)`.
- [`FUSSPL.up`](#def-fusspl-up): `x[1] = (t + h, i*)`; `st` is `i ↦ i*`.
- [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform): **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.
- [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod): The product of the simple reflections of colour `b` (in any order: they commute): `c_b = χ.prod true`, `c_w = χ.prod false`.

**5. `#print axioms`.**

```text
'MilnorFibres.LevelOneFan.fan_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.Fan.fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'FUSSPL.unitProof_FUSSPL' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.LevelOneFan.fan_level`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)

`MilnorFibres.Fan.fan`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

`FUSSPL.unitProof_FUSSPL`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `1 ≤ m`

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.LevelOneFan.fan_level` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.4 Theorem 2.2

**1. Informal statement** (the printed text).

> Let $m\ge1$, $H\le G$ and $s=\dim_\C E_H$. The fixed set $|\Delta|^H$ has dimension at most $s-1$, and it is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$. It is empty for $s=0$.

**2. Lean names.**

- `MilnorFibres.Fan.fixcomplex`, file `MilnorFibres/ShortProofs/Fan.lean`
- `MilnorFibres.LevelOneFan.fixed_level_one`, file `MilnorFibres/ShortProofs/LevelOneFan.lean`

Status: proved. Note: the first is for m >= 2, the second for m = 1.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.Fan.fixcomplex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m)
  (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) :
  (∀ x ∈ N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ m)),
      ∃ t ∈ MILROT.Kx χ m,
        (∀ (v : MILROT.VT χ m), v ∈ t ↔ ↑x v ≠ 0) ∧
          (∀ g ∈ H, ∀ v ∈ t, g • v ∈ t ∧ ↑x (g • v) = ↑x v) ∧
            Nat.card { o : MulAction.orbitRel.Quotient (↥H) (MILROT.VT χ m) // ∃ v ∈ t, Quotient.mk'' v = o } ≤
              Module.finrank ℂ ↥(MILROT.fxS H)) ∧
    (∃ (𝒜 : Set (AffineSubspace ℝ (MILROT.VT χ m → ℝ))),
        𝒜.Finite ∧
          (∀ A ∈ 𝒜, Module.finrank ℝ ↥A.direction + 1 ≤ Module.finrank ℂ ↥(MILROT.fxS H)) ∧
            ∀ x ∈ N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ m)), ∃ A ∈ 𝒜, ↑x ∈ A) ∧
      (0 < Module.finrank ℂ ↥(MILROT.fxS H) →
          Nonempty
            (ContinuousMap.HomotopyEquiv (↑(N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ m))))
              (N3REC.Wdg ((m * χ.order + 2 - 1) ^ Module.finrank ℂ ↥(MILROT.fxS H))
                (Module.finrank ℂ ↥(MILROT.fxS H) - 1)))) ∧
        (Module.finrank ℂ ↥(MILROT.fxS H) = 0 → IsEmpty ↑(N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ m))))
```

```lean
theorem MilnorFibres.LevelOneFan.fixed_level_one {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) :
  ∃ (A : MulAction (MILROT.GG cs (1 * χ.order + 2)) (MILROT.VT χ 1)) (hA : MILROT.IsRot χ 1 false A),
    ∀ (H : Subgroup (MILROT.GG cs (1 * χ.order + 2))),
      (∃ (𝒜 : Set (AffineSubspace ℝ (MILROT.VT χ 1 → ℝ))),
          𝒜.Finite ∧
            (∀ A ∈ 𝒜, Module.finrank ℝ ↥A.direction + 1 ≤ Module.finrank ℂ ↥(MILROT.fxS H)) ∧
              ∀ x ∈ N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ 1)), ∃ A ∈ 𝒜, ↑x ∈ A) ∧
        Nonempty
            (ContinuousMap.HomotopyEquiv (↑(N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ 1))))
              (P7C55S.SphereWedge (↑(Module.finrank ℂ ↥(MILROT.fxS H)) - 1)
                ((1 * χ.order + 2 - 1) ^ Module.finrank ℂ ↥(MILROT.fxS H)))) ∧
          (Module.finrank ℂ ↥(MILROT.fxS H) = 0 → IsEmpty ↑(N3REC.Fx H (HXP3T95HT.R (MILROT.Kx χ 1))))
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`R (Kx χ m)` is `|Δ|` in barycentric coordinates; `vtA` is the action of `G` on the vertices, `(w, z)` as `R^k w` for `z = exp(2πik/D)`, because `ρ_1(g v) = g ρ_1(v)` and `ζ² ρ_1(v) = ρ_1(R v)`; `Fx H` is the fixed set; `fxS H` is `E_H`; `Wdg N k` is
the wedge of `N` spheres of dimension `k` (for `k = 0` it has `N + 1` points). "Dimension at most `s - 1`" is stated as: the fixed set, a compact polyhedron in the space of barycentric coordinates, is contained in a finite union of affine subspaces `A` with
`dim A + 1 ≤ s`. `m ≥ 2` (the paper has `m ≥ 1`; `LevelOneFan.fixed_level_one` is for `m = 1`), `W` finite irreducible, `H` any subgroup.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`HXP3T95HT.R`](#def-hxp3t95ht-r): The realization in coordinates.
- [`MILROT.VT`](#def-milrot-vt): The vertices of `CPF^(m)(W)`.
- [`MILROT.Kx`](#def-milrot-kx): The complex `CPF^(m)(W)` as a family of sets of its vertices.
- [`N3REC.Fx`](#def-n3rec-fx): The points fixed by a subgroup.
- [`N3REC.ractR`](#def-n3rec-ractr): An instance: `MulAction G (HXP3T95HT.R L)`.
- [`MILROT.instFintypeVT`](#def-milrot-instfintypevt): An instance: `Fintype (MILROT.VT χ m)`.
- [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt): An instance: `DecidableEq (MILROT.VT χ m)`.
- [`MILROT.vtA`](#def-milrot-vta): The action of `W × μ_D` on the vertices: `(w, ζ) v = R^j (w v)` for `ζ^(-1) = exp(2πij/D)`.
- [`N3REC.GInv`](#def-n3rec-ginv): `G` acts on the family `L`.
- [`MILROT.IsRot`](#def-milrot-isrot): `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`).
- [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord): The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1.
- [`MILROT.fxS`](#def-milrot-fxs): The fixed space of a subgroup, as a complex subspace.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`N3REC.Wdg`](#def-n3rec-wdg): The wedge of `r` spheres of dimension `q`.
- [`TopCat.sphereWedge`](#def-topcat-spherewedge): The wedge sum `⋁_{i : J} S^{dim i}` of spheres `TopCat.sphere (dim i)` glued along `TopCat.sphereBasepoint (dim i)`, as an object of `TopCat.{w}`.
- [`P7C55S.SphereWedge`](#def-p7c55s-spherewedge): The wedge of `k` spheres of dimension `d` as a space.
- [`P7C55S.sphereWedgeTop`](#def-p7c55s-spherewedgetop): The wedge of `k` spheres of dimension `d`, as an object of `TopCat`; in dimension `d < 0` it is the empty space (the sphere of dimension `-1`).

**5. `#print axioms`.**

```text
'MilnorFibres.Fan.fixcomplex' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.LevelOneFan.fixed_level_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.Fan.fixcomplex`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

`MilnorFibres.LevelOneFan.fixed_level_one`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.Fan.fixcomplex` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.5 Theorem 3.5

**1. Informal statement** (the printed text).

> Let $W$ be a finite irreducible reflection group of rank $n\ge1$ with a two-colouring, and let $m\ge1$. There is a homeomorphism $\Psi\colon\VC\to\VC$ with the following properties.
> \begin{enumerate}
> \item $\Psi(0)=0$, $\Psi(C)=C$, and $\Psi$ commutes with $W$, with complex conjugation and with multiplication by $\zeta=e^{\pi\ii/D}$. For $r>0$ we have $\Psi(r^\kappa z)=r\Psi(z)$.
> \item For each facet $A$ the set $\Psi(C_1(A)^\circ)$ consists of regular points, and near it there is a basis $u_a$, $a\in A$, of the real flat functions with
> \[
> u_a\Bigl(\Psi\bigl(\textstyle\sum_{a'\in A}\psi_{a'}\rho_1(a')\bigr)\Bigr)=\psi_a .
> \]
> \item If a regular point $x$ has the property that all real flat functions are real at $x$, then $x\in\Psi(C_1)$.
> \end{enumerate}

**2. Lean names.**

- `K1.Z3Per.thm_period`, file `MilnorFibres/ShortProofs/PeriodAllLevels.lean`
- `Z3Per.thm_period`, file `Library/MilnorSteps/FacetBasis.lean`
- `MPO.period`, file `Library/MilnorTools/PeriodOdd.lean`
- `MilnorFibres.PeriodExistence.period_map`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

Status: proved. Note: K1.Z3Per.thm_period is for every m >= 1, the other three are for m >= 2.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem K1.Z3Per.thm_period {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm2 : 1 ≤ m) :
  ∃ (st : B → B),
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ∧
      ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
        Z3Flat.IsRl cs χ m R ∧
          Z3Per.IsPR cs χ st m R Ψ.symm ∧
            (Ψ ((CLCHART.toVC cs) 0) = (CLCHART.toVC cs) 0 ∧
                ⇑Ψ '' Z3Per.Ch cs = Z3Per.Ch cs ∧
                  (∀ (w : W) (z : CLCHART.VC cs), Ψ (w • z) = w • Ψ z) ∧
                    (∀ (z : CLCHART.VC cs), Ψ (CLHALF.cj cs z) = CLHALF.cj cs (Ψ z)) ∧
                      (∀ (z : CLCHART.VC cs),
                          Ψ (CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) z) =
                            CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) (Ψ z)) ∧
                        ∀ (r : ℝ), 0 < r → ∀ (z : CLCHART.VC cs), Ψ (r ^ ((↑m * ↑χ.order + 2) / 2) • z) = r • Ψ z) ∧
              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  ↑A ∈ VIII11M.Fcs χ st m →
                    (∀ z ∈ Z3Per.C1o cs χ m A, Ψ z ∈ CLCHART.Reg cs) ∧
                      ∃ (a : B ≃ ↥A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ),
                        IsOpen O ∧
                          (∀ z ∈ Z3Per.C1o cs χ m A, CLFOLDOPP.vc cs (Ψ z) ∈ O) ∧
                            (∀ z ∈ O, ∃ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e = z) ∧
                              (∀ (e : ↑(CLCHART.Reg cs)),
                                  CLFOLDOPP.vc cs ↑e ∈ O →
                                    ORTHM.IsFramem cs χ m u e ∧
                                      (∀ (i : B), (fun (z : B → ℂ) ↦ u z i) ∈ R e) ∧
                                        ∀ f ∈ R e,
                                          ∃ (c : B → ℝ),
                                            ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e),
                                              f z = ∑ i : B, ↑(c i) * u z i) ∧
                                ∀ (ψ : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                                  (∀ a ∈ A, 0 < ψ a) →
                                    ∀ (i : B),
                                      u
                                          (CLFOLDOPP.vc cs
                                            (Ψ ((CLCHART.toVC cs) (∑ a ∈ A, ψ a • VIII11M.rv χ m false a))))
                                          i =
                                        ↑(ψ ↑(a i))) ∧
                ∀ (e : ↑(CLCHART.Reg cs)),
                  (∀ f ∈ R e, (f (CLFOLDOPP.vc cs ↑e)).im = 0) → ↑e ∈ ⇑Ψ '' SETCMP.Cone1 cs χ st m
```

```lean
theorem Z3Per.thm_period {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm2 : 2 ≤ m) :
  ∃ (st : B → B),
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ∧
      ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
        Z3Flat.IsRl cs χ m R ∧
          Z3Per.IsPR cs χ st m R Ψ.symm ∧
            (Ψ ((CLCHART.toVC cs) 0) = (CLCHART.toVC cs) 0 ∧
                ⇑Ψ '' Z3Per.Ch cs = Z3Per.Ch cs ∧
                  (∀ (w : W) (z : CLCHART.VC cs), Ψ (w • z) = w • Ψ z) ∧
                    (∀ (z : CLCHART.VC cs), Ψ (CLHALF.cj cs z) = CLHALF.cj cs (Ψ z)) ∧
                      (∀ (z : CLCHART.VC cs),
                          Ψ (CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) z) =
                            CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) (Ψ z)) ∧
                        ∀ (r : ℝ), 0 < r → ∀ (z : CLCHART.VC cs), Ψ (r ^ ((↑m * ↑χ.order + 2) / 2) • z) = r • Ψ z) ∧
              (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                  ↑A ∈ VIII11M.Fcs χ st m →
                    (∀ z ∈ Z3Per.C1o cs χ m A, Ψ z ∈ CLCHART.Reg cs) ∧
                      ∃ (a : B ≃ ↥A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ),
                        IsOpen O ∧
                          (∀ z ∈ Z3Per.C1o cs χ m A, CLFOLDOPP.vc cs (Ψ z) ∈ O) ∧
                            (∀ z ∈ O, ∃ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e = z) ∧
                              (∀ (e : ↑(CLCHART.Reg cs)),
                                  CLFOLDOPP.vc cs ↑e ∈ O →
                                    ORTHM.IsFramem cs χ m u e ∧
                                      (∀ (i : B), (fun (z : B → ℂ) ↦ u z i) ∈ R e) ∧
                                        ∀ f ∈ R e,
                                          ∃ (c : B → ℝ),
                                            ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e),
                                              f z = ∑ i : B, ↑(c i) * u z i) ∧
                                ∀ (ψ : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                                  (∀ a ∈ A, 0 < ψ a) →
                                    ∀ (i : B),
                                      u
                                          (CLFOLDOPP.vc cs
                                            (Ψ ((CLCHART.toVC cs) (∑ a ∈ A, ψ a • VIII11M.rv χ m false a))))
                                          i =
                                        ↑(ψ ↑(a i))) ∧
                ∀ (e : ↑(CLCHART.Reg cs)),
                  (∀ f ∈ R e, (f (CLFOLDOPP.vc cs ↑e)).im = 0) → ↑e ∈ ⇑Ψ '' SETCMP.Cone1 cs χ st m
```

```lean
theorem MPO.period : ODDPLAN.GOAL fun (m : ℕ) ↦ 2 ≤ m
```

```lean
theorem MilnorFibres.PeriodExistence.period_map {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    Z3Flat.IsRl cs χ m R ∧
      EXTENDM.IsHolForm cs χ st m Ψ.symm ∧
        Z3Per.IsPR cs χ st m R Ψ.symm ∧
          (Ψ ((CLCHART.toVC cs) 0) = (CLCHART.toVC cs) 0 ∧
              ⇑Ψ '' Z3Per.Ch cs = Z3Per.Ch cs ∧
                (∀ (w : W) (z : CLCHART.VC cs), Ψ (w • z) = w • Ψ z) ∧
                  (∀ (z : CLCHART.VC cs), Ψ (CLHALF.cj cs z) = CLHALF.cj cs (Ψ z)) ∧
                    (∀ (z : CLCHART.VC cs),
                        Ψ (CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) z) =
                          CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) (Ψ z)) ∧
                      ∀ (r : ℝ), 0 < r → ∀ (z : CLCHART.VC cs), Ψ (r ^ ((↑m * ↑χ.order + 2) / 2) • z) = r • Ψ z) ∧
            (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
                ↑A ∈ VIII11M.Fcs χ st m →
                  (∀ z ∈ Z3Per.C1o cs χ m A, Ψ z ∈ CLCHART.Reg cs) ∧
                    ∃ (a : B ≃ ↥A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ),
                      IsOpen O ∧
                        (∀ z ∈ Z3Per.C1o cs χ m A, CLFOLDOPP.vc cs (Ψ z) ∈ O) ∧
                          (∀ z ∈ O, ∃ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e = z) ∧
                            (∀ (e : ↑(CLCHART.Reg cs)),
                                CLFOLDOPP.vc cs ↑e ∈ O →
                                  ORTHM.IsFramem cs χ m u e ∧
                                    (∀ (i : B), (fun (z : B → ℂ) ↦ u z i) ∈ R e) ∧
                                      ∀ f ∈ R e,
                                        ∃ (c : B → ℝ),
                                          ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e),
                                            f z = ∑ i : B, ↑(c i) * u z i) ∧
                              ∀ (ψ : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                                (∀ a ∈ A, 0 < ψ a) →
                                  ∀ (i : B),
                                    u
                                        (CLFOLDOPP.vc cs
                                          (Ψ ((CLCHART.toVC cs) (∑ a ∈ A, ψ a • VIII11M.rv χ m false a))))
                                        i =
                                      ↑(ψ ↑(a i))) ∧
              ∀ (e : ↑(CLCHART.Reg cs)),
                (∀ f ∈ R e, (f (CLFOLDOPP.vc cs ↑e)).im = 0) → ↑e ∈ ⇑Ψ '' SETCMP.Cone1 cs χ st m
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

The theorem is for every finite irreducible W (`IsIrreducible M`), each two-colouring chi and m >= 2, odd or even; rank one is included. The conclusion has first the node permutation `st` (-w_0 on the simple roots; the
fan of the library depends on it, and it is determined by W), then R and Psi. `IsRl cs chi m R` says that R is the real structure `S_R` of Section 3.3 of the paper. `VC cs` is V_C, `toVC cs 0` is 0, `vc cs e` are the
coordinates of the point e at the simple roots, `Reg cs` the regular points, `Ch cs` the open chamber, `cj` complex conjugation, `zc cs t` the multiplication by exp(i t); pi/(m h + 2) is pi/D. The radial law has r^((m h + 2)/2) = r^kappa.
A facet A is a set of almost positive coloured roots `Cl` in `Fcs chi st m` (the facets of CPF^(m)(W)); `rv chi m false a` is rho_1(a); `C1o cs chi m A` is C_1(A)^o. In (2) the basis u is indexed by B through a bijection a : B = A,
O is the neighbourhood; the printed basis `u_a`, `a ∈ A`, of the real flat functions near the set is: at each point of O the u_i are a frame, belong to R, and each element of R is a real combination of them. The vertices are the coloured roots, not the places of
Section 2. The clause `IsPR cs chi st m R Psi.symm` is an addition: it gives the further properties of the map that the later sections use (the same Psi in Theorem 3.5 and Proposition 3.7). The proof
is uniform in W.

Notes:

- `Z3Per.thm_period` is the printed statement. `MPO.period` is the form that the library uses: there is a map with the property `IsHolForm`.
- `MilnorFibres.PeriodMap.period_of` gives the map from Proposition A.16 and Lemma A.17 as hypotheses, along the printed proof. See the entry of Proposition A.13.

One more theorem:

* `period_map`: for each finite irreducible Coxeter system, each two-colouring `χ` and each `m ≥ 2` there are `R` with `IsRl` and a homeomorphism `Ψ` with the clauses (1), (2), (3) of Theorem 3.5, and `Φ' = Ψ⁻¹` has `IsHolForm` and `IsPR`. `IsHolForm` has in addition the flat coordinates near every point of an open star, and not only over the open cones. `st` is the permutation `i ↦ i*`; it exists and is unique (`star_unique`).
* The sign conventions and the models of the complex are those of the library theorems.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation): **The standard geometric representation of a Coxeter system**: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`FUSSPL.Fw`](#def-fusspl-fw): `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`F16.simpleRoot`](#def-f16-simpleroot): The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.
- [`CLCHART.VC`](#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`CLCHART.Reg`](#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc): An instance: `TopologicalSpace (CLCHART.VC cs)`.
- [`Z3Flat.IsRl`](#def-z3flat-isrl): `R` IS THE REAL STRUCTURE `𝒮_ℝ`: `R e` is the set of the germs at the regular point `e` of the real flat functions.
- [`Z3Per.IsPR`](#def-z3per-ispr): `Φ'` (the inverse of the map `Ψ` of the paper) is a period map, and near each regular point the flat coordinates of the fan are a frame of REAL flat functions.
- [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc): An instance: `AddCommGroup (CLCHART.VC cs)`.
- [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc): An instance: `_root_.Module ℝ (CLCHART.VC cs)`.
- [`CLCHART.toVC`](#def-clchart-tovc): The pair of coordinate vectors of a pair of vectors.
- [`Z3Per.Ch`](#def-z3per-ch): The open chamber `C`, as a set of points of `V_ℂ`.
- [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc): `W` acts on `V_ℂ` by the reflection representation on both parts.
- [`CLHALF.cj`](#def-clhalf-cj): Complex conjugation of `V_ℂ`.
- [`CLHALF.zc`](#def-clhalf-zc): Multiplication by `e^(iθ)` on `V_ℂ`.
- [`VIII11M.Fcs`](#def-viii11m-fcs): The facets of the complex, as sets of classes.
- [`Z3Per.C1o`](#def-z3per-c1o): The open cone `C_1(A)°` over the facet `A` of the first copy.
- [`CLFOLDOPP.vc`](#def-clfoldopp-vc): A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector.
- [`ORTHM.IsFramem`](#def-orthm-isframem): `g` is a frame of level `m` at the regular point `e`: `n` solutions near `e` with independent gradients.
- [`VIII11M.rv`](#def-viii11m-rv): The vector `ρ_1(v)` (`b = false`) or `ρ_2(v)` (`b = true`) of a vertex `v = [x; y]`: it is computed from any pair `(x, y)` of the class.
- [`SETCMP.Cone1`](#def-setcmp-cone1): **THE CONE OVER THE FIRST COPY** of `CPF^(m)(W)` in the space with the fan: the sums `∑ λ_a ρ_1(a)` over the vertices `a` of one facet `A`, all `λ_a ≥ 0`.
- [`ODDPLAN.GOAL`](#def-oddplan-goal): The goal for the levels in `E`.
- [`EXTENDM.IsHolForm`](#def-extendm-isholform): The clauses of `HOLM.HolFormm` for one map `Φ'` of `V_ℂ`.

**5. `#print axioms`.**

```text
'K1.Z3Per.thm_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z3Per.thm_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPO.period' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.PeriodExistence.period_map' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`K1.Z3Per.thm_period`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)

`Z3Per.thm_period`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

`MPO.period`:

- Cited theorems: **none**.
- Conditions in front of the statement: none.

`MilnorFibres.PeriodExistence.period_map`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms K1.Z3Per.thm_period` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.6 Theorem 4.1

**1. Informal statement** (the printed text).

> Let $m\ge1$, and suppose that there is a homogeneous $W$-invariant polynomial $P_0$ on $\VC$ of degree $D$ with $\Re P_0(x)>0$ for all $x\in\Kper$, and that a good form exists. Then
> \begin{enumerate}
> \item there is a good form $P$ with $\Re P>0$ on $\Kper$, and for each such $P$ the map $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$;
> \item for each good form $Q$ and each of the two signs $\pm$, the complex $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R^{\pm1}$, is $G$-homotopy equivalent to $\{Q=1\}$;
> \item for each $P$ as in (1) the set $A_P=\{P(x)^{-1/D}x:x\in\Kper\}$ is closed in $\{P=1\}$, and it is a strong deformation retract of $\{P=1\}$ by a homotopy that commutes with $G$;
> \item for each good form $Q$ and each of the two signs $\pm$, the fibre $\{Q=1\}$ contains a closed $G$-stable subset that is $G$-homeomorphic to $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R^{\pm1}$, and that is a strong deformation retract of $\{Q=1\}$ by a homotopy that commutes with $G$.
> \end{enumerate}

**2. Lean names.**

- `MilnorFibres.CriterionPrinted.criterion_printed`, file `MilnorFibres/ShortProofs/CriterionPrinted.lean`
- `MilnorFibres.CriterionPrinted.criterion_all`, file `MilnorFibres/ShortProofs/CriterionPrinted.lean`
- `LV1.MilnorFibres.CriterionPrinted.criterion_printed`, file `MilnorFibres/ShortProofs/AllLevelsCriterion.lean`
- `LV1.MilnorFibres.CriterionPrinted.criterion_all`, file `MilnorFibres/ShortProofs/AllLevelsCriterion.lean`

Status: proved. Note: the theorems with the names LV1.* are for every m >= 1, the others are for m >= 2.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.CriterionPrinted.criterion_printed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 2 ≤ m) :
  ∃! st : B → B,
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ∧
      (∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ) ∧
        ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ →
            SETCMP.KC cs χ st m Ψ.symm = CLFOLDOPP.vc cs '' ⇑Ψ '' SETCMP.Cone1 cs χ st m \ {0} ∧
              ∀ (P₀ : MvPolynomial B ℂ),
                P₀.IsHomogeneous (m * χ.order + 2) →
                  (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀) →
                    (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P₀).re) →
                      (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) →
                        MilnorFibres.CriterionPrinted.Parts cs χ st m Ψ
```

```lean
theorem MilnorFibres.CriterionPrinted.criterion_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 2 ≤ m)
  {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} {Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hΨ : MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ) {P₀ : MvPolynomial B ℂ}
  (h1 : P₀.IsHomogeneous (m * χ.order + 2))
  (h2 : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀)
  (h3 : ∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P₀).re) :
  MilnorFibres.CriterionPrinted.Parts cs χ st m Ψ
```

```lean
theorem LV1.MilnorFibres.CriterionPrinted.criterion_printed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) :
  ∃! st : B → B,
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ∧
      (∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ) ∧
        ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ →
            SETCMP.KC cs χ st m Ψ.symm = CLFOLDOPP.vc cs '' ⇑Ψ '' SETCMP.Cone1 cs χ st m \ {0} ∧
              ∀ (P₀ : MvPolynomial B ℂ),
                P₀.IsHomogeneous (m * χ.order + 2) →
                  (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀) →
                    (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P₀).re) →
                      (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) →
                        MilnorFibres.CriterionPrinted.Parts cs χ st m Ψ
```

```lean
theorem LV1.MilnorFibres.CriterionPrinted.criterion_all {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ)
  (hm2 : 1 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} {Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs}
  (hΨ : MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ) {P₀ : MvPolynomial B ℂ}
  (h1 : P₀.IsHomogeneous (m * χ.order + 2))
  (h2 : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀)
  (h3 : ∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P₀).re) :
  MilnorFibres.CriterionPrinted.Parts cs χ st m Ψ
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):



The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation): **The standard geometric representation of a Coxeter system**: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`FUSSPL.Fw`](#def-fusspl-fw): `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`F16.simpleRoot`](#def-f16-simpleroot): The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.
- [`CLCHART.VC`](#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`CLCHART.Reg`](#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc): An instance: `TopologicalSpace (CLCHART.VC cs)`.
- [`MilnorFibres.PeriodStages.IsPeriodMap`](#def-milnorfibres-periodstages-isperiodmap): **`Ψ` is a period map with the real form `R`**: the clauses (1), (2), (3) of Theorem 3.5, word for word those of `PeriodExistence.period_map`.
- [`SETCMP.KC`](#def-setcmp-kc): The punctured cone `K_1 - 0` in the coordinates of the simple roots.
- [`CLFOLDOPP.vc`](#def-clfoldopp-vc): A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector.
- [`SETCMP.Cone1`](#def-setcmp-cone1): **THE CONE OVER THE FIRST COPY** of `CPF^(m)(W)` in the space with the fan: the sums `∑ λ_a ρ_1(a)` over the vertices `a` of one facet `A`, all `λ_a ≥ 0`.
- [`LINEZ.EndV`](#def-linez-endv): `End(V_ℂ)`.
- [`LINEZ.gC`](#def-linez-gc): The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`MilnorFibres.CriterionPrinted.Parts`](#def-milnorfibres-criterionprinted-parts): The four parts of Theorem 4.1 for the period cone of the homeomorphism `Ψ`.

**5. `#print axioms`.**

```text
'MilnorFibres.CriterionPrinted.criterion_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.CriterionPrinted.criterion_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'LV1.MilnorFibres.CriterionPrinted.criterion_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LV1.MilnorFibres.CriterionPrinted.criterion_all' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.CriterionPrinted.criterion_printed`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)

`MilnorFibres.CriterionPrinted.criterion_all`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ` (named `hΨ`)
  - `P₀.IsHomogeneous (m * χ.order + 2)` (named `h1`)
  - `∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀` (named `h2`)
  - `∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P₀).re` (named `h3`)

`LV1.MilnorFibres.CriterionPrinted.criterion_printed`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)

`LV1.MilnorFibres.CriterionPrinted.criterion_all`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ` (named `hΨ`)
  - `P₀.IsHomogeneous (m * χ.order + 2)` (named `h1`)
  - `∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P₀ = (MvPolynomial.eval z) P₀` (named `h2`)
  - `∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P₀).re` (named `h3`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.CriterionPrinted.criterion_printed` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.7 Theorem 5.1

**1. Informal statement** (the printed text).

> For every finite irreducible reflection group $W$ and every $m\ge1$ there is a good form of degree $mh+2$. It can be chosen with real coefficients.

**2. Lean names.**

- `MilnorFibres.Existence.exists_good`, file `MilnorFibres/ShortProofs/Existence.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.Existence.exists_good {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) :
  ∃ (Q : MvPolynomial B ℝ), MILROT.IsGood cs (m * χ.order + 2) ((MvPolynomial.map (algebraMap ℝ ℂ)) Q)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

5.1 (`exists_good`): `h` is `χ.order`, the order of the product of the two colour classes of a two-colouring, as in the paper; `IsGood` is Definition 2.4; `Q` is the form with real coefficients. The step to real coefficients is not that of the paper (which takes the real or the imaginary part of `f`); the statement is the same.
5.2 (`singular_polynomials`): `ρ` is a faithful irreducible representation of a finite group by real orthogonal `n × n` matrices that is generated by reflections (`ReflRep`); so this is a finite irreducible reflection group in orthonormal real coordinates. The number `h` is given by `h n = 2 · (number of the reflections)`. `Singular c q` says that
all Dunkl operators with the constant parameter `c` annihilate `q`: for each direction `u` and each point `x` off the mirrors `∂_u q(x) = c Σ_b (⟨b,u⟩/⟨b,x⟩)(q(x) - q(s_b x))`, with one root for each mirror; the quotients do not depend on the length of the roots. The theorem holds also for `n = 1` and `m = 0`. It is proved here and it is not a hypothesis.
No other difference from the paper.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.

**5. `#print axioms`.**

```text
'MilnorFibres.Existence.exists_good' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.Existence.exists_good`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.Existence.exists_good` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.8 Theorem 5.2

**1. Informal statement** (the printed text).

> Let $n\ge2$ and $m\ge1$. There is a nonconstant $W$-invariant polynomial $f$ on $\VC$ all of whose first partial derivatives in orthonormal real coordinates are singular for $c=(mh+1)/h$.

**2. Lean names.**

- `MilnorFibres.Existence.singular_polynomials`, file `MilnorFibres/ShortProofs/Existence.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.Existence.singular_polynomials {G : Type} [Group G] [Fintype G] {n : ℕ}
  {ρ : G →* Matrix (Fin n) (Fin n) ℝ} (hr : N3LAST.ReflRep ρ) {h : ℕ} (hh : h * n = 2 * (N3LAST.refs ρ).card)
  (m : ℕ) :
  ∃ (f : N3LAST.Po n),
    N3LAST.InvPoly ρ f ∧
      (∀ (a : ℂ), f ≠ MvPolynomial.C a) ∧
        ∀ (j : Fin n), N3LAST.Singular ρ (↑(m * h + 1) / ↑h) ((MvPolynomial.pderiv j) f)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

5.1 (`exists_good`): `h` is `χ.order`, the order of the product of the two colour classes of a two-colouring, as in the paper; `IsGood` is Definition 2.4; `Q` is the form with real coefficients. The step to real coefficients is not that of the paper (which takes the real or the imaginary part of `f`); the statement is the same.
5.2 (`singular_polynomials`): `ρ` is a faithful irreducible representation of a finite group by real orthogonal `n × n` matrices that is generated by reflections (`ReflRep`); so this is a finite irreducible reflection group in orthonormal real coordinates. The number `h` is given by `h n = 2 · (number of the reflections)`. `Singular c q` says that
all Dunkl operators with the constant parameter `c` annihilate `q`: for each direction `u` and each point `x` off the mirrors `∂_u q(x) = c Σ_b (⟨b,u⟩/⟨b,x⟩)(q(x) - q(s_b x))`, with one root for each mirror; the quotients do not depend on the length of the roots. The theorem holds also for `n = 1` and `m = 0`. It is proved here and it is not a hypothesis.
No other difference from the paper.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`N3LAST.ReflRep`](#def-n3last-reflrep): `ρ` is the geometric representation of a finite irreducible real reflection group (of rank at least one: there is a reflection).
- [`N3LAST.refs`](#def-n3last-refs): The reflections of the group.
- [`N3LAST.Po`](#def-n3last-po): The polynomials in `n` variables over `ℂ`.
- [`N3LAST.InvPoly`](#def-n3last-invpoly): `p` is an invariant polynomial.
- [`N3LAST.Singular`](#def-n3last-singular): `q` is killed by the Dunkl operators `∇_u = ∂_u - c ∑_s α_s(u)/α_s(x) (1 - s)`, off the mirrors.

**5. `#print axioms`.**

```text
'MilnorFibres.Existence.singular_polynomials' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.Existence.singular_polynomials`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `N3LAST.ReflRep ρ` (named `hr`)
  - `h * n = 2 * (N3LAST.refs ρ).card` (named `hh`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.Existence.singular_polynomials` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.9 Theorem 6.2

**1. Informal statement** (the printed text).

> Let $m\ge2$ be even, let $q$ be as in Proposition 6.1, and let $P(x)=\ip{q(x)}{q(x)}$.
> \begin{enumerate}
> \item $P$ is a good form with real coefficients, and $P(x)$ is real and positive for $x\in\Kper$.
> \item $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$.
> \item The set $Z=\Kper\cap\{P=1\}=\{x:q(x)\in V,\ |q(x)|=1\}$ is a strong deformation retract of $\{P=1\}$ by a homotopy $h_t$ that commutes with $G$ and with complex conjugation. For $q(x)=a+\ii b$ with $a,b\in V$ the vector $q(h_t(x))$ is a positive multiple of $a+\ii(1-t)b$, and $(h_t)$ is the only continuous homotopy with $h_0=\id$ and this property.
> \end{enumerate}

**2. Lean names.**

- `Z2EVEN.even`, file `Library/MilnorSteps/EvenRetraction.lean`
- `Z3EvPer.even_period`, file `Library/MilnorSteps/EvenPeriodRetraction.lean`
- `MilnorFibres.PeriodExistence.even_exists`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem Z2EVEN.even {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') (he : Even m) {q : B → MvPolynomial B ℂ}
  (hq : ∀ (i : B), (q i).IsHomogeneous (m / 2 * χ.order + 1))
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))
  (hK : ∀ (z : B → ℂ), z ∈ SETCMP.KC cs χ st m Φ' ↔ z ≠ 0 ∧ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0) :
  ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)),
    (∃ (Q : MvPolynomial B ℝ), (MvPolynomial.map (algebraMap ℝ ℂ)) Q = EVMIL.sqQ M q) ∧
      (∀ z ∈ SETCMP.KC cs χ st m Φ',
          ((MvPolynomial.eval z) (EVMIL.sqQ M q)).im = 0 ∧ 0 < ((MvPolynomial.eval z) (EVMIL.sqQ M q)).re) ∧
        (∃ (f : C(↥(MILROT.KK hM χ hm2 hst hH), ↥hP.Lev)),
            (∀ (x : ↥(MILROT.KK hM χ hm2 hst hH)),
                ↑(f x) = (MvPolynomial.eval ↑x) (EVMIL.sqQ M q) ^ (-(1 / ↑(m * χ.order + 2))) • ↑x) ∧
              MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) f) ∧
          (∀ (x : ↥hP.Lev), ↑x ∈ SETCMP.KC cs χ st m Φ' ↔ ∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) ∧
            (∃! H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev), (∀ (x : ↥hP.Lev), H (0, x) = x) ∧ Z2EVEN.IsRay hP H) ∧
              ∀ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                (∀ (x : ↥hP.Lev), H (0, x) = x) →
                  Z2EVEN.IsRay hP H →
                    (∀ (x : ↥hP.Lev), ↑(H (1, x)) ∈ SETCMP.KC cs χ st m Φ') ∧
                      (∀ (t : ↑unitInterval) (x : ↥hP.Lev), ↑x ∈ SETCMP.KC cs χ st m Φ' → H (t, x) = x) ∧
                        (∀ (g : MILROT.GG cs (m * χ.order + 2)) (t : ↑unitInterval) (x : ↥hP.Lev),
                            H (t, g • x) = g • H (t, x)) ∧
                          ∀ (x : ↥hP.Lev),
                            ∃ (h : MILROT.cjv ↑x ∈ hP.Lev),
                              ∀ (t : ↑unitInterval), ↑(H (t, ⟨MILROT.cjv ↑x, h⟩)) = MILROT.cjv ↑(H (t, x))
```

```lean
theorem Z3EvPer.even_period {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i))
  (he : Even m) {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
  (hP : Z3Per.IsPR cs χ st m R Φ') {q : B → MvPolynomial B ℂ}
  (hQ : EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) :
  Z3EvPer.EvenConcl χ hM hm2 hst hP.hol q
```

```lean
theorem MilnorFibres.PeriodExistence.even_exists {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} {m : ℕ} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (hm2 : 2 ≤ m)
  (he : Even m) {st : B → B}
  (hst :
    ∀ (i : B),
      ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
        -F16.simpleRoot (st i)) :
  ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) (hP :
    Z3Per.IsPR cs χ st m R Φ'),
    (∃ (q : B → MvPolynomial B ℂ), EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
      ∀ (q : B → MvPolynomial B ℂ),
        (EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)) →
          Z3EvPer.EvenConcl χ hM hm2 hst hP.hol q
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`Z2EVEN.even` is for each period map `Φ'` (a homeomorphism with the property `EXTENDM.IsHolForm`) and each polynomial map `q` with the properties of Proposition 6.1, with the equation of the period cone by `q` as one of them; `MilnorFibres.EvenMap.qmap_new` gives such a pair. `Z3EvPer.even_period` has the same conclusion for each period map with the clauses of Theorem 3.5 (`Z3Per.IsPR`) and each flat map `q`; there the equation of the cone is proved and not supposed. The roots have length 1 in Lean and length √2 in the paper. So `⟨q, q⟩` of Lean is one half of the printed form for the same `q`. The theorem holds for each such `q`, so also for `q` times √2; this step is by hand.

The proof of `Z3EvPer.even_period` shows that the points with `q(x)` real are in the period cone by the density of the regular points in the cone, and not by the openness of the finite map `q`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation): **The standard geometric representation of a Coxeter system**: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.
- [`FUSSPL.Fw`](#def-fusspl-fw): `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`F16.simpleRoot`](#def-f16-simpleroot): The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.
- [`CLCHART.VC`](#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc): An instance: `TopologicalSpace (CLCHART.VC cs)`.
- [`EXTENDM.IsHolForm`](#def-extendm-isholform): The clauses of `HOLM.HolFormm` for one map `Φ'` of `V_ℂ`.
- [`EVEN.IsQ`](#def-even-isq): **`Q` is the equivariant flat map of the even level `m`**.
- [`SETCMP.KC`](#def-setcmp-kc): The punctured cone `K_1 - 0` in the coordinates of the simple roots.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`EVMIL.sqQ`](#def-evmil-sqq): `∑ (α_i, α_j) q_i q_j`, the Coxeter form of the polynomial map `q`.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`MILROT.KK`](#def-milrot-kk): The period cone without 0, as an invariant set.
- [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev): The level `P = 1` with the action of `W × μ_D`.
- [`MILROT.IsGHE`](#def-milrot-isghe): `f` is a `G`-homotopy equivalence.
- [`Z2EVEN.IsRay`](#def-z2even-isray): The property of the homotopy.
- [`MILROT.cjv`](#def-milrot-cjv): Conjugation of the coordinates.
- [`CLCHART.Reg`](#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`Z3Per.IsPR`](#def-z3per-ispr): `Φ'` (the inverse of the map `Ψ` of the paper) is a period map, and near each regular point the flat coordinates of the fan are a frame of REAL flat functions.
- [`Z3EvPer.EvenConcl`](#def-z3evper-evenconcl): The conclusions of Theorem 6.2 for the map `q`: the form `⟨q, q⟩` is good and has real coefficients; it is positive on the period cone; the map of the complex into the level set is an equivariant homotopy equivalence; and the retraction along the rays exists, is unique and has the printed properties.

**5. `#print axioms`.**

```text
'Z2EVEN.even' depends on axioms: [propext, Classical.choice, Quot.sound]
'Z3EvPer.even_period' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.PeriodExistence.even_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`Z2EVEN.even`:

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

`Z3EvPer.even_period`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)
  - `Even m` (named `he`)
  - `Z3Per.IsPR cs χ st m R Φ'` (named `hP`)
  - `EVEN.IsQ cs χ m fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)` (named `hQ`)

`MilnorFibres.PeriodExistence.even_exists`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm2`)
  - `Even m` (named `he`)
  - `∀ (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) = -F16.simpleRoot (st i)` (named `hst`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms Z2EVEN.even` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.10 Theorem 6.8

**1. Informal statement** (the printed text).

> Let $r\ge1$ and $l=(\kappa^r-1)/h$.
>
> (1) All fixed points of $q^r$ are simple.
>
> (2) For each Coxeter element $c$ there is a bijection from $\{x\in\VC:q^r(x)=x\}$ to $\mathrm{Park}_c(l)$ that commutes with $W$ and carries the multiplication by $e^{2\pi\ii/(lh)}$ to the generator of the cyclic group of order $lh$.

**2. Lean names.**

- `MilnorFibres.PeriodicPoints.periodic_points_printed`, file `MilnorFibres/ShortProofs/PeriodicPointsSigns.lean`
- `MilnorFibres.PeriodicPoints.periodic_points`, file `MilnorFibres/ShortProofs/PeriodicPoints.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.PeriodicPoints.periodic_points_printed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (j : ℕ) :
  (∃ (q : B → MvPolynomial B ℂ),
      MilnorFibres.PeriodicPoints.IsPrintedMap cs χ (j + 1) q ∧
        MilnorFibres.PeriodicPoints.IsPrintedMap cs χ (j + 1) fun (i : B) ↦ -q i) ∧
    ∀ (q : B → MvPolynomial B ℂ),
      MilnorFibres.PeriodicPoints.IsPrintedMap cs χ (j + 1) q →
        ∀ (r : ℕ),
          1 ≤ r →
            (∀ (z : B → ℂ),
                (MilnorFibres.PeriodicPoints.pmap q)^[r] z = z →
                  ∀ (v : B → ℂ), (fderiv ℂ (MilnorFibres.PeriodicPoints.pmap q)^[r] z) v = v → v = 0) ∧
              Nonempty (C86.Rlz cs (Fintype.card B)) ∧
                ∀ (R : C86.Rlz cs (Fintype.card B)),
                  NCCount.IsFinIrrRefl R.G ∧
                    (∃ (c : ↥R.G), NCCount.IsCoxeterElt R.G c) ∧
                      ∃ (f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ),
                        (∀ (z : B → ℂ),
                            EVMIL.T R (MilnorFibres.PeriodicPoints.pmap q z) = EVRETRACT.val f (EVMIL.T R z)) ∧
                          (∀ (x : Fin (Fintype.card B) → ℂ),
                              EVRETRACT.val (MilnorFibres.PeriodicPoints.iter f r) x = (EVRETRACT.val f)^[r] x) ∧
                            ∀ (c : ↥R.G),
                              NCCount.IsCoxeterElt R.G c →
                                orderOf c = χ.order ∧
                                  ∃ (l : ℕ),
                                    (l + 1) * orderOf c + 1 = ((j + 1) * χ.order + 1) ^ r ∧
                                      PaperP.IsSys R.G ((l + 1) * orderOf c + 1)
                                          (MilnorFibres.PeriodicPoints.iter f r) ∧
                                        PaperP.Reduced (MilnorFibres.PeriodicPoints.iter f r) ∧
                                          PaperP.IsoR c l (MilnorFibres.PeriodicPoints.iter f r)
```

```lean
theorem MilnorFibres.PeriodicPoints.periodic_points {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (j : ℕ) :
  (∃ (q : B → MvPolynomial B ℂ),
      (∀ (i : B), (q i).IsHomogeneous ((j + 1) * χ.order + 1)) ∧
        EVEN.IsQ cs χ (j + 1 + (j + 1)) (MilnorFibres.PeriodicPoints.pmap q)) ∧
    ∀ (q : B → MvPolynomial B ℂ),
      EVEN.IsQ cs χ (j + 1 + (j + 1)) (MilnorFibres.PeriodicPoints.pmap q) →
        ∀ (r : ℕ),
          1 ≤ r →
            (∀ (z : B → ℂ),
                (MilnorFibres.PeriodicPoints.pmap q)^[r] z = z →
                  ∀ (v : B → ℂ), (fderiv ℂ (MilnorFibres.PeriodicPoints.pmap q)^[r] z) v = v → v = 0) ∧
              Nonempty (C86.Rlz cs (Fintype.card B)) ∧
                ∀ (R : C86.Rlz cs (Fintype.card B)),
                  NCCount.IsFinIrrRefl R.G ∧
                    (∃ (c : ↥R.G), NCCount.IsCoxeterElt R.G c) ∧
                      ∃ (f : Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ),
                        (∀ (z : B → ℂ),
                            EVMIL.T R (MilnorFibres.PeriodicPoints.pmap q z) = EVRETRACT.val f (EVMIL.T R z)) ∧
                          (∀ (x : Fin (Fintype.card B) → ℂ),
                              EVRETRACT.val (MilnorFibres.PeriodicPoints.iter f r) x = (EVRETRACT.val f)^[r] x) ∧
                            ∀ (c : ↥R.G),
                              NCCount.IsCoxeterElt R.G c →
                                orderOf c = χ.order ∧
                                  ∃ (l : ℕ),
                                    (l + 1) * orderOf c + 1 = ((j + 1) * χ.order + 1) ^ r ∧
                                      PaperP.IsSys R.G ((l + 1) * orderOf c + 1)
                                          (MilnorFibres.PeriodicPoints.iter f r) ∧
                                        PaperP.Reduced (MilnorFibres.PeriodicPoints.iter f r) ∧
                                          PaperP.IsoR c l (MilnorFibres.PeriodicPoints.iter f r)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`periodic_points_printed`: `IsPrintedMap cs χ k q` is the first sentence of Proposition 6.1 for the level `m = 2k`: `q` is a polynomial map with components of degree `kh + 1`, commutes with `W`, is real on `V` (it commutes with the complex conjugation), and near each regular point the flat functions of level `m` are exactly the linear combinations of its components. No clause fixes the sign or the factor of `q`. The theorem says that there is a `q` such that `q` and `-q` are such maps, and that for each such map the last two statements below hold, word for word. `real_multiple`, in the same file: each such map is a real multiple, not `0`, of the map with `EVEN.IsQ`.

`periodic_points`: `cs` is a Coxeter system of a finite group `W` with irreducible matrix `M`; `χ.order` is the order `h` of the Coxeter element; `k = j + 1`, so `m = 2k` and `kappa = (j+1) h + 1`; `pmap q` is the polynomial map with the components `q i`. `EVEN.IsQ` is the list of the properties of the map of Proposition 6.1, with one clause more (`chm`), which fixes the signs of the coordinates of `q` on the chamber. The theorem says:
* there is such a map `q` with homogeneous components of degree `kappa`;
* for each such `q` and each `r >= 1`, each `z` with `q^r(z) = z` and each `v` with `d(q^r)(z) v = v` satisfy `v = 0`;
* there are orthonormal coordinates `R` of the reflection representation, and for each such `R` the map `q^r` in these coordinates is a system of degree `(l+1) h + 1 = kappa^r` whose fixed points are all simple (`Reduced`), and `PaperP.IsoR c l`, the equivariant bijection of the paper on the Strong Parking Conjecture with `Park_c((kappa^r - 1)/h)`, holds for each Coxeter element `c`.

DIFFERENCES. `periodic_points_printed` is for each map as in Proposition 6.1, with either sign, as printed. `periodic_points` is for the maps with the sign of the construction only: `EVEN.IsQ` does not hold for both `q` and `-q` (`not_both_signs`). The parameter `(kappa^r-1)/h` is `l + 1`. No theorem is assumed.

**The blind reading of 30 December 2026.** A separate AI reader read `periodic_points_printed` and its definitions before the printed text, without the proof, and found that it says more than the print: no printed clause is missing or weaker. The extra clauses are the existence of a `q` such that `q` and `-q` both have the properties, that `h` is the order of each `c` and `(kappa^r-1)/h` is an integer, the properties of `q^r` as a system, and the definition of `Park_c` with its two actions written out. The entry of `CORRESPONDENCE.md` has the full list and the limits of this reading.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`MilnorFibres.PeriodicPoints.IsPrintedMap`](#def-milnorfibres-periodicpoints-isprintedmap): A map `q` as in the first sentence of Proposition 6.1, level `m = 2k`: a polynomial map, homogeneous of degree `kappa = kh + 1`, that commutes with `W`, is real on `V`, and whose components span the flat functions of level `2k` near each regular point. No clause fixes the sign of `q`.
- [`EVEN.IsQ`](#def-even-isq): **`Q` is the equivariant flat map of the even level `m`**.
- [`MilnorFibres.PeriodicPoints.pmap`](#def-milnorfibres-periodicpoints-pmap): The map of `ι → ℂ` with the components `f`.
- [`C86.Rlz`](#def-c86-rlz): The geometric representation as a group of isometries of a Euclidean space.
- [`NCCount.IsFinIrrRefl`](#def-nccount-isfinirrrefl): Finite irreducible real reflection group.
- [`C86.EV`](#def-c86-ev): The Euclidean space `ℝ^n`.
- [`C86.Rlz.G`](#def-c86-rlz-g): The image group.
- [`NCCount.IsCoxeterElt`](#def-nccount-iscoxeterelt): Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`.
- [`EVMIL.T`](#def-evmil-t): The coordinates of `z` in an orthonormal basis.
- [`EVRETRACT.val`](#def-evretract-val): The polynomial map `V_C → V_C` of `f`.
- [`MilnorFibres.PeriodicPoints.iter`](#def-milnorfibres-periodicpoints-iter): The polynomials of the `r`-fold composition of `f`.
- [`PaperP.IsSys`](#def-paperp-issys): A system of degree `D`: a homogeneous map `T : V → V` of degree `D` over `ℂ` that commutes with `W` and has the only zero `0`.
- [`PaperP.Reduced`](#def-paperp-reduced): reduced: each fixed point is simple, that is, `1` is not an eigenvalue of `dT(x)`.
- [`PaperP.IsoR`](#def-paperp-isor): A bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to `g`.

**5. `#print axioms`.**

```text
'MilnorFibres.PeriodicPoints.periodic_points_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.PeriodicPoints.periodic_points' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.PeriodicPoints.periodic_points_printed`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

`MilnorFibres.PeriodicPoints.periodic_points`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.PeriodicPoints.periodic_points_printed` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.11 Theorem 6.11

**1. Informal statement** (the printed text).

> Let $r\ge1$, and let $A_r=W\times\mu_{\kappa^r-1}$. Let $\Gamma_r=A_r\rtimes\langle t\rangle$, where $t$ has order $r$ and $t(w,z)t^{-1}=(w,z^\kappa)$. By $q(zwx)=z^\kappa wq(x)$ the group $\Gamma_r$ acts on $\{x\in\VC:q^r(x)=x\}$, where $(w,z)$ acts as $x\mapsto zwx$ and $t$ acts as $q$.
>
> Let $L$ be a subgroup of $\Gamma_r$. Let $e\ge1$ be the divisor of $r$ such that $t^e$ generates the image of $L$ in $\langle t\rangle$, and let $E$ be the space of the vectors of $\VC$ that all elements of $L\cap A_r$ fix. Then $L$ fixes exactly $\kappa^{e\dim E}$ points of $\{x\in\VC:q^r(x)=x\}$.

**2. Lean names.**

- `MilnorFibres.PeriodicPoints.subgroup_counts_printed`, file `MilnorFibres/ShortProofs/PeriodicCountsSigns.lean`
- `MilnorFibres.PeriodicPoints.subgroup_counts`, file `MilnorFibres/ShortProofs/FixedCounts.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem MilnorFibres.PeriodicPoints.subgroup_counts_printed {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (j : ℕ)
  {q : B → MvPolynomial B ℂ} (hq : MilnorFibres.PeriodicPoints.IsPrintedMap cs χ (j + 1) q) (r : ℕ) [NeZero r] :
  (∀ (w : W) (ζ : ↥(rootsOfUnity (((j + 1) * χ.order + 1) ^ r - 1) ℂ)) (x : MilnorFibres.PeriodicPoints.Fixed q r),
      ↑(MilnorFibres.PeriodicPoints.el w ζ • x) = ↑↑ζ • (LINEZ.gC cs w) ↑x) ∧
    (∀ (x : MilnorFibres.PeriodicPoints.Fixed q r),
        ↑(MilnorFibres.PeriodicPoints.tt cs ((j + 1) * χ.order + 1) r • x) = MilnorFibres.PeriodicPoints.pmap q ↑x) ∧
      (∀ (w : W) (ζ : ↥(rootsOfUnity (((j + 1) * χ.order + 1) ^ r - 1) ℂ)),
          MilnorFibres.PeriodicPoints.tt cs ((j + 1) * χ.order + 1) r * MilnorFibres.PeriodicPoints.el w ζ *
              (MilnorFibres.PeriodicPoints.tt cs ((j + 1) * χ.order + 1) r)⁻¹ =
            MilnorFibres.PeriodicPoints.el w (ζ ^ ((j + 1) * χ.order + 1))) ∧
        ∀ (L : Subgroup (MilnorFibres.PeriodicPoints.Big cs ((j + 1) * χ.order + 1) r)),
          (∃ (d : ℕ),
              1 ≤ d ∧
                d ∣ r ∧
                  Subgroup.map SemidirectProduct.rightHom L =
                    Subgroup.zpowers (MilnorFibres.PeriodicPoints.gen ^ d)) ∧
            ∀ (d : ℕ),
              1 ≤ d →
                d ∣ r →
                  Subgroup.map SemidirectProduct.rightHom L = Subgroup.zpowers (MilnorFibres.PeriodicPoints.gen ^ d) →
                    {x : MilnorFibres.PeriodicPoints.Fixed q r | ∀ l ∈ L, l • x = x}.ncard =
                      ((j + 1) * χ.order + 1) ^ (d * Module.finrank ℂ ↥(MilnorFibres.PeriodicPoints.fixE L))
```

```lean
theorem MilnorFibres.PeriodicPoints.subgroup_counts {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (j : ℕ)
  {q : B → MvPolynomial B ℂ} (hq : ∀ (i : B), (q i).IsHomogeneous ((j + 1) * χ.order + 1))
  (hQ : EVEN.IsQ cs χ (j + 1 + (j + 1)) (MilnorFibres.PeriodicPoints.pmap q)) (r : ℕ) [NeZero r] :
  (∀ (w : W) (ζ : ↥(rootsOfUnity (((j + 1) * χ.order + 1) ^ r - 1) ℂ)) (x : MilnorFibres.PeriodicPoints.Fixed q r),
      ↑(MilnorFibres.PeriodicPoints.el w ζ • x) = ↑↑ζ • (LINEZ.gC cs w) ↑x) ∧
    (∀ (x : MilnorFibres.PeriodicPoints.Fixed q r),
        ↑(MilnorFibres.PeriodicPoints.tt cs ((j + 1) * χ.order + 1) r • x) = MilnorFibres.PeriodicPoints.pmap q ↑x) ∧
      (∀ (w : W) (ζ : ↥(rootsOfUnity (((j + 1) * χ.order + 1) ^ r - 1) ℂ)),
          MilnorFibres.PeriodicPoints.tt cs ((j + 1) * χ.order + 1) r * MilnorFibres.PeriodicPoints.el w ζ *
              (MilnorFibres.PeriodicPoints.tt cs ((j + 1) * χ.order + 1) r)⁻¹ =
            MilnorFibres.PeriodicPoints.el w (ζ ^ ((j + 1) * χ.order + 1))) ∧
        ∀ (L : Subgroup (MilnorFibres.PeriodicPoints.Big cs ((j + 1) * χ.order + 1) r)),
          (∃ (d : ℕ),
              1 ≤ d ∧
                d ∣ r ∧
                  Subgroup.map SemidirectProduct.rightHom L =
                    Subgroup.zpowers (MilnorFibres.PeriodicPoints.gen ^ d)) ∧
            ∀ (d : ℕ),
              1 ≤ d →
                d ∣ r →
                  Subgroup.map SemidirectProduct.rightHom L = Subgroup.zpowers (MilnorFibres.PeriodicPoints.gen ^ d) →
                    {x : MilnorFibres.PeriodicPoints.Fixed q r | ∀ l ∈ L, l • x = x}.ncard =
                      ((j + 1) * χ.order + 1) ^ (d * Module.finrank ℂ ↥(MilnorFibres.PeriodicPoints.fixE L))
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`q` is a map with the properties of Proposition 6.1 (`EVEN.IsQ`) and homogeneous components of degree `kappa = (j+1) h + 1`, `r >= 1` (`NeZero r`). `Fixed q r` is the set of the solutions of `q^r(z) = z`; `A cs kappa r = W x mu_{kappa^r - 1}`; `Big cs kappa r` is the semidirect product of `A` with the cyclic group `ZMod r`, written multiplicatively; `el w ζ` and `tt` are the elements `(w, ζ)` and `t`. The theorem says for the action `bigAct`:
* `el w ζ` acts as `z ↦ ζ w z`, and `t` acts as `q`; `t (w, ζ) t^{-1} = (w, ζ^kappa)`;
* for each subgroup `L` there is a divisor `d >= 1` of `r` such that `t^d` generates the image of `L`;
* for each such `d`, the number of the points of `Fixed q r` that all elements of `L` fix is `kappa^(d dim E)`, where `E = fixE L` is the space of the vectors of `V_C` that all elements of `L ∩ A` fix.

DIFFERENCES. None in content for `subgroup_counts_printed`: it has the hypothesis `IsPrintedMap` (see Theorem 6.8), so it is for `q` with either sign, and the conclusion of `subgroup_counts` word for word. `subgroup_counts` is for the maps `q` with the sign of the construction only. If the image of `L` is trivial, then `d = r` is the only divisor with the property.

The divisor `d` of the Lean statement is the printed `e`.

**The blind reading of 30 December 2026.** The same reader found that `subgroup_counts_printed` says the same as the print. Lean also states the formulas of the action and that `e` exists, which the paper has in the text before the theorem. That such a `q` exists is in `periodic_points_printed`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`MilnorFibres.PeriodicPoints.IsPrintedMap`](#def-milnorfibres-periodicpoints-isprintedmap): A map `q` as in the first sentence of Proposition 6.1, level `m = 2k`: a polynomial map, homogeneous of degree `kappa = kh + 1`, that commutes with `W`, is real on `V`, and whose components span the flat functions of level `2k` near each regular point. No clause fixes the sign of `q`.
- [`EVEN.IsQ`](#def-even-isq): **`Q` is the equivariant flat map of the even level `m`**.
- [`MilnorFibres.PeriodicPoints.pmap`](#def-milnorfibres-periodicpoints-pmap): The map of `ι → ℂ` with the components `f`.
- [`MilnorFibres.PeriodicPoints.Fixed`](#def-milnorfibres-periodicpoints-fixed): The set of the solutions of `q^r(z) = z`.
- [`MilnorFibres.PeriodicPoints.Big`](#def-milnorfibres-periodicpoints-big): The larger group `(W × μ_N) ⋊ C_r`.
- [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a): `W × μ_N` with `N = κ^r - 1`.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`MilnorFibres.PeriodicPoints.act`](#def-milnorfibres-periodicpoints-act): The generator `t` of the cyclic group `C_r` acts on `W × μ_N` by `t (w, ζ) t⁻¹ = (w, ζ^κ)`.
- [`MilnorFibres.PeriodicPoints.bigAct`](#def-milnorfibres-periodicpoints-bigact): The action of the larger group: `(g, t^a) z = g q^a(z)`.
- [`MilnorFibres.PeriodicPoints.el`](#def-milnorfibres-periodicpoints-el): The element `(w, ζ)` of `W × μ_N` in the larger group.
- [`LINEZ.EndV`](#def-linez-endv): `End(V_ℂ)`.
- [`LINEZ.gC`](#def-linez-gc): The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).
- [`MilnorFibres.PeriodicPoints.tt`](#def-milnorfibres-periodicpoints-tt): The generator `t` in the larger group.
- [`MilnorFibres.PeriodicPoints.gen`](#def-milnorfibres-periodicpoints-gen): The generator `t` of `C_r`.
- [`MilnorFibres.PeriodicPoints.fixE`](#def-milnorfibres-periodicpoints-fixe): The fixed space `E` in `V_C` of `B_0 = L ∩ A`.

**5. `#print axioms`.**

```text
'MilnorFibres.PeriodicPoints.subgroup_counts_printed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.PeriodicPoints.subgroup_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`MilnorFibres.PeriodicPoints.subgroup_counts_printed`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `MilnorFibres.PeriodicPoints.IsPrintedMap cs χ (j + 1) q` (named `hq`)
  - `NeZero r` (instance)

`MilnorFibres.PeriodicPoints.subgroup_counts`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `∀ (i : B), (q i).IsHomogeneous ((j + 1) * χ.order + 1)` (named `hq`)
  - `EVEN.IsQ cs χ (j + 1 + (j + 1)) (MilnorFibres.PeriodicPoints.pmap q)` (named `hQ`)
  - `NeZero r` (instance)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms MilnorFibres.PeriodicPoints.subgroup_counts_printed` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.12 Theorem 6.13

**1. Informal statement** (the printed text).

> Let $r\ge1$, $m'=2(\kappa^r-1)/h$ and $D'=m'h+2=2\kappa^r$, and let $P_r(x)=\ip{q^r(x)}{q^r(x)}$.
>
> (1) $P_r$ is a good form of degree $D'$, and it has real coefficients.
>
> (2) The set $Z_r=\{x\in\VC:q^r(x)\in V,\ P_r(x)=1\}$ is a strong deformation retract of $\{P_r=1\}$ by a homotopy that commutes with $W\times\mu_{D'}$ and with complex conjugation.

**2. Lean names.**

- `ITRETRACT.iterates`, file `MilnorFibres/ShortProofs/IterateRetraction.lean`

Status: proved.

See also `MilnorFibres.IteratesJoint.iterates_joint` (entry "6.13 (after)" in `VERIFY-OTHER.md`). It is the first sentence after the theorem, `Z_r` is `W × μ_D'`-homotopy equivalent to the complex of level `m'`, and it gives also the good form and the retraction of Theorem 6.13 in the coordinates of the simple roots.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem ITRETRACT.iterates (n : ℕ) (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (c : ↥W) (hW : NCCount.IsFinIrrRefl W) :
  NCCount.IsCoxeterElt W c →
    ∀ (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) (hf : FLATMAP.Flat W (orderOf c) k f) (hd : FLATMAP.DetF W k f)
      (hr : FLATMAP.RealOn f) (r : ℕ),
      ∃ (l : ℕ) (P : MvPolynomial (Fin n) ℂ),
        l * orderOf c = (k * orderOf c + 1) ^ r - 1 ∧
          P.IsHomogeneous (2 * l * orderOf c + 2) ∧
            (∀ (x : Fin n → ℂ), (MvPolynomial.eval x) P = ∑ i : Fin n, (EVRETRACT.val f)^[r] x i ^ 2) ∧
              (∀ (x : Fin n → ℂ), (MvPolynomial.eval (star x)) P = star ((MvPolynomial.eval x) P)) ∧
                (∀ g ∈ W,
                    ∀ (x : Fin n → ℂ), (MvPolynomial.eval ((NCL.cmat g).mulVec x)) P = (MvPolynomial.eval x) P) ∧
                  (∀ (x : Fin n → ℂ),
                      (∀ (j : Fin n), (MvPolynomial.eval x) ((MvPolynomial.pderiv j) P) = 0) → x = 0) ∧
                    ∃ (H : ↑unitInterval → (Fin n → ℂ) → Fin n → ℂ),
                      (Continuous fun (p : ↑unitInterval × (Fin n → ℂ)) ↦ H p.1 p.2) ∧
                        (∀ (t : ↑unitInterval) (x : Fin n → ℂ),
                            (MvPolynomial.eval x) P = 1 → (MvPolynomial.eval (H t x)) P = 1) ∧
                          (∀ (x : Fin n → ℂ), (MvPolynomial.eval x) P = 1 → H 0 x = x) ∧
                            (∀ (x : Fin n → ℂ),
                                (MvPolynomial.eval x) P = 1 →
                                  ∀ (i : Fin n), ((EVRETRACT.val f)^[r] (H 1 x) i).im = 0) ∧
                              (∀ (x : Fin n → ℂ),
                                  (MvPolynomial.eval x) P = 1 →
                                    (∀ (i : Fin n), ((EVRETRACT.val f)^[r] x i).im = 0) →
                                      ∀ (t : ↑unitInterval), H t x = x) ∧
                                (∀ g ∈ W,
                                    ∀ (w : ℂ),
                                      w ^ (2 * l * orderOf c + 2) = 1 →
                                        ∀ (t : ↑unitInterval) (x : Fin n → ℂ),
                                          (MvPolynomial.eval x) P = 1 →
                                            H t (w • (NCL.cmat g).mulVec x) = w • (NCL.cmat g).mulVec (H t x)) ∧
                                  ∀ (t : ↑unitInterval) (x : Fin n → ℂ),
                                    (MvPolynomial.eval x) P = 1 → H t (star x) = star (H t x)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`V = R^n`, `W` is a subgroup of the linear isometries of `V` with `IsFinIrrRefl W`, `c` a Coxeter element and `h = orderOf c`. `Flat W h k f`, `DetF W k f`, `RealOn f` are the properties of `q = f` in the statement, `val f` is the map of `V_C = C^n`, and `(val f)^[r]` is its iterate. There are `l` with `l h = (k h + 1)^r - 1` and a polynomial `P` such that:
* `P` is homogeneous of degree `2 l h + 2`, `P(x)` is the sum of the squares of the coordinates of `f^r(x)`, `P(conj x) = conj P(x)`, `P` is invariant under `W`, and `0` is the only point where all partial derivatives of `P` vanish;
* there is a continuous `H : [0,1] x V_C -> V_C` that maps `{P = 1}` to itself for each `t`, with `H_0 = id` on `{P = 1}`, `f^r(H_1(x))` real, `H_t(x) = x` if `f^r(x)` is real, and that commutes on `{P = 1}` with `x -> w g x` (`g` in `W`, `w^{2lh+2} = 1`) and with complex conjugation.

DIFFERENCES. None in content. The existence of `q` is not part of this statement; it is Proposition 6.1.

The sentence after the theorem, that `Z_r` is `W × μ_D'`-homotopy equivalent to the complex of the level `m'`, is not a part of the Lean statement; see the next entry.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`NCL.EV`](#def-ncl-ev): The Euclidean space `ℝ^n`.
- [`NCCount.IsFinIrrRefl`](#def-nccount-isfinirrrefl): Finite irreducible real reflection group.
- [`NCCount.IsCoxeterElt`](#def-nccount-iscoxeterelt): Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`.
- [`FLATMAP.Flat`](#def-flatmap-flat): The polynomial map `f` is homogeneous of degree `kh + 1` and commutes with `W`, and for each reflection of `W`, in a vector `b`, the power `b^(2k+1)` of the linear form of `b` divides the pairing of `b` with `f`.
- [`FLATMAP.DetF`](#def-flatmap-detf): The Jacobian determinant of `f` is a nonzero constant times the product of the `2k`-th powers of the linear forms of the reflections.
- [`FLATMAP.RealOn`](#def-flatmap-realon): `f` is real on `V`.
- [`EVRETRACT.val`](#def-evretract-val): The polynomial map `V_C → V_C` of `f`.
- [`NCL.cmat`](#def-ncl-cmat): Complexified matrix.

**5. `#print axioms`.**

```text
'ITRETRACT.iterates' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`ITRETRACT.iterates`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `NCCount.IsFinIrrRefl W` (named `hW`)
  - `NCCount.IsCoxeterElt W c`
  - `FLATMAP.Flat W (orderOf c) k f` (named `hf`)
  - `FLATMAP.DetF W k f` (named `hd`)
  - `FLATMAP.RealOn f` (named `hr`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms ITRETRACT.iterates` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.13 Theorem 7.1

**1. Informal statement** (the printed text).

> Let $W$ be a finite irreducible reflection group with a two-colouring, and let $m\ge3$ be odd. Then $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R$ or as $R^{-1}$, is $G$-homotopy equivalent to $\{f=1\}$ for each good form $f$.

**2. Lean names.**

- `PLZ1M.main_thm`, file `Library/MilnorSteps/MainLevels.lean`
- `PLUF.odd_level`, file `Library/MilnorSteps/OddLevels.lean`
- `MilnorFibres.OddUniform.odd_uniform`, file `MilnorFibres/ShortProofs/OddUniform.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem PLZ1M.main_thm : PLZ1M.UNIT_MAIN

def PLZ1M.UNIT_MAIN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
          ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
            ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
              MILROT.CpfEquiv χ m a h.inv ↥hQ.Lev
```

```lean
theorem PLUF.odd_level {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [DistribMulAction (Fr1G3.GD χ m) E] [N3RATL.UA (Fr1G3.GD χ m) E]
  (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) [N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)]
  {L : ROTHOM.VC B ≃ₗ[ℂ] E} (hA : Fr1G3.IsFull A) (hI : F16.IsIrreducible M) (hm : 3 ≤ m) (ho : Odd m)
  (hL : Fr1G3.IsVC L) {f : E → ℂ} [N3RATL.Iv (Fr1G3.GD χ m) f] (hf : N3RATL.PolF (m * χ.order + 2) f)
  (nd : ∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0) : N3REC.GEquiv (Fr1G3.GD χ m) (HXP3T95HT.R (Fr1G3.KA A)) (N3RATL.Lv f)
```

```lean
theorem MilnorFibres.OddUniform.odd_uniform {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W]
  [Finite W] (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 3 ≤ m)
  (ho : Odd m) :
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ (s : Bool), ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)), MILROT.IsRot χ m s a) ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool)
        (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
        MILROT.CpfEquiv χ m a h.inv ↥hQ.Lev
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`PLZ1M.main_thm` is for each `m ≥ 2` and both actions, by `R` and by `R⁻¹`; it says also that a good form exists. It contains the printed theorem. Its proof for odd `m` is another one than the print: it goes by the types of `W`. `PLUF.odd_level` is proved along the printed proof, without the list of types; it is for odd `m ≥ 3` and the action by `R`. The case `R⁻¹` follows for the form `x ↦ conj f(conj x)`, as in the text. The complex is the library model: its vertices are the coloured almost positive roots.

`OddUniform.odd_uniform`: Theorem 7.1 for both signs of the rotation, by a proof that does not go by the types of `W`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`PLZ1M.UNIT_MAIN`](#def-plz1m-unit-main): The proposition that `PLZ1M.main_thm` proves.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev): The level `P = 1` with the action of `W × μ_D`.
- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`MILROT.IsRot`](#def-milrot-isrot): `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`).
- [`MILROT.CpfEquiv`](#def-milrot-cpfequiv): The complex `CPF^(m)(W)` with the action `a` is `G`-homotopy equivalent to `Y`.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`MILROT.VT`](#def-milrot-vt): The vertices of `CPF^(m)(W)`.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`Fr1G3.GD`](#def-fr1g3-gd): The group `W × μ_D`, the second factor written as `ℤ/D`.
- [`Fr1G3.dg`](#def-fr1g3-dg): `D = m h + 2`.
- [`N3RATL.UA`](#def-n3ratl-ua): A unitary action.
- [`N3Cor.Vx`](#def-n3cor-vx): The vertices of the full complex `Σ = CPF^(m)(W)`.
- [`N3REC.GInv`](#def-n3rec-ginv): `G` acts on the family `L`.
- [`Fr1G3.VA`](#def-fr1g3-va): The vertices with the action.
- [`Fr1G3.instDecidableEqVA`](#def-fr1g3-instdecidableeqva): An instance: `DecidableEq (Fr1G3.VA A)`.
- [`Fr1G3.instMulActionGDVA`](#def-fr1g3-instmulactiongdva): An instance: `MulAction (Fr1G3.GD χ m) (Fr1G3.VA A)`.
- [`Fr1G3.KA`](#def-fr1g3-ka): The complex `CPF^(m)(W)` on these vertices.
- [`ROTHOM.VC`](#def-rothom-vc): The complex space `V_ℂ = ℂ ⊗ V`.
- [`Fr1G3.IsFull`](#def-fr1g3-isfull): `A` is the action of `W × ℤ/D` on the vertices of `CPF^(m)(W)`: `(w, k)` acts as `R^k w`.
- [`Fr1G3.IsVC`](#def-fr1g3-isvc): **`E` is the space `V_ℂ` of the reflection representation**: `L : V_ℂ → E` is an isomorphism, `W` acts on `E` as on `V_ℂ`, and `(1, k)` acts as the scalar `exp(-2πi k/D)`.
- [`N3RATL.Iv`](#def-n3ratl-iv): An invariant function.
- [`N3RATL.PolF`](#def-n3ratl-polf): A polynomial form of degree `D`.
- [`N3REC.GEquiv`](#def-n3rec-gequiv): **`G`-homotopy equivalence** of two spaces with an action of `G`.
- [`HXP3T95HT.R`](#def-hxp3t95ht-r): The realization in coordinates.
- [`N3RATL.Lv`](#def-n3ratl-lv): The level `f = 1`.
- [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord): The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1.
- [`N3RATL.instTopologicalSpaceLv`](#def-n3ratl-insttopologicalspacelv): An instance: `TopologicalSpace (N3RATL.Lv f)`.
- [`N3REC.ractR`](#def-n3rec-ractr): An instance: `MulAction G (HXP3T95HT.R L)`.
- [`Fr1G3.instFintypeVA`](#def-fr1g3-instfintypeva): An instance: `Fintype (Fr1G3.VA A)`.
- [`N3RATL.lvAct`](#def-n3ratl-lvact): An instance: `MulAction G (N3RATL.Lv f)`.

**5. `#print axioms`.**

```text
'PLZ1M.main_thm' depends on axioms: [propext, Classical.choice, Quot.sound]
'PLUF.odd_level' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.OddUniform.odd_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`PLZ1M.main_thm`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `2 ≤ m`

`PLUF.odd_level`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `FiniteDimensional ℂ E` (instance)
  - `N3RATL.UA (Fr1G3.GD χ m) E` (instance)
  - `N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)` (instance)
  - `Fr1G3.IsFull A` (named `hA`)
  - `F16.IsIrreducible M` (named `hI`)
  - `3 ≤ m` (named `hm`)
  - `Odd m` (named `ho`)
  - `Fr1G3.IsVC L` (named `hL`)
  - `N3RATL.Iv (Fr1G3.GD χ m) f` (instance)
  - `N3RATL.PolF (m * χ.order + 2) f` (named `hf`)
  - `∀ (x : E), x ≠ 0 → fderiv ℂ f x ≠ 0` (named `nd`)

`MilnorFibres.OddUniform.odd_uniform`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `3 ≤ m` (named `hm`)
  - `Odd m` (named `ho`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms PLZ1M.main_thm` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.14 Theorem 8.1

**1. Informal statement** (the printed text).

> Let $m\ge1$ be odd, and let $W$ be of type $A_n$ $(n\geq1)$, $B_n$ $(n\ge2)$, $D_n$ $(n\ge4)$, $H_3$ or $I_2(k)$ $(k\ge3)$, with any two-colouring. There is a homogeneous $W$-invariant polynomial $P_0$ of degree $mh+2$ with $\Re P_0(x)>0$ for all $x\in\Sig(W)\setminus\{0\}$.

**2. Lean names.**

- `K1.LevelOneForms.form_ex`, file `MilnorFibres/ShortProofs/LevelOneTypes.lean`
- `PLZ1S.oddpos_sig`, file `Library/MilnorSteps/OddPositiveSigma.lean`
- `MilnorFibres.PeriodExistence.oddpos_exists`, file `MilnorFibres/ShortProofs/PeriodExistence.lean`

Status: proved. Note: the last one is for odd m >= 3, the other two are for every odd m >= 1.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem K1.LevelOneForms.form_ex {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} [Nonempty B] (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm : Odd m)
  (hT : PLZ1S.OddType B (THMRED.gramOf M)) {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)} (hR : Z3Flat.IsRl cs χ m R) :
  ∃ (P : MvPolynomial B ℂ),
    P.IsHomogeneous (m * χ.order + 2) ∧
      (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P) ∧
        ∀ x ∈ Z3Flat.Sig cs χ m R, x ≠ 0 → 0 < ((MvPolynomial.eval x) P).re
```

```lean
theorem PLZ1S.oddpos_sig : PLZ1S.UNIT_ODDSIG

def PLZ1S.UNIT_ODDSIG : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] [Nonempty B] (M : CoxeterMatrix B) [inst_3 : Group W]
  [inst_4 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      Odd m →
        ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
          Z3Flat.IsRl cs χ m R →
            ∀ (E : Type) [inst_5 : NormedAddCommGroup E] [inst_6 : InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
              (Φ : Set E) (a : B → E),
              SETCMP.IsGram M a →
                FOLDU.IsRootSystem Φ →
                  FOLDU.IsSimpleSystem Φ a →
                    FOLDU.Irred (FOLDU.reflGroup Φ) →
                      (PLZ1S.OddType B fun (i j : B) ↦ inner ℝ (a i) (a j)) →
                        ∃ (P : E × E → ℂ),
                          THMRED.IsForm ⊤ (m * χ.order + 2) P ∧
                            (∀ g ∈ FOLDU.reflGroup Φ, ∀ (z : E × E), P (g z.1, g z.2) = P z) ∧
                              ∀ x ∈ Z3Flat.Sig cs χ m R, x ≠ 0 → 0 < (P ((SETCMP.TC a) x)).re
```

```lean
theorem MilnorFibres.PeriodExistence.oddpos_exists {B W : Type} [Fintype B] [DecidableEq B] [Nonempty B] {M : CoxeterMatrix B}
  [Group W] [Finite W] {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ}
  (hm3 : 3 ≤ m) (hm : Odd m) :
  ∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
    Z3Flat.IsRl cs χ m R ∧
      (∀ (R' : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)), Z3Flat.IsRl cs χ m R' → R' = R) ∧
        ∀ (E : Type) [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
          (Φ : Set E) (a : B → E),
          SETCMP.IsGram M a →
            FOLDU.IsRootSystem Φ →
              FOLDU.IsSimpleSystem Φ a →
                FOLDU.Irred (FOLDU.reflGroup Φ) →
                  (PLZ1S.OddType B fun (i j : B) ↦ inner ℝ (a i) (a j)) →
                    ∃ (P : E × E → ℂ),
                      THMRED.IsForm ⊤ (m * χ.order + 2) P ∧
                        (∀ g ∈ FOLDU.reflGroup Φ, ∀ (z : E × E), P (g z.1, g z.2) = P z) ∧
                          ∀ x ∈ Z3Flat.Sig cs χ m R, x ≠ 0 → 0 < (P ((SETCMP.TC a) x)).re
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

The types are given by their Gram matrices, with the nodes numbered in the standard way. `m = 1` is allowed. `Σ(W)` is the set of Definition 3.3, with limits on a sector.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`PLZ1S.OddType`](#def-plz1s-oddtype): The Gram matrices of the types in thm:oddpos.
- [`THMRED.gramOf`](#def-thmred-gramof): The Gram matrix of the simple roots for a Coxeter matrix: `-2 cos (π / m_ij)`.
- [`CLCHART.VC`](#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`CLCHART.Reg`](#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`Z3Flat.IsRl`](#def-z3flat-isrl): `R` IS THE REAL STRUCTURE `𝒮_ℝ`: `R e` is the set of the germs at the regular point `e` of the real flat functions.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`LINEZ.EndV`](#def-linez-endv): `End(V_ℂ)`.
- [`LINEZ.gC`](#def-linez-gc): The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).
- [`Z3Flat.Sig`](#def-z3flat-sig): **def:Sig**: the points `x` such that for one sector at `x` all real flat functions on this sector have a real limit at `x`.
- [`PLZ1S.UNIT_ODDSIG`](#def-plz1s-unit-oddsig): The statement of thm:oddpos with the set of the print.
- [`SETCMP.TC`](#def-setcmp-tc): The point of `E × E` (that is `x + i y`) with the complex coordinates `z` in the simple roots `a_i`.
- [`THMRED.IsForm`](#def-thmred-isform): `f` is a form of degree `D` on `V_ℂ` with coefficients in `S`: a homogeneous polynomial of degree `D`, with coefficients in `S`, in finitely many linear forms `z ↦ b(z)`, `b` in the real space `V`.
- [`FOLDU.IsRootSystem`](#def-foldu-isrootsystem): A finite root system with one pair of roots `±b`, `⟪b, b⟫ = 2`, for each mirror.
- [`SETCMP.IsGram`](#def-setcmp-isgram): The simple roots `a_i` of the root system have the Gram matrix `-2 cos(π / M_ij)` of `W`.
- [`FOLDU.Irred`](#def-foldu-irred): The group `G` acts irreducibly on `E`, and `E` is not zero.
- [`FOLDU.IsSimpleSystem`](#def-foldu-issimplesystem): `a` is a system of simple roots of `Φ`: independent roots, and each root is a linear combination of them with all coefficients `≥ 0` or all coefficients `≤ 0`.
- [`FOLDU.reflGroup`](#def-foldu-reflgroup): The reflection group of `Φ`: the group generated by the reflections in the roots.

**5. `#print axioms`.**

```text
'K1.LevelOneForms.form_ex' depends on axioms: [propext, Classical.choice, Quot.sound]
'PLZ1S.oddpos_sig' depends on axioms: [propext, Classical.choice, Quot.sound]
'MilnorFibres.PeriodExistence.oddpos_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`K1.LevelOneForms.form_ex`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `Nonempty B` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `Odd m` (named `hm`)
  - `PLZ1S.OddType B (THMRED.gramOf M)` (named `hT`)
  - `Z3Flat.IsRl cs χ m R` (named `hR`)

`PLZ1S.oddpos_sig`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Nonempty B` (instance)
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `Odd m`
  - `Z3Flat.IsRl cs χ m R`
  - `FiniteDimensional ℝ E` (instance)
  - `SETCMP.IsGram M a`
  - `FOLDU.IsRootSystem Φ`
  - `FOLDU.IsSimpleSystem Φ a`
  - `FOLDU.Irred (FOLDU.reflGroup Φ)`
  - `PLZ1S.OddType B fun (i j : B) ↦ inner ℝ (a i) (a j)`

`MilnorFibres.PeriodExistence.oddpos_exists`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Nonempty B` (instance)
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `3 ≤ m` (named `hm3`)
  - `Odd m` (named `hm`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms K1.LevelOneForms.form_ex` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.15 Corollary 8.2

**1. Informal statement** (the printed text).

> Let $m\ge1$ be odd, let $W$ be as in Theorem 8.1, let $Q$ be a good form, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then $\{Q=1\}$ contains a closed $W\times\mu_D$-stable subset that is $W\times\mu_D$-homeomorphic to $|\CPF^{(m)}(W)|$ and is a strong deformation retract of $\{Q=1\}$ by a homotopy that commutes with $W\times\mu_D$.

**2. Lean names.**

- `PLF5.unit_sdrodd`, file `Library/MilnorSteps/OddRetraction.lean`
- `LV1.RetractLevelOne.retract_families`, file `MilnorFibres/ShortProofs/RetractAllLevels.lean`

Status: proved. Note: LV1.RetractLevelOne.retract_families is for every odd m >= 1, the other one is for odd m >= 3.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem PLF5.unit_sdrodd : PLF5.UNIT_SDRODD

def PLF5.UNIT_SDRODD : Prop :=
∀ (m : ℕ),
  Odd m →
    3 ≤ m →
      (∀ (n : ℕ),
          1 ≤ n →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
              (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
        (∀ (n : ℕ),
            2 ≤ n →
              ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
                (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
          (∀ (n : ℕ),
              4 ≤ n →
                ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
                  (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
            (∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)
                (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
              ∀ (s : ℕ),
                1 ≤ s →
                  ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W)
                    (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m
```

```lean
theorem LV1.RetractLevelOne.retract_families (m : ℕ) :
  Odd m →
    (∀ (n : ℕ),
        1 ≤ n →
          ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
            (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
      (∀ (n : ℕ),
          2 ≤ n →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
              (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
        (∀ (n : ℕ),
            4 ≤ n →
              ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
                (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
          (∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)
              (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
            ∀ (s : ℕ),
              1 ≤ s →
                ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W)
                  (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

The theorem is for odd `m ≥ 3` and the types of Theorem 8.1. It says also that a good form and both actions of the rotation exist. The complex is the library model: its vertices are the coloured almost positive roots.

All odd `m`, `m = 1` included, is covered by `LV1.RetractLevelOne.retract_families`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`PLF5.UNIT_SDRODD`](#def-plf5-unit-sdrodd): The proposition that `PLF5.unit_sdrodd` proves.
- [`PLF5.SdrAt`](#def-plf5-sdrat): The statement for one group, one colouring and one level: good forms exist, both rotation actions exist, and for EACH good form `Q` and each of the two signs the fibre `{Q = 1}` contains a `W × μ_D`-equivariant copy of the complex as a closed strong equivariant deformation retract.
- [`TYPED.coxD`](#def-typed-coxd): The Coxeter matrix of `D_n` (Mathlib's `CoxeterMatrix.D` at this pin is a different matrix).
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.

**5. `#print axioms`.**

```text
'PLF5.unit_sdrodd' depends on axioms: [propext, Classical.choice, Quot.sound]
'LV1.RetractLevelOne.retract_families' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`PLF5.unit_sdrodd`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Odd m`
  - `3 ≤ m`

`LV1.RetractLevelOne.retract_families`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Odd m`

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms PLF5.unit_sdrodd` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.16 Theorem 9.5

**1. Informal statement** (the printed text).

> Let $W$ be of type $A_n$ $(n\geq1)$, $B_n$ $(n\ge2)$, $D_n$ $(n\ge4)$, $H_3$ or $I_2(k)$ $(k\ge3)$, with any two-colouring. Let $Q$ be a good form of degree $h+2$, and let $e^{2\pi\ii/(h+2)}$ act on $\CPF^{(1)}(W)$ as $R$ or as $R^{-1}$. Then $|\CPF^{(1)}(W)|$ and $\{Q=1\}$ are $W\times\mu_{h+2}$-homotopy equivalent.

**2. Lean names.**

- `K1.LevelOneForms.level_one_types`, file `MilnorFibres/ShortProofs/LevelOneTypes.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem K1.LevelOneForms.level_one_types {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  {cs : CoxeterSystem M W} (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs)
  (hT : PLZ1S.OddType B (THMRED.gramOf M)) :
  (∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
      Z3Flat.IsRl cs χ 1 R ∧
        (∀ (R' : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)), Z3Flat.IsRl cs χ 1 R' → R' = R) ∧
          ∃ (P : MvPolynomial B ℂ),
            P.IsHomogeneous (1 * χ.order + 2) ∧
              (∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P) ∧
                ∀ x ∈ Z3Flat.Sig cs χ 1 R, x ≠ 0 → 0 < ((MvPolynomial.eval x) P).re) ∧
    MilnorFibres.LevelOneFree.Main χ
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

The Lean statement says more than the print in its first clause: the real structure of level one exists and is unique (the unique real flat functions), and there is an invariant form of degree `h + 2` with positive real part on `Σ(W)` without `0` (Theorem 8.1 at `m = 1`). The second clause, `MilnorFibres.LevelOneFree.Main χ`, is the printed theorem; the types enter through `PLZ1S.OddType`, that is, by their Gram matrices on the node set `Fin n` with the standard numbering.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`PLZ1S.OddType`](#def-plz1s-oddtype): The Gram matrices of the types in thm:oddpos.
- [`THMRED.gramOf`](#def-thmred-gramof): The Gram matrix of the simple roots for a Coxeter matrix: `-2 cos (π / m_ij)`.
- [`CLCHART.VC`](#def-clchart-vc): `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.
- [`CLCHART.Reg`](#def-clchart-reg): The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.
- [`Z3Flat.IsRl`](#def-z3flat-isrl): `R` IS THE REAL STRUCTURE `𝒮_ℝ`: `R e` is the set of the germs at the regular point `e` of the real flat functions.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`LINEZ.EndV`](#def-linez-endv): `End(V_ℂ)`.
- [`LINEZ.gC`](#def-linez-gc): The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).
- [`Z3Flat.Sig`](#def-z3flat-sig): **def:Sig**: the points `x` such that for one sector at `x` all real flat functions on this sector have a real limit at `x`.
- [`MilnorFibres.LevelOneFree.Main`](#def-milnorfibres-levelonefree-main): The conclusion of Theorem 1.1 at the level one.

**5. `#print axioms`.**

```text
'K1.LevelOneForms.level_one_types' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`K1.LevelOneForms.level_one_types`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `PLZ1S.OddType B (THMRED.gramOf M)` (named `hT`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms K1.LevelOneForms.level_one_types` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.17 Theorem 10.1

**1. Informal statement** (the printed text).

> Let $m\ge1$, $D=mh+2$ and $G=W\times\mu_D$. Let $d\ge4$, and suppose that $d\ge n+3$, or that $-1\notin W$ and $d\ge2n$. For each number $N$ there are a $d$-polytope $P$ with more than $N$ vertices and an isomorphism $s\colon G\to\Aut(P)$ with the following properties.
> \begin{enumerate}
> \item For each good form $Q$ of degree $D$ there is a homeomorphism $\Theta\colon\M(P)\to\{Q=1\}$ with $\Theta(s(g)c)=g\,\Theta(c)$ for all $g\in G$ and $c\in\M(P)$. It induces a homeomorphism $\M_0(P)\to\{Q=1\}/G$.
> \item Let $m\ge2$, let $G$ act on $\M(P)$ through $s$, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then $\M(P)$ and $|\CPF^{(m)}(W)|$ are $G$-homotopy equivalent.
> \end{enumerate}

**2. Lean names.**

- `CONN.main`, file `Library/MilnorLevels/ShapeFibres.lean`
- `CONN.all_levels`, file `Library/MilnorLevels/KeptFacets.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem CONN.main (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) :
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        ∀ (d : ℕ),
          4 ≤ d →
            CONN.DimOK cs d →
              ∀ (N : ℕ),
                ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s :
                  MILROT.GG cs (m * χ.order + 2) ≃* ↥(PT4.Grp.combAut v)),
                  N < Fintype.card V ∧
                    PU6.IsPolytope v ∧
                      (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
                        (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q),
                            ∃ (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev) (Θ₀ :
                              PT4.G.Cls0 v ≃ₜ PT4.Cor.Orb (MILROT.GG cs (m * χ.order + 2)) ↥hQ.Lev),
                              (∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
                                ∀ (w : PT4.G.Real v),
                                  Θ₀ (PT4.G.cl0 w) =
                                    Quot.mk
                                      (fun (y y' : ↥hQ.Lev) ↦ ∃ (g : MILROT.GG cs (m * χ.order + 2)), g • y = y')
                                      (Θ (PT4.G.cl w))) ∧
                          ∀ (b : Bool),
                            ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h :
                              MILROT.IsRot χ m b a), MILROT.CpfEquiv χ m a h.inv (PT4.G.Cls v)
```

```lean
theorem CONN.all_levels (B W : Type) [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) {d : ℕ}
  (hd : 4 ≤ d) (hdim : CONN.DimOK cs d) (N : ℕ) :
  ∃ (V : Type) (x : Fintype V) (v : V → Fin d → ℝ) (s : MILROT.GG cs (m * χ.order + 2) ≃* ↥(PT4.Grp.combAut v)),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q),
          ∃ (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev) (Θ₀ : PT4.G.Cls0 v ≃ₜ PT4.Cor.Orb (MILROT.GG cs (m * χ.order + 2)) ↥hQ.Lev),
            (∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
              ∀ (w : PT4.G.Real v),
                Θ₀ (PT4.G.cl0 w) =
                  Quot.mk (fun (y y' : ↥hQ.Lev) ↦ ∃ (g : MILROT.GG cs (m * χ.order + 2)), g • y = y') (Θ (PT4.G.cl w))
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`main`: `cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `DimOK cs d` is the hypothesis on `d`: `d ≥ n + 3`, or `-1 ∉ W` and `d ≥ 2n`.
`CONN.main` is both parts for `m ≥ 2`; `CONN.all_levels` (`KeptFacets.lean`) is part (1) for each `m ≥ 1`. The polytope and `s` are chosen before the form `Q`. `Θ₀` is the map that `Θ` induces on the quotients. `MILROT.CpfEquiv χ m a _ Y`: the realization of the complex with the action `a` and `Y` are `W × μ_D`-homotopy equivalent. `IsRot χ m b a`: `W` acts as in the paper and `e^{2πi/D}` as the rotation or as its inverse, for the two values of `b`. The Lean theorem also says that a good form exists. No published theorem is a hypothesis. Part (2) uses Theorem 1.1, whose proof goes by the types of `W` for odd `m`.

`all_levels`: As in `ShapeFibres.lean`, for each `m ≥ 1`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`CONN.DimOK`](#def-conn-dimok): The hypothesis on the dimension: d ≥ n + 3, or -1 is not in W and d ≥ 2n.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`PT4.Grp.combAut`](#def-pt4-grp-combaut): All automorphisms of the face lattice, as permutations of the vertices.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`PT4.G.Cls`](#def-pt4-g-cls): M(v): the space of the projective classes with names, with the quotient topology.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev): The level `P = 1` with the action of `W × μ_D`.
- [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls): An instance: `TopologicalSpace (PT4.G.Cls v)`.
- [`PT4.G.Cls0`](#def-pt4-g-cls0): M'(v): the classes with the names forgotten.
- [`PT4.Cor.Orb`](#def-pt4-cor-orb): S/G: the space of the orbits, with the quotient topology.
- [`PT4.G.instTopologicalSpaceCls0`](#def-pt4-g-insttopologicalspacecls0): An instance: `TopologicalSpace (PT4.G.Cls0 v)`.
- [`PL.N1.clsAct`](#def-pl-n1-clsact): The action of Aut(P) on the classes: (σ w)_(σ a) = w_a.
- [`PT4.G.Real`](#def-pt4-g-real): The realizations, with the names V, of the type of v.
- [`PT4.G.cl0`](#def-pt4-g-cl0): The class without names.
- [`PT4.G.cl`](#def-pt4-g-cl): The class of a realization.
- [`MILROT.VT`](#def-milrot-vt): The vertices of `CPF^(m)(W)`.
- [`MILROT.IsRot`](#def-milrot-isrot): `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`).
- [`MILROT.CpfEquiv`](#def-milrot-cpfequiv): The complex `CPF^(m)(W)` with the action `a` is `G`-homotopy equivalent to `Y`.
- [`CONN.viaS`](#def-conn-vias): W × μ_(mh+2) acts on the space of the realizations through s.

**5. `#print axioms`.**

```text
'CONN.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'CONN.all_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`CONN.main`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M`
  - `2 ≤ m`
  - `4 ≤ d`
  - `CONN.DimOK cs d`

`CONN.all_levels`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `1 ≤ m` (named `hm`)
  - `4 ≤ d` (named `hd`)
  - `CONN.DimOK cs d` (named `hdim`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms CONN.main` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.18 Theorem 10.2

**1. Informal statement** (the printed text).

> Let $P$ be a polytope of dimension $d_0\ge4$ such that $G=\Aut(P)$ is isomorphic to a subgroup of $O(d_0)$. Let $\mathcal H$ be the set of the subgroups $H\ne1$ of $G$ with $\M(P)^H\ne\emptyset$, and let $N$ be a number. For $H\in\mathcal H$ let $\ell(H)$ be the largest length $s$ of a chain $1=H_0\subsetneq H_1\subsetneq\dots\subsetneq H_s=H$ of subgroups. For all $H\in\mathcal H$ there are polytopes $P_H$ of dimension $d_0+\ell(H)\le d_0+\lfloor\log_2|H|\rfloor$ with more than $N$ vertices, isomorphisms $s_H\colon N_G(H)\to\Aut(P_H)$ and closed embeddings $\rho_H\colon\M(P_H)\to\M(P)$ with the image $\M(P)^H$, such that the following holds.
>
> (1) $\rho_H(s_H(u)c)=u\,\rho_H(c)$ for $u\in N_G(H)$ and $c\in\M(P_H)$.
>
> (2) For each $g\in G$ the polytope $P_H$ has a marked face of the type of $P$ with the restriction map $c\mapsto g^{-1}\rho_H(c)$.
>
> (3) For each $K\in\mathcal H$ and each $g\in G$ such that $gKg^{-1}$ is a proper subgroup of $H$, the polytope $P_H$ has a marked face of the type of $P_K$ whose restriction map $r$ satisfies $\rho_K(r(c))=g^{-1}\rho_H(c)$.
>
> (4) The vertex lists of all these marked faces of $P_H$ are pairwise disjoint, and $s_H(u)$ carries the marked face that belongs to $g$ in (2) or to $(K,g)$ in (3) to the one that belongs to $ug$ or to $(K,ug)$.

**2. Lean names.**

- `CONN.subgroup_diagram`, file `Library/MilnorLevels/KeptFacets.lean`
- `CONN.nodes`, file `Library/MilnorLevels/FixedSetDiagram.lean`
- `CONN.Small.marked_small`, file `MilnorFibres/ShortProofs/SmallDimensions.lean`
- `CONN.Small.Family.marked_three`, file `MilnorFibres/ShortProofs/ChainsInFamily.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem CONN.subgroup_diagram {I : Type} [Finite I] {r : ℕ} {q : I → Fin r → ℝ} (hr : 3 ≤ r) (hq : PU6.IsPolytope q)
  (h : ∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed r ≃ₗᵢ[ℝ] PT4.Abs.Ed r), Function.Injective ⇑ρ) (N : ℕ) :
  ∃ (x : (K : CONN.Sb q) → CONN.Nod N K),
    ∀ (K : CONN.Sb q), Nonempty (CONN.Fcs N K (fun (H : CONN.Sb q) (x_1 : Nat.card ↥↑H < Nat.card ↥↑K) ↦ x H) (x K))
```

```lean
theorem CONN.nodes {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (N : ℕ) [Finite I] (hr : 3 ≤ r) (hq : PU6.IsPolytope q)
  (emb :
    ∀ (d : ℕ),
      r < d →
        ∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d),
          Function.Injective ⇑ρ ∧ ∀ (g : ↥(PT4.Grp.combAut q)), ¬PT4.Syd.IsMirror (ρ g)) :
  ∃ (x : (K : CONN.Sb q) → CONN.Nod N K),
    ∀ (K : CONN.Sb q), Nonempty (CONN.Fcs N K (fun (H : CONN.Sb q) (x_1 : Nat.card ↥↑H < Nat.card ↥↑K) ↦ x H) (x K))
```

```lean
theorem CONN.Small.marked_small {I : Type} {r : ℕ} {q : I → Fin r → ℝ} [Finite I] (hr : 4 ≤ r) (hq : PU6.IsPolytope q)
  (h : ∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed r ≃ₗᵢ[ℝ] PT4.Abs.Ed r), Function.Injective ⇑ρ) (N : ℕ) :
  (∃ (x :
      (K : CONN.Small.Q fun (x : CONN.Sb q) ↦ True) → CONN.Small.Nod N (fun (K : CONN.Sb q) ↦ CONN.Small.len ↑K) ↑K),
      ∀ (K : CONN.Small.Q fun (x : CONN.Sb q) ↦ True),
        Nonempty
          (CONN.Small.Fcs N (fun (K : CONN.Sb q) ↦ CONN.Small.len ↑K) K
            (fun (H : CONN.Small.Q fun (x : CONN.Sb q) ↦ True) (x_1 : Nat.card ↥↑↑H < Nat.card ↥↑↑K) ↦ x H) (x K))) ∧
    ∀ (K : CONN.Sb q), 1 ≤ CONN.Small.len ↑K ∧ r + CONN.Small.len ↑K ≤ r + Nat.log 2 (Nat.card ↥↑K)
```

```lean
theorem CONN.Small.Family.marked_three {I : Type} {r : ℕ} {q : I → Fin r → ℝ} [Finite I] (hr : 3 ≤ r) (hq : PU6.IsPolytope q)
  (h : ∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed r ≃ₗᵢ[ℝ] PT4.Abs.Ed r), Function.Injective ⇑ρ) (N : ℕ) :
  (∃ (x :
      (K : CONN.Small.Q fun (x : CONN.Sb q) ↦ True) → CONN.Small.Nod N (fun (K : CONN.Sb q) ↦ CONN.Small.len ↑K) ↑K),
      ∀ (K : CONN.Small.Q fun (x : CONN.Sb q) ↦ True),
        Nonempty
          (CONN.Small.Fcs N (fun (K : CONN.Sb q) ↦ CONN.Small.len ↑K) K
            (fun (H : CONN.Small.Q fun (x : CONN.Sb q) ↦ True) (x_1 : Nat.card ↥↑↑H < Nat.card ↥↑↑K) ↦ x H) (x K))) ∧
    ∀ (K : CONN.Sb q), 1 ≤ CONN.Small.len ↑K ∧ r + CONN.Small.len ↑K ≤ r + Nat.log 2 (Nat.card ↥↑K)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`subgroup_diagram`: The hypothesis is the printed one: `Aut(P)` is isomorphic to a subgroup of `O(r)`, `r = d_0`; `r ≥ 3` is enough. The conclusion is that of `CONN.nodes` and is explained in `FixedSetDiagram.lean`.

`nodes`: `q` is the polytope `P`, `r = d_0` its dimension; here `r ≥ 3` is enough. `Sb q` is the set of the subgroups `K ≠ 1` of `Aut(P)` that fix a class. `Nod N K` is a polytope `P_K` of dimension `r + |K| - 1` with more than `N` vertices, the isomorphism `s : N(K) → Aut(P_K)`, and the closed embedding `res` with the image `M(P)^K` and `res(s(g)c) = g res(c)`: this is part (1).
`Fcs` has the parts (2) to (4): the marked faces `e0 g` of the type of `P` with the restriction maps `c ↦ g⁻¹ res(c)`; the marked faces `e H a` of the type of `P_H` with `res_H ∘ ρ = a⁻¹ res_K`; all these vertex lists are pairwise disjoint, and `s(n)` carries the face of `g` to that of `ng`.
`CONN.nodes` has as hypothesis that `Aut(P)` is a group of isometries without reflections in each dimension above `r`. `CONN.subgroup_diagram` (`KeptFacets.lean`) has the printed hypothesis that `Aut(P)` is isomorphic to a subgroup of `O(d_0)`. No published theorem is a hypothesis.

`Small.marked_small` has the printed dimension `d_0 + ℓ(H)`; the other two theorems have the larger dimension `d_0 + |H| - 1`. `marked_small` is Theorem 10.2. `q` is a polytope in dimension `r = d_0 >= 4` whose group of automorphisms embeds in `O(r)`; `Sb q` is the type of the subgroups `K != 1` of this group with `M(q)^K` not empty; `Nod N δ K` is a polytope in dimension `r + δ K` with more than `N` vertices, with the shape space `M(q)^K` (closed embedding `res` with this image) and the group `N(K)`, equivariantly; `Fcs` lists the marked faces with their restriction maps, their disjointness and the action of `N(K)` on them, as in `CONN.subgroup_diagram`. Here `δ K = len K`, the largest length of a strict chain from `1` to `K`. The second part says `1 <= l(K)` and `d_0 + l(K) <= d_0 + floor(log_2 |K|)`.
`parabolic_small` is Corollary 10.3: the statement of `CONN.parabolic` with one more clause, `dim P_X = d_0 + codim X` for each `X`.

`Small.Family.marked_three` has the same statement for `d_0 ≥ 3`.

DIFFERENCES. `Sb q` is the printed set of the subgroups `H != 1` with `M(P)^H` not empty. The hypotheses are those of `CONN.subgroup_diagram` and `CONN.parabolic`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`PT4.Grp.combAut`](#def-pt4-grp-combaut): All automorphisms of the face lattice, as permutations of the vertices.
- [`PT4.Abs.Ed`](#def-pt4-abs-ed): The Euclidean space of dimension d.
- [`CONN.Sb`](#def-conn-sb): The subgroups K ≠ 1 of Aut(q) that fix a class.
- [`CONN.Nod`](#def-conn-nod): A polytope for K: its space is M(q)^K and its group is N(K).
- [`CONN.Fcs`](#def-conn-fcs): The marked faces of the polytope y of K: of the type q for each automorphism of q, and of the types of the polytopes x of the smaller subgroups for the arrows.
- [`PT4.G.Cls`](#def-pt4-g-cls): M(v): the space of the projective classes with names, with the quotient topology.
- [`PL.N1.clsAct`](#def-pl-n1-clsact): The action of Aut(P) on the classes: (σ w)_(σ a) = w_a.
- [`PT4.Syd.IsMirror`](#def-pt4-syd-ismirror): The orthogonal reflection in a hyperplane through 0.
- [`CONN.Small.Q`](#def-conn-small-q): The subgroups with the property `p`.
- [`CONN.Small.Nod`](#def-conn-small-nod): A polytope for `K` of dimension `r + δ K`: its space is M(q)^K and its group is N(K).
- [`CONN.Small.len`](#def-conn-small-len): `ℓ(H)`: the largest length `n` of a strict chain `1 = H_0 < H_1 < ... < H_n = H` of subgroups.
- [`CONN.Small.Fcs`](#def-conn-small-fcs): The marked faces of the polytope `y` of `K`: of the type `q` for each automorphism of `q`, and of the types of the polytopes `x` of the subgroups `H` with `p` for the automorphisms `g` with `gHg⁻¹ < K`.

**5. `#print axioms`.**

```text
'CONN.subgroup_diagram' depends on axioms: [propext, Classical.choice, Quot.sound]
'CONN.nodes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CONN.Small.marked_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'CONN.Small.Family.marked_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`CONN.subgroup_diagram`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `3 ≤ r` (named `hr`)
  - `PU6.IsPolytope q` (named `hq`)
  - `∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed r ≃ₗᵢ[ℝ] PT4.Abs.Ed r), Function.Injective ⇑ρ` (named `h`)

`CONN.nodes`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `3 ≤ r` (named `hr`)
  - `PU6.IsPolytope q` (named `hq`)
  - `∀ (d : ℕ), r < d → ∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d), Function.Injective ⇑ρ ∧ ∀ (g : ↥(PT4.Grp.combAut q)), ¬PT4.Syd.IsMirror (ρ g)` (named `emb`)

`CONN.Small.marked_small`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `4 ≤ r` (named `hr`)
  - `PU6.IsPolytope q` (named `hq`)
  - `∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed r ≃ₗᵢ[ℝ] PT4.Abs.Ed r), Function.Injective ⇑ρ` (named `h`)

`CONN.Small.Family.marked_three`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite I` (instance)
  - `3 ≤ r` (named `hr`)
  - `PU6.IsPolytope q` (named `hq`)
  - `∃ (ρ : ↥(PT4.Grp.combAut q) →* PT4.Abs.Ed r ≃ₗᵢ[ℝ] PT4.Abs.Ed r), Function.Injective ⇑ρ` (named `h`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms CONN.subgroup_diagram` as in Section 5. The proof in words is in the comments of the file of each theorem.

### 1.19 Corollary 10.3

**1. Informal statement** (the printed text).

> Let $P$ be a polytope of dimension $d$ as in Theorem 10.1 for a level $m\ge2$, and identify $\M(P)$ with the Milnor fibre $\{Q=1\}$ of a good form $Q$. For each nonzero proper flat $X\subset V$ let $W_X$ be its pointwise stabiliser in $W$. There are polytopes $P_X$ of dimension $d+\codim X$ with the following properties.
>
> (1) The group $\Aut(P_X)$ is isomorphic to $N_W(W_X)\times\mu_D$, and $\M(P_X)$ is equivariantly homeomorphic to the Milnor fibre $\{Q|_{X_\C}=1\}$ and homotopy equivalent to $|\CPF^{(m)}(W)|^{W_X}$.
>
> (2) $P_X$ has a marked face of the type of $P$ whose restriction map is the inclusion $\{Q|_{X_\C}=1\}\subset\{Q=1\}$.
>
> (3) If $X'$ is a proper flat with $X\subsetneq X'$, then $P_X$ has a marked face of the type of $P_{X'}$ whose restriction map is the inclusion $\{Q|_{X_\C}=1\}\subset\{Q|_{X'_\C}=1\}$.

**2. Lean names.**

- `CONN.parabolic`, file `Library/MilnorLevels/ParabolicShapes.lean`
- `CONN.Small.parabolic_small`, file `MilnorFibres/ShortProofs/SmallDimensions.lean`

Status: proved.

**3. Exact Lean statements**, printed by Lean.

```lean
theorem CONN.parabolic {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) {d₁ : ℕ}
  (hd : 4 ≤ d₁) (hdim : CONN.DimOK cs d₁) {I : Type} [Finite I] {q : I → Fin d₁ → ℝ} (hq : PU6.IsPolytope q)
  (s₁ : MILROT.GG cs (m * χ.order + 2) ≃* ↥(PT4.Grp.combAut q)) {Q : MvPolynomial B ℂ}
  (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (Θ : PT4.G.Cls q ≃ₜ ↥hQ.Lev)
  (hΘ : ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls q), Θ (s₁ g • c) = g • Θ c) (N : ℕ) :
  ∃ (P : (X : CONN.Fl cs) → CONN.ParP Q cs (m * χ.order + 2) N ↑X),
    (∀ (X : CONN.Fl cs) (b : Bool),
        ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m b a),
          Nonempty
            (ContinuousMap.HomotopyEquiv (PT4.G.Cls (P X).v)
              { y : HXP3T95HT.R (MILROT.Kx χ m) // ∀ w ∈ CONN.WX cs ↑X, CONN.gw cs (m * χ.order + 2) w 1 • y = y })) ∧
      (∀ (X : CONN.Fl cs),
          ∃ (e : I → (P X).V) (res : PT4.G.Cls (P X).v → PT4.G.Cls q),
            PT4.Mp.IsRes q (P X).v e res ∧ ∀ (c : PT4.G.Cls (P X).v), ↑(Θ (res c)) = ↑((P X).Φ c)) ∧
        ∀ (X X' : CONN.Fl cs),
          ↑X < ↑X' →
            ∃ (e : (P X').V → (P X).V) (res : PT4.G.Cls (P X).v → PT4.G.Cls (P X').v),
              PT4.Mp.IsRes (P X').v (P X).v e res ∧ ∀ (c : PT4.G.Cls (P X).v), ↑((P X').Φ (res c)) = ↑((P X).Φ c)
```

```lean
theorem CONN.Small.parabolic_small {B W : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [Group W] [Finite W]
  (cs : CoxeterSystem M W) (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm : 2 ≤ m) {d₁ : ℕ}
  (hd : 4 ≤ d₁) (hdim : CONN.DimOK cs d₁) {I : Type} [Finite I] {q : I → Fin d₁ → ℝ} (hq : PU6.IsPolytope q)
  (s₁ : MILROT.GG cs (m * χ.order + 2) ≃* ↥(PT4.Grp.combAut q)) {Q : MvPolynomial B ℂ}
  (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (Θ : PT4.G.Cls q ≃ₜ ↥hQ.Lev)
  (hΘ : ∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls q), Θ (s₁ g • c) = g • Θ c) (N : ℕ) :
  ∃ (P : (X : CONN.Fl cs) → CONN.ParP Q cs (m * χ.order + 2) N ↑X),
    (∀ (X : CONN.Fl cs), (P X).dim = d₁ + (Fintype.card B - Module.finrank ℝ ↥↑X)) ∧
      (∀ (X : CONN.Fl cs) (b : Bool),
          ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m b a),
            Nonempty
              (ContinuousMap.HomotopyEquiv (PT4.G.Cls (P X).v)
                { y : HXP3T95HT.R (MILROT.Kx χ m) //
                  ∀ w ∈ CONN.WX cs ↑X, CONN.gw cs (m * χ.order + 2) w 1 • y = y })) ∧
        (∀ (X : CONN.Fl cs),
            ∃ (e : I → (P X).V) (res : PT4.G.Cls (P X).v → PT4.G.Cls q),
              PT4.Mp.IsRes q (P X).v e res ∧ ∀ (c : PT4.G.Cls (P X).v), ↑(Θ (res c)) = ↑((P X).Φ c)) ∧
          ∀ (X X' : CONN.Fl cs),
            ↑X < ↑X' →
              ∃ (e : (P X').V → (P X).V) (res : PT4.G.Cls (P X).v → PT4.G.Cls (P X').v),
                PT4.Mp.IsRes (P X').v (P X).v e res ∧ ∀ (c : PT4.G.Cls (P X).v), ↑((P X').Φ (res c)) = ↑((P X).Φ c)
```

**4. The principal definitions.** What the statements say, and each difference from the print that a reading found (from `CORRESPONDENCE.md`):

`cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `P` is any polytope of dimension `d_1 ≥ 4` (with the hypothesis of Theorem 10.1 on the dimension) with an isomorphism `s₁ : W × μ_D → Aut(P)` and an equivariant homeomorphism `Θ : M(P) → {Q = 1}`, `D = mh + 2`, `m ≥ 2`; Theorem 10.1 gives such polytopes. `Fl cs` is the set of the intersections `X ≠ 0, V` of mirrors, `WX` the pointwise stabilizer, `ParP` the polytope `P_X` with `Aut(P_X) = N_W(W_X) × μ_D` and the equivariant homeomorphism `Φ_X : M(P_X) → {Q|X_ℂ = 1}`.
The three clauses are the homotopy equivalence with the fixed set in the complex, for both signs of the rotation, and the two kinds of marked faces, whose restriction maps are the inclusions in the coordinates `Θ` and `Φ_X`. No published theorem is a hypothesis; the homotopy equivalence uses Theorem 1.1.

`Small.parabolic_small` is the statement of `CONN.parabolic` with the printed dimension `d + codim X` of `P_X`.

The definitions of the project that the statements name; Section 3 has their text and the definitions behind them. Everything else is from Mathlib.

- [`F16.IsIrreducible`](#def-f16-isirreducible): `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.
- [`F16.Bicolouring`](#def-f16-bicolouring): A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.
- [`CONN.DimOK`](#def-conn-dimok): The hypothesis on the dimension: d ≥ n + 3, or -1 is not in W and d ≥ 2n.
- [`PU6.IsPolytope`](#def-pu6-ispolytope): `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.
- [`MILROT.GG`](#def-milrot-gg): The group `W × μ_D`.
- [`F16.Bicolouring.order`](#def-f16-bicolouring-order): `h = orderOf (c_b * c_w)`, the order of the bipartite product.
- [`PT4.Grp.combAut`](#def-pt4-grp-combaut): All automorphisms of the face lattice, as permutations of the vertices.
- [`MILROT.instGroupGG`](#def-milrot-instgroupgg): An instance: `Group (MILROT.GG cs D)`.
- [`MILROT.IsGood`](#def-milrot-isgood): A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.
- [`PT4.G.Cls`](#def-pt4-g-cls): M(v): the space of the projective classes with names, with the quotient topology.
- [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex): `(w, ζ) z = ζ · w z` on `V_ℂ`.
- [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev): The level `P = 1` with the action of `W × μ_D`.
- [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls): An instance: `TopologicalSpace (PT4.G.Cls v)`.
- [`PL.N1.clsAct`](#def-pl-n1-clsact): The action of Aut(P) on the classes: (σ w)_(σ a) = w_a.
- [`CONN.Fl`](#def-conn-fl): The intersections X ≠ 0, V of mirrors.
- [`CONN.ParP`](#def-conn-parp): A polytope for X: its group is N_W(W_X) × μ_D and its shape space is the Milnor fibre of Q on X_C, equivariantly.
- [`CONN.IsFlatX`](#def-conn-isflatx): X is an intersection of mirrors: the vectors that are orthogonal to the roots in a set S.
- [`MILROT.VT`](#def-milrot-vt): The vertices of `CPF^(m)(W)`.
- [`MILROT.IsRot`](#def-milrot-isrot): `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`).
- [`HXP3T95HT.R`](#def-hxp3t95ht-r): The realization in coordinates.
- [`MILROT.Kx`](#def-milrot-kx): The complex `CPF^(m)(W)` as a family of sets of its vertices.
- [`CONN.WX`](#def-conn-wx): W_X: the elements of W that fix X pointwise.
- [`N3REC.ractR`](#def-n3rec-ractr): An instance: `MulAction G (HXP3T95HT.R L)`.
- [`MILROT.instFintypeVT`](#def-milrot-instfintypevt): An instance: `Fintype (MILROT.VT χ m)`.
- [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt): An instance: `DecidableEq (MILROT.VT χ m)`.
- [`N3REC.GInv`](#def-n3rec-ginv): `G` acts on the family `L`.
- [`CONN.gw`](#def-conn-gw): The element (w, ζ) of W × μ_D.
- [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord): The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1.
- [`PT4.Mp.IsRes`](#def-pt4-mp-isres): ρ is the restriction map to the marked face e of the type of q: in EVERY realization w of v the list e is a face that is projectively a realization G of q, and ρ carries the class of w to the class of each such G.
- [`CONN.QX`](#def-conn-qx): The Milnor fibre of the restriction of Q to X_C.

**5. `#print axioms`.**

```text
'CONN.parabolic' depends on axioms: [propext, Classical.choice, Quot.sound]
'CONN.Small.parabolic_small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**6. Hypotheses.** Lean lists these.

`CONN.parabolic`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `4 ≤ d₁` (named `hd`)
  - `CONN.DimOK cs d₁` (named `hdim`)
  - `Finite I` (instance)
  - `PU6.IsPolytope q` (named `hq`)
  - `MILROT.IsGood cs (m * χ.order + 2) Q` (named `hQ`)
  - `∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls q), Θ (s₁ g • c) = g • Θ c` (named `hΘ`)

`CONN.Small.parabolic_small`:

- Cited theorems: **none**.
- Conditions of the statement itself:
  - `Finite W` (instance)
  - `F16.IsIrreducible M` (named `hM`)
  - `2 ≤ m` (named `hm`)
  - `4 ≤ d₁` (named `hd`)
  - `CONN.DimOK cs d₁` (named `hdim`)
  - `Finite I` (instance)
  - `PU6.IsPolytope q` (named `hq`)
  - `MILROT.IsGood cs (m * χ.order + 2) Q` (named `hQ`)
  - `∀ (g : MILROT.GG cs (m * χ.order + 2)) (c : PT4.G.Cls q), Θ (s₁ g • c) = g • Θ c` (named `hΘ`)

**7. Commit and toolchain.** The commit of the release tag (Section 4), `leanprover/lean4:v4.36.0-rc1`.

**8. Reproduction.** `bash check.sh MilnorFibres`, then `#print axioms CONN.parabolic` as in Section 5. The proof in words is in the comments of the file of each theorem.

## 2. The other statements of the paper

The 116 other rows of `CLAIMS.tsv` are in [VERIFY-OTHER.md](VERIFY-OTHER.md) and [VERIFY-OTHER-2.md](VERIFY-OTHER-2.md). No row has a published theorem as a hypothesis.

## 3. The definitions that the main theorems use

Each definition of the project that a statement of Section 1 uses, directly or through another definition, by file. The text is what Lean prints for the compiled definition.

### File `Library/DimSix/Main.lean`

<a id="def-pu6-ispolytope"></a>
**`PU6.IsPolytope`** (line 58). `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.

```lean
def PU6.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-pu6-isface"></a>
**`PU6.IsFace`** (line 62). `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

```lean
def PU6.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-pu6-iscombiso"></a>
**`PU6.IsCombIso`** (line 66). The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.

```lean
def PU6.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z ↔ PU6.IsFace w (⇑σ '' Z)
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pu6-isprojiso"></a>
**`PU6.IsProjIso`** (line 74). A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

```lean
def PU6.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-pu6-projequiv"></a>
**`PU6.ProjEquiv`** (line 80). Projective equivalence.

```lean
def PU6.ProjEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), PU6.IsProjIso v w σ
```

Uses: [`PU6.IsProjIso`](#def-pu6-isprojiso).

### File `Library/EveryGroupActionOccurs/Main.lean`

<a id="def-pt4-cor-orb"></a>
**`PT4.Cor.Orb`** (line 50). S/G: the space of the orbits, with the quotient topology.

```lean
@[reducible] def PT4.Cor.Orb : (G : Type) → [inst : Group G] → (S : Type) → [MulAction G S] → Type :=
fun (G : Type) [Group G] (S : Type) [MulAction G S] ↦ Quot fun (y y' : S) ↦ ∃ (g : G), g • y = y'
```

### File `Library/Group/AbsLift.lean`

<a id="def-pt4-abs-ed"></a>
**`PT4.Abs.Ed`** (line 37). The Euclidean space of dimension d.

```lean
@[reducible] def PT4.Abs.Ed : ℕ → Type :=
fun (d : ℕ) ↦ EuclideanSpace ℝ (Fin d)
```

### File `Library/Group/Aut.lean`

<a id="def-pt4-grp-combaut"></a>
**`PT4.Grp.combAut`** (line 49). All automorphisms of the face lattice, as permutations of the vertices.

```lean
def PT4.Grp.combAut : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Subgroup (Equiv.Perm ι) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  { carrier := {σ : Equiv.Perm ι | PU6.IsCombIso v v σ}, mul_mem' := @PT4.Grp.combAut._proof_1 ι d v,
    one_mem' := PT4.Grp.combAut._proof_2 v, inv_mem' := @PT4.Grp.combAut._proof_3 ι d v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso).

### File `Library/MilnorBase/ComplexReflection/Groups.lean`

<a id="def-complexparking-vt"></a>
**`ComplexParking.VT`** (line 6232 of `Library/MilnorBase/ComplexReflection/GroupsParts/Part1.lean`). The points with `θ(x) = x`.

```lean
def ComplexParking.VT : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → Set (Fin n → ℂ) :=
fun {n : ℕ} (θ : Fin n → MvPolynomial (Fin n) ℂ) ↦ {x : Fin n → ℂ | ∀ (i : Fin n), (MvPolynomial.eval x) (θ i) = x i}
```

### File `Library/MilnorBase/Koszul/Deformation.lean`

<a id="def-n3last-po"></a>
**`N3LAST.Po`** (line 57). The polynomials in `n` variables over `ℂ`.

```lean
@[reducible] def N3LAST.Po : ℕ → Type :=
fun (n : ℕ) ↦ MvPolynomial (Fin n) ℂ
```

<a id="def-n3last-orth"></a>
**`N3LAST.Orth`** (line 169). The action is orthogonal.

```lean
def N3LAST.Orth : {G : Type} → [inst : Group G] → {n : ℕ} → (G →* Matrix (Fin n) (Fin n) ℝ) → Prop :=
fun {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) ↦ ∀ (g : G), ρ g * (ρ g).transpose = 1
```

<a id="def-n3last-invpoly"></a>
**`N3LAST.InvPoly`** (line 172). `p` is an invariant polynomial.

```lean
def N3LAST.InvPoly : {G : Type} → [inst : Group G] → {n : ℕ} → (G →* Matrix (Fin n) (Fin n) ℝ) → N3LAST.Po n → Prop :=
fun {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (p : N3LAST.Po n) ↦
  ∀ (g : G), (FCKOSZ.pact ρ g) p = p
```

Uses: [`N3LAST.Po`](#def-n3last-po), [`FCKOSZ.pact`](#def-fckosz-pact).

<a id="def-n3last-cm"></a>
**`N3LAST.cm`** (line 198). The complex matrix of a real matrix.

```lean
@[reducible] def N3LAST.cm.{u_1, u_2} : {m : Type u_1} → {k : Type u_2} → Matrix m k ℝ → Matrix m k ℂ :=
fun {m : Type u_1} {k : Type u_2} (M : Matrix m k ℝ) ↦ M.map ⇑(algebraMap ℝ ℂ)
```

<a id="def-n3last-isrefl"></a>
**`N3LAST.IsRefl`** (line 403). `M` is the orthogonal reflection in the hyperplane orthogonal to `a`, `a · a = 2`.

```lean
def N3LAST.IsRefl : {n : ℕ} → Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ) → Prop :=
fun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) ↦ a ⬝ᵥ a = 2 ∧ M = 1 - Matrix.vecMulVec a a
```

<a id="def-n3last-refs"></a>
**`N3LAST.refs`** (line 413). The reflections of the group.

```lean
def N3LAST.refs : {G : Type} → [inst : Group G] → [Fintype G] → {n : ℕ} → (G →* Matrix (Fin n) (Fin n) ℝ) → Finset G :=
fun {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) ↦
  {s : G | ∃ (a : Fin n → ℝ), N3LAST.IsRefl (ρ s) a}
```

Uses: [`N3LAST.IsRefl`](#def-n3last-isrefl).

<a id="def-n3last-rt"></a>
**`N3LAST.rt`** (line 416). A normal vector `α_s` of the mirror of `s`, of square length 2.

```lean
def N3LAST.rt : {G : Type} → [inst : Group G] → {n : ℕ} → (G →* Matrix (Fin n) (Fin n) ℝ) → G → Fin n → ℝ :=
fun {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (s : G) ↦
  if h : ∃ (a : Fin n → ℝ), N3LAST.IsRefl (ρ s) a then h.choose else 0
```

Uses: [`N3LAST.IsRefl`](#def-n3last-isrefl).

<a id="def-n3last-reflrep"></a>
**`N3LAST.ReflRep`** (line 419). `ρ` is the geometric representation of a finite irreducible real reflection group (of rank at least one: there is a reflection).

```lean
structure N3LAST.ReflRep {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) : Prop
number of parameters: 4
fields:
  N3LAST.ReflRep.orth : N3LAST.Orth ρ
  N3LAST.ReflRep.faithful : Function.Injective ⇑ρ
  N3LAST.ReflRep.gen : Subgroup.closure {s : G | ∃ (a : Fin n → ℝ), N3LAST.IsRefl (ρ s) a} = ⊤
  N3LAST.ReflRep.irred : ∀ (A : Submodule ℝ (Fin n → ℝ)), (∀ (g : G), ∀ v ∈ A, (ρ g).mulVec v ∈ A) → A = ⊥ ∨ A = ⊤
  N3LAST.ReflRep.nontriv : ∃ (s : G) (a : Fin n → ℝ), N3LAST.IsRefl (ρ s) a
constructor:
  N3LAST.ReflRep.mk {G : Type} [Group G] {n : ℕ} {ρ : G →* Matrix (Fin n) (Fin n) ℝ} (orth : N3LAST.Orth ρ)
    (faithful : Function.Injective ⇑ρ) (gen : Subgroup.closure {s : G | ∃ (a : Fin n → ℝ), N3LAST.IsRefl (ρ s) a} = ⊤)
    (irred : ∀ (A : Submodule ℝ (Fin n → ℝ)), (∀ (g : G), ∀ v ∈ A, (ρ g).mulVec v ∈ A) → A = ⊥ ∨ A = ⊤)
    (nontriv : ∃ (s : G) (a : Fin n → ℝ), N3LAST.IsRefl (ρ s) a) : N3LAST.ReflRep ρ
```

Uses: [`N3LAST.Orth`](#def-n3last-orth), [`N3LAST.IsRefl`](#def-n3last-isrefl).

<a id="def-n3last-cdot"></a>
**`N3LAST.cdot`** (line 431). The linear form `α · x` of a real vector on complex vectors.

```lean
def N3LAST.cdot : {n : ℕ} → (Fin n → ℝ) → (Fin n → ℂ) → ℂ :=
fun {n : ℕ} (a : Fin n → ℝ) (x : Fin n → ℂ) ↦ ∑ i : Fin n, ↑(a i) * x i
```

<a id="def-n3last-singular"></a>
**`N3LAST.Singular`** (line 434). `q` is killed by the Dunkl operators `∇_u = ∂_u - c ∑_s α_s(u)/α_s(x) (1 - s)`, off the mirrors.

```lean
def N3LAST.Singular : {G : Type} →
  [inst : Group G] → [Fintype G] → {n : ℕ} → (G →* Matrix (Fin n) (Fin n) ℝ) → ℂ → N3LAST.Po n → Prop :=
fun {G : Type} [Group G] [Fintype G] {n : ℕ} (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (q : N3LAST.Po n) ↦
  ∀ (x u : Fin n → ℂ),
    (∀ s ∈ N3LAST.refs ρ, N3LAST.cdot (N3LAST.rt ρ s) x ≠ 0) →
      ∑ j : Fin n, u j * (MvPolynomial.eval x) ((MvPolynomial.pderiv j) q) =
        c *
          ∑ s ∈ N3LAST.refs ρ,
            N3LAST.cdot (N3LAST.rt ρ s) u / N3LAST.cdot (N3LAST.rt ρ s) x *
              ((MvPolynomial.eval x) q - (MvPolynomial.eval ((N3LAST.cm (ρ s)).mulVec x)) q)
```

Uses: [`N3LAST.cm`](#def-n3last-cm), [`N3LAST.refs`](#def-n3last-refs), [`N3LAST.rt`](#def-n3last-rt), [`N3LAST.cdot`](#def-n3last-cdot), [`N3LAST.Po`](#def-n3last-po).

### File `Library/MilnorBase/Koszul/Duality.lean`

<a id="def-fckosz-comb"></a>
**`FCKOSZ.comb`** (line 57). The sequence `∑_j A i j f_j`.

```lean
def FCKOSZ.comb : {n : ℕ} →
  Matrix (Fin n) (Fin n) ℂ → (Fin n → MvPolynomial (Fin n) ℂ) → Fin n → MvPolynomial (Fin n) ℂ :=
fun {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ) (i : Fin n) ↦
  ∑ j : Fin n, MvPolynomial.C (A i j) * f j
```

<a id="def-fckosz-sub"></a>
**`FCKOSZ.sub`** (line 60). The substitution `X_i ↦ ∑_j M i j X_j`.

```lean
def FCKOSZ.sub : {n : ℕ} → Matrix (Fin n) (Fin n) ℂ → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
fun {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) ↦ MvPolynomial.aeval (FCKOSZ.comb M MvPolynomial.X)
```

Uses: [`FCKOSZ.comb`](#def-fckosz-comb).

<a id="def-fckosz-pact"></a>
**`FCKOSZ.pact`** (line 63). The action of `g` on the polynomial functions on `ℂ^n`, for a real matrix representation `ρ`: `(g p)(v) = p(g⁻¹ v)`, so `X_i ↦ ∑_j (ρ g⁻¹) i j X_j`.

```lean
def FCKOSZ.pact : {n : ℕ} →
  {G : Type} →
    [inst : Group G] → (G →* Matrix (Fin n) (Fin n) ℝ) → G → MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
fun {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℝ) (g : G) ↦
  FCKOSZ.sub ((ρ g⁻¹).map ⇑(algebraMap ℝ ℂ))
```

Uses: [`FCKOSZ.sub`](#def-fckosz-sub).

### File `Library/MilnorBase/Noncrossing/InvariantTheory.lean`

<a id="def-ncl-ev"></a>
**`NCL.EV`** (line 4972). The Euclidean space `ℝ^n`.

```lean
@[reducible] def NCL.EV : ℕ → Type :=
fun (n : ℕ) ↦ EuclideanSpace ℝ (Fin n)
```

<a id="def-ncl-mat"></a>
**`NCL.mat`** (line 4974). The matrix of an isometry in the standard basis.

```lean
def NCL.mat : {n : ℕ} → (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) → Matrix (Fin n) (Fin n) ℝ :=
fun {n : ℕ} (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) ↦
  LinearMap.toMatrix'
    (↑(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) ∘ₗ ↑g.toLinearEquiv ∘ₗ ↑(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
```

Uses: [`NCL.EV`](#def-ncl-ev).

<a id="def-ncl-cmat"></a>
**`NCL.cmat`** (line 4994). Complexified matrix.

```lean
def NCL.cmat : {n : ℕ} → (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) → Matrix (Fin n) (Fin n) ℂ :=
fun {n : ℕ} (g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) ↦ (NCL.mat g).map ⇑(algebraMap ℝ ℂ)
```

Uses: [`NCL.mat`](#def-ncl-mat), [`NCL.EV`](#def-ncl-ev).

### File `Library/MilnorBase/Noncrossing/ReflectionLength.lean`

<a id="def-nccount-isreflin"></a>
**`NCCount.IsReflIn`** (line 39). `g` is the orthogonal reflection in the hyperplane orthogonal to `a`.

```lean
def NCCount.IsReflIn.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → V → (V ≃ₗᵢ[ℝ] V) → Prop :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : V) (g : V ≃ₗᵢ[ℝ] V) ↦
  a ≠ 0 ∧ ∀ (x : V), g x = x - (2 * inner ℝ a x / inner ℝ a a) • a
```

<a id="def-nccount-isrefl"></a>
**`NCCount.IsRefl`** (line 42). `g` is the orthogonal reflection in some vector `a`.

```lean
def NCCount.IsRefl.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (V ≃ₗᵢ[ℝ] V) → Prop :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (g : V ≃ₗᵢ[ℝ] V) ↦ ∃ (a : V), NCCount.IsReflIn a g
```

Uses: [`NCCount.IsReflIn`](#def-nccount-isreflin).

<a id="def-nccount-isfinirrrefl"></a>
**`NCCount.IsFinIrrRefl`** (line 44). Finite irreducible real reflection group.

```lean
structure NCCount.IsFinIrrRefl.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : Subgroup (V ≃ₗᵢ[ℝ] V)) : Prop
number of parameters: 4
fields:
  NCCount.IsFinIrrRefl.fin : Finite ↥W
  NCCount.IsFinIrrRefl.gen : Subgroup.closure {g : V ≃ₗᵢ[ℝ] V | g ∈ W ∧ NCCount.IsRefl g} = W
  NCCount.IsFinIrrRefl.nontriv : Nontrivial V
  NCCount.IsFinIrrRefl.irr : ∀ (E : Submodule ℝ V), (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤
constructor:
  NCCount.IsFinIrrRefl.mk.{u_1} {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Subgroup (V ≃ₗᵢ[ℝ] V)} (fin : Finite ↥W)
    (gen : Subgroup.closure {g : V ≃ₗᵢ[ℝ] V | g ∈ W ∧ NCCount.IsRefl g} = W) (nontriv : Nontrivial V)
    (irr : ∀ (E : Submodule ℝ V), (∀ g ∈ W, ∀ x ∈ E, g x ∈ E) → E = ⊥ ∨ E = ⊤) : NCCount.IsFinIrrRefl W
```

Uses: [`NCCount.IsRefl`](#def-nccount-isrefl).

<a id="def-nccount-iscoxeterelt"></a>
**`NCCount.IsCoxeterElt`** (line 51). Coxeter element: a product, in some order, of the simple reflections of a simple system of `W`.

```lean
def NCCount.IsCoxeterElt.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → Prop :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (c : ↥W) ↦
  ∃ (α : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (s : Fin (Module.finrank ℝ V) → ↥W),
    (∀ (i : Fin (Module.finrank ℝ V)), ‖α i‖ = 1) ∧
      (∀ (i : Fin (Module.finrank ℝ V)), NCCount.IsReflIn (α i) ↑(s i)) ∧
        (∀ (i j : Fin (Module.finrank ℝ V)),
            i ≠ j → inner ℝ (α i) (α j) = -Real.cos (Real.pi / ↑(orderOf (s i * s j)))) ∧
          Subgroup.closure (Set.range s) = ⊤ ∧ c = (List.ofFn s).prod
```

Uses: [`NCCount.IsReflIn`](#def-nccount-isreflin).

<a id="def-nccount-reflen"></a>
**`NCCount.refLen`** (line 60). Reflection length.

```lean
def NCCount.refLen.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → ℕ :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (g : ↥W) ↦
  sInf {k : ℕ | ∃ (l : List ↥W), l.length = k ∧ (∀ t ∈ l, NCCount.IsRefl ↑t) ∧ l.prod = g}
```

Uses: [`NCCount.IsRefl`](#def-nccount-isrefl).

<a id="def-nccount-coset"></a>
**`NCCount.coset`** (line 67). The coset `u W_X`, `X = Fix x`.

```lean
def NCCount.coset.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → (W : Subgroup (V ≃ₗᵢ[ℝ] V)) → ↥W → ↥W → Set ↥W :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (W : Subgroup (V ≃ₗᵢ[ℝ] V)) (u x : ↥W) ↦
  {g : ↥W | ∃ (t : ↥W), (∀ (v : V), ↑x v = v → ↑t v = v) ∧ g = u * t}
```

### File `Library/MilnorBase/Noncrossing/RotationNumbers.lean`

<a id="def-c86-cm"></a>
**`C86.cM`** (line 47). The matrix of `w` on `V = ℂ^n` in the standard coordinates.

```lean
def C86.cM : {n : ℕ} →
  (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) → ↥W → Matrix (Fin n) (Fin n) ℂ :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (w : ↥W) ↦
  Matrix.of fun (i j : Fin n) ↦ ↑((↑w (EuclideanSpace.single j 1)).ofLp i)
```

<a id="def-c86-rpark"></a>
**`C86.RPark`** (line 50). Rhoades's noncrossing parking functions of Fuss parameter `k`: a coset `w W_X`, `X = Fix v_0`, and an `ℓ_T`-additive factorization `c = v_0 v_1 ... v_k`.

```lean
def C86.RPark : {n : ℕ} →
  (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) →
    ↥W → (k : ℕ) → Set (Set ↥W × (Fin (k + 1) → ↥W)) :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (c : ↥W) (k : ℕ) ↦
  {a : Set ↥W × (Fin (k + 1) → ↥W) |
    (∃ (u : ↥W), a.1 = NCCount.coset W u (a.2 0)) ∧
      (List.ofFn a.2).prod = c ∧ ∑ i : Fin (k + 1), NCCount.refLen W (a.2 i) = NCCount.refLen W c}
```

Uses: [`NCCount.refLen`](#def-nccount-reflen), [`NCCount.coset`](#def-nccount-coset).

### File `Library/MilnorBase/RootSystem/Basic.lean`

<a id="def-f8-coxetermatrix-geometricform"></a>
**`F8.CoxeterMatrix.geometricForm`** (line 45). **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.

```lean
def F8.CoxeterMatrix.geometricForm.{u_1} : {B : Type u_1} → CoxeterMatrix B → LinearMap.BilinForm ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ Finsupp.linearCombination ℝ fun (i' : B) ↦ -Real.cos (Real.pi / ↑(M.M i i'))
```

<a id="def-f8-simpleroot"></a>
**`F8.simpleRoot`** (line 107). The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.

```lean
def F8.simpleRoot.{u_1} : {B : Type u_1} → B → B →₀ ℝ :=
fun {B : Type u_1} (i : B) ↦ fun₀ | i => 1
```

<a id="def-f8-isfundamentalweights"></a>
**`F8.IsFundamentalWeights`** (line 156). `ω` is a family of fundamental weights: `B(α_j, ω_i) = 1` if `j = i` and `0` otherwise.

```lean
def F8.IsFundamentalWeights.{u_1} : {B : Type u_1} → [DecidableEq B] → CoxeterMatrix B → (B → B →₀ ℝ) → Prop :=
fun {B : Type u_1} [DecidableEq B] (M : CoxeterMatrix B) (ω : B → B →₀ ℝ) ↦
  ∀ (i j : B), ((F8.CoxeterMatrix.geometricForm M) (F8.simpleRoot j)) (ω i) = if j = i then 1 else 0
```

Uses: [`F8.simpleRoot`](#def-f8-simpleroot), [`F8.CoxeterMatrix.geometricForm`](#def-f8-coxetermatrix-geometricform).

### File `Library/MilnorBase/RootSystem/FormB.lean`

<a id="def-f16-coxetermatrix-geometricform"></a>
**`F16.CoxeterMatrix.geometricForm`** (line 50). **The canonical bilinear form of a Coxeter matrix** on the free real vector space on the index set: the symmetric form whose Gram matrix in the basis of simple roots has entries `-cos (π / M i i')`.

```lean
def F16.CoxeterMatrix.geometricForm.{u_1} : {B : Type u_1} → CoxeterMatrix B → LinearMap.BilinForm ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦
  Finsupp.linearCombination ℝ fun (i : B) ↦ Finsupp.linearCombination ℝ fun (i' : B) ↦ -Real.cos (Real.pi / ↑(M.M i i'))
```

<a id="def-f16-coxetermatrix-geometricreflection"></a>
**`F16.CoxeterMatrix.geometricReflection`** (line 58). **The simple reflection of the geometric representation** attached to an index `i`: the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` of the free real vector space on the index set in the hyperplane orthogonal to the `i`-th simple root `αᵢ`, for the canonical form `B`.

```lean
def F16.CoxeterMatrix.geometricReflection.{u_1} : {B : Type u_1} → CoxeterMatrix B → B → Module.End ℝ (B →₀ ℝ) :=
fun {B : Type u_1} (M : CoxeterMatrix B) (i : B) ↦
  LinearMap.id -
    (LinearMap.toSpanSingleton ℝ (B →₀ ℝ) fun₀ | i => 1) ∘ₗ (2 • (F16.CoxeterMatrix.geometricForm M) fun₀ | i => 1)
```

Uses: [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform).

<a id="def-f16-coxetersystem-geometricrepresentation"></a>
**`F16.CoxeterSystem.geometricRepresentation`** (line 76). **The standard geometric representation of a Coxeter system**: the representation of `W` on the free real vector space on the index set in which the `i`-th simple reflection acts as the reflection `v ↦ v - 2 B(αᵢ, v) αᵢ` in the hyperplane orthogonal to the `i`-th simple root, for the canonical bilinear form `B = CoxeterMatrix.geometricForm M`.

```lean
def F16.CoxeterSystem.geometricRepresentation.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Representation ℝ W (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  cs.lift ⟨F16.CoxeterMatrix.geometricReflection M, F16.CoxeterMatrix.isLiftable_geometricReflection M⟩
```

Uses: [`F16.CoxeterMatrix.geometricReflection`](#def-f16-coxetermatrix-geometricreflection).

<a id="def-f16-bicolouring"></a>
**`F16.Bicolouring`** (line 113). A 2-colouring of the index set (`true` = black, `false` = white) whose two colour classes each consist of pairwise commuting simple reflections.

```lean
structure F16.Bicolouring.{u_1, u_2} {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) : Type u_1
number of parameters: 5
fields:
  F16.Bicolouring.colour : B → Bool
  F16.Bicolouring.comm : ∀ (i j : B), self.colour i = self.colour j → Commute (cs.simple i) (cs.simple j)
constructor:
  F16.Bicolouring.mk.{u_1, u_2} {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    (colour : B → Bool) (comm : ∀ (i j : B), colour i = colour j → Commute (cs.simple i) (cs.simple j)) :
    F16.Bicolouring cs
```

<a id="def-f16-bicolouring-prod"></a>
**`F16.Bicolouring.prod`** (line 121). The product of the simple reflections of colour `b` (in any order: they commute): `c_b = χ.prod true`, `c_w = χ.prod false`.

```lean
def F16.Bicolouring.prod.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} →
    [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Bool → W :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (b : Bool) ↦
  {i : B | χ.colour i = b}.noncommProd cs.simple (F16.Bicolouring.prod._proof_1 χ b)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-f16-bicolouring-order"></a>
**`F16.Bicolouring.order`** (line 129). `h = orderOf (c_b * c_w)`, the order of the bipartite product.

```lean
def F16.Bicolouring.order.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} →
    [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  orderOf (χ.prod true * χ.prod false)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod).

<a id="def-f16-altprod"></a>
**`F16.altProd`** (line 135). The alternating product `x * y * x * y * ⋯` with `k` factors, starting with `x` (`altProd x y 0 = 1`).

```lean
def F16.altProd.{u_1} : {G : Type u_1} → [Monoid G] → G → G → ℕ → G :=
fun {G : Type u_1} [Monoid G] (x y : G) (x_1 : ℕ) ↦
  Nat.brecOn (motive := fun (x : ℕ) ↦ G → G → G) x_1 F16.altProd._f x y
```

<a id="def-f16-coxetergraph"></a>
**`F16.coxeterGraph`** (line 149). The Coxeter graph of `M`: vertices `B`, `i ~ j` iff `i ≠ j` and `m_ij ≠ 2` (i.e.

```lean
def F16.coxeterGraph.{u_1} : {B : Type u_1} → CoxeterMatrix B → SimpleGraph B :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦ SimpleGraph.fromRel fun (i j : B) ↦ M.M i j ≠ 2
```

<a id="def-f16-simpleroot"></a>
**`F16.simpleRoot`** (line 160). The simple root `α_i`: the `i`-th basis vector of `B →₀ ℝ`.

```lean
def F16.simpleRoot.{u_1} : {B : Type u_1} → B → B →₀ ℝ :=
fun {B : Type u_1} (i : B) ↦ fun₀ | i => 1
```

<a id="def-f16-roots"></a>
**`F16.roots`** (line 164). The roots `Φ = {σ(w) α_i : w ∈ W, i ∈ B}` of the geometric representation `σ`.

```lean
def F16.roots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | ∃ (w : W) (i : B), ((F16.CoxeterSystem.geometricRepresentation cs) w) (F16.simpleRoot i) = β}
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-f16-isnonneg"></a>
**`F16.IsNonneg`** (line 168). `v` is nonnegative: every coefficient of `v` in the basis of simple roots is `≥ 0`.

```lean
def F16.IsNonneg.{u_1} : {B : Type u_1} → (B →₀ ℝ) → Prop :=
fun {B : Type u_1} (v : B →₀ ℝ) ↦ ∀ (i : B), 0 ≤ v i
```

<a id="def-f16-positiveroots"></a>
**`F16.positiveRoots`** (line 172). The positive roots `Φ⁺`: the roots with all coefficients `≥ 0`.

```lean
def F16.positiveRoots.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set (B →₀ ℝ) :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  {β : B →₀ ℝ | β ∈ F16.roots cs ∧ F16.IsNonneg β}
```

Uses: [`F16.roots`](#def-f16-roots), [`F16.IsNonneg`](#def-f16-isnonneg).

<a id="def-f16-isirreducible"></a>
**`F16.IsIrreducible`** (line 186). `M` is irreducible: the index set `B` is nonempty and the Coxeter graph (`i ~ j` iff `i ≠ j` and `M i j ≠ 2`) is connected.

```lean
def F16.IsIrreducible.{u_1} : {B : Type u_1} → CoxeterMatrix B → Prop :=
fun {B : Type u_1} (M : CoxeterMatrix B) ↦ Nonempty B ∧ (F16.coxeterGraph M).Connected
```

Uses: [`F16.coxeterGraph`](#def-f16-coxetergraph).

<a id="def-f16-verts"></a>
**`F16.verts`** (line 226). The vertex set of `X`: the elements `v` of the vertex type with `{v}` a face of `X`.

```lean
def F16.verts.{u_1} : {V : Type u_1} → [LinearOrder V] → Finset (Finset V) → Finset V :=
fun {V : Type u_1} [LinearOrder V] (X : Finset (Finset V)) ↦ {v ∈ X.biUnion id | {v} ∈ X}
```

<a id="def-f16-apos"></a>
**`F16.aPos`** (line 280). The almost positive roots: the roots with nonnegative coordinates, and the negatives of the simple roots.

```lean
def F16.aPos : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → [Finite W] → CoxeterSystem M W → Finset (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) ↦
  Finset.filter F16.IsNonneg
      (Finset.image (fun (p : W × B) ↦ ((F16.CoxeterSystem.geometricRepresentation cs) p.1) (F16.simpleRoot p.2))
        Finset.univ) ∪
    Finset.image (fun (i : B) ↦ -F16.simpleRoot i) Finset.univ
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.IsNonneg`](#def-f16-isnonneg), [`F16.simpleRoot`](#def-f16-simpleroot).

### File `Library/MilnorBase/Strong/Generic.lean`

<a id="def-gstrong-homw"></a>
**`GSTRONG.HomW`** (line 401). `Hom_W(V*, C[V]_D)`: the `W`-equivariant homogeneous polynomial maps `Θ = (θ_1, ..., θ_n)` of degree `D` (the zero map is one of them).

```lean
def GSTRONG.HomW : {n : ℕ} →
  Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) →
    ℕ → Submodule ℂ (Fin n → MvPolynomial (Fin n) ℂ) :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (D : ℕ) ↦
  {
    carrier :=
      {θ : Fin n → MvPolynomial (Fin n) ℂ |
        (∀ (i : Fin n), (θ i).IsHomogeneous D) ∧
          ∀ (w : ↥W) (x : Fin n → ℂ) (i : Fin n),
            (MvPolynomial.eval ((C86.cM W w).mulVec x)) (θ i) =
              ∑ j : Fin n, C86.cM W w i j * (MvPolynomial.eval x) (θ j)},
    add_mem' := @GSTRONG.HomW._proof_1 n W D, zero_mem' := GSTRONG.HomW._proof_2 W D,
    smul_mem' := GSTRONG.HomW._proof_3 W D }
```

Uses: [`C86.cM`](#def-c86-cm).

### File `Library/MilnorLevels/DiagramNodes.lean`

<a id="def-conn-regres"></a>
**`CONN.RegRes`** (line 62). A map between the spaces of two polytopes that is regular in all pairs of biregular coordinates.

```lean
def CONN.RegRes : {I J : Type} →
  {r t : ℕ} → {q : I → Fin r → ℝ} → {p : J → Fin t → ℝ} → (PT4.G.Cls p → PT4.G.Cls q) → Prop :=
fun {I J : Type} {r t : ℕ} {q : I → Fin r → ℝ} {p : J → Fin t → ℝ} (R : PT4.G.Cls p → PT4.G.Cls q) ↦
  ∀ (m n : Type) (S : Set (m → ℝ)) (T : Set (n → ℝ)) (Θ : PT4.G.Cls p ≃ₜ ↑S) (Ψ : PT4.G.Cls q ≃ₜ ↑T),
    PT4.G.Biregular Θ.toEquiv → PT4.G.Biregular Ψ.toEquiv → PT4.Mp.RegMap fun (x : ↑S) ↦ Ψ (R (Θ.symm x))
```

Uses: [`PT4.Mp.RegMap`](#def-pt4-mp-regmap), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`PT4.G.Biregular`](#def-pt4-g-biregular), [`PT4.G.Cls`](#def-pt4-g-cls).

### File `Library/MilnorLevels/FixedSetDiagram.lean`

<a id="def-conn-sb"></a>
**`CONN.Sb`** (line 50). The subgroups K ≠ 1 of Aut(q) that fix a class.

```lean
@[reducible] def CONN.Sb : {I : Type} → {r : ℕ} → (I → Fin r → ℝ) → Type :=
fun {I : Type} {r : ℕ} (q : I → Fin r → ℝ) ↦
  { K : Subgroup ↥(PT4.Grp.combAut q) // K ≠ ⊥ ∧ ∃ (c : PT4.G.Cls q), ∀ h ∈ K, h • c = c }
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact).

<a id="def-conn-nm"></a>
**`CONN.Nm`** (line 55). The normalizer.

```lean
@[reducible] def CONN.Nm : {I : Type} → {r : ℕ} → {q : I → Fin r → ℝ} → CONN.Sb q → Subgroup ↥(PT4.Grp.combAut q) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (K : CONN.Sb q) ↦ Subgroup.normalizer ↑↑K
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.Sb`](#def-conn-sb).

<a id="def-conn-arr"></a>
**`CONN.Arr`** (line 58). The arrows from H to K: the automorphisms g with g H g⁻¹ < K.

```lean
@[reducible] def CONN.Arr : {I : Type} → {r : ℕ} → {q : I → Fin r → ℝ} → CONN.Sb q → CONN.Sb q → Type :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H K : CONN.Sb q) ↦
  { g : ↥(PT4.Grp.combAut q) // Nat.card ↥↑H < Nat.card ↥↑K ∧ ∀ h ∈ ↑H, g * h * g⁻¹ ∈ ↑K }
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.Sb`](#def-conn-sb).

<a id="def-conn-arra"></a>
**`CONN.arrA`** (line 61). An instance: `MulAction (↥(CONN.Nm K)) (CONN.Arr H K)`.

```lean
@[instance_reducible] def CONN.arrA : {I : Type} →
  {r : ℕ} → {q : I → Fin r → ℝ} → (H K : CONN.Sb q) → MulAction (↥(CONN.Nm K)) (CONN.Arr H K) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H K : CONN.Sb q) ↦
  { smul := fun (n : ↥(CONN.Nm K)) (a : CONN.Arr H K) ↦ ⟨↑n * ↑a, CONN.arrA._proof_2 H K n a⟩,
    mul_smul := CONN.arrA._proof_3 H K, one_smul := CONN.arrA._proof_4 H K }
```

Uses: [`CONN.Nm`](#def-conn-nm), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Cls`](#def-pt4-g-cls), [`CONN.Arr`](#def-conn-arr), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.Sb`](#def-conn-sb).

<a id="def-conn-dm"></a>
**`CONN.dm`** (line 68). The dimension of the polytope of K.

```lean
@[reducible] def CONN.dm : {I : Type} → {r : ℕ} → {q : I → Fin r → ℝ} → CONN.Sb q → ℕ :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (K : CONN.Sb q) ↦ r + (Nat.card ↥↑K - 1)
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.Sb`](#def-conn-sb).

<a id="def-conn-nod"></a>
**`CONN.Nod`** (line 73). A polytope for K: its space is M(q)^K and its group is N(K).

```lean
structure CONN.Nod {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (N : ℕ) (K : CONN.Sb q) : Type 1
number of parameters: 5
fields:
  CONN.Nod.V : Type
  CONN.Nod.fin : Fintype self.V
  CONN.Nod.v : self.V → Fin (CONN.dm K) → ℝ
  CONN.Nod.s : ↥(CONN.Nm K) ≃* ↥(PT4.Grp.combAut self.v)
  CONN.Nod.res : PT4.G.Cls self.v → PT4.G.Cls q
  CONN.Nod.big : N < Fintype.card self.V
  CONN.Nod.poly : PU6.IsPolytope self.v
  CONN.Nod.ce : Topology.IsClosedEmbedding self.res
  CONN.Nod.rng : Set.range self.res = {c : PT4.G.Cls q | ∀ h ∈ ↑K, h • c = c}
  CONN.Nod.eqv : ∀ (g : ↥(CONN.Nm K)) (c : PT4.G.Cls self.v), self.res (self.s g • c) = ↑g • self.res c
  CONN.Nod.reg : CONN.RegRes self.res
constructor:
  CONN.Nod.mk {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ} {K : CONN.Sb q} (V : Type) (fin : Fintype V)
    (v : V → Fin (CONN.dm K) → ℝ) (s : ↥(CONN.Nm K) ≃* ↥(PT4.Grp.combAut v)) (res : PT4.G.Cls v → PT4.G.Cls q)
    (big : N < Fintype.card V) (poly : PU6.IsPolytope v) (ce : Topology.IsClosedEmbedding res)
    (rng : Set.range res = {c : PT4.G.Cls q | ∀ h ∈ ↑K, h • c = c})
    (eqv : ∀ (g : ↥(CONN.Nm K)) (c : PT4.G.Cls v), res (s g • c) = ↑g • res c) (reg : CONN.RegRes res) : CONN.Nod N K
```

Uses: [`CONN.Nm`](#def-conn-nm), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`CONN.dm`](#def-conn-dm), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.RegRes`](#def-conn-regres), [`CONN.Sb`](#def-conn-sb), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-conn-fcs"></a>
**`CONN.Fcs`** (line 87). The marked faces of the polytope y of K: of the type q for each automorphism of q, and of the types of the polytopes x of the smaller subgroups for the arrows.

```lean
structure CONN.Fcs {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (N : ℕ) (K : CONN.Sb q)
  (x : (H : CONN.Sb q) → Nat.card ↥↑H < Nat.card ↥↑K → CONN.Nod N H) (y : CONN.Nod N K) : Type
number of parameters: 7
fields:
  CONN.Fcs.e0 : ↥(PT4.Grp.combAut q) → I → y.V
  CONN.Fcs.e : (H : CONN.Sb q) → (a : CONN.Arr H K) → (x H ⋯).V → y.V
  CONN.Fcs.ρ : (H : CONN.Sb q) → (a : CONN.Arr H K) → PT4.G.Cls y.v → PT4.G.Cls (x H ⋯).v
  CONN.Fcs.r0 : ∀ (g : ↥(PT4.Grp.combAut q)), PT4.Mp.IsRes q y.v (self.e0 g) fun (c : PT4.G.Cls y.v) ↦ g⁻¹ • y.res c
  CONN.Fcs.r1 : ∀ (H : CONN.Sb q) (a : CONN.Arr H K), PT4.Mp.IsRes (x H ⋯).v y.v (self.e H a) (self.ρ H a)
  CONN.Fcs.c1 : ∀ (H : CONN.Sb q) (a : CONN.Arr H K) (c : PT4.G.Cls y.v), (x H ⋯).res (self.ρ H a c) = (↑a)⁻¹ • y.res c
  CONN.Fcs.d0 : ∀ (g g' : ↥(PT4.Grp.combAut q)), g ≠ g' → Disjoint (Set.range (self.e0 g)) (Set.range (self.e0 g'))
  CONN.Fcs.d1 : ∀ (g : ↥(PT4.Grp.combAut q)) (H : CONN.Sb q) (a : CONN.Arr H K),
      Disjoint (Set.range (self.e0 g)) (Set.range (self.e H a))
  CONN.Fcs.d2 : ∀ (i j : (H : CONN.Sb q) × CONN.Arr H K),
      i ≠ j → Disjoint (Set.range (self.e i.fst i.snd)) (Set.range (self.e j.fst j.snd))
  CONN.Fcs.m0 : ∀ (n : ↥(CONN.Nm K)) (g : ↥(PT4.Grp.combAut q)) (i : I), self.e0 (↑n * g) i = ↑(y.s n) (self.e0 g i)
  CONN.Fcs.m1 : ∀ (n : ↥(CONN.Nm K)) (H : CONN.Sb q) (a : CONN.Arr H K) (i : (x H ⋯).V),
      self.e H (n • a) i = ↑(y.s n) (self.e H a i)
constructor:
  CONN.Fcs.mk {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ} {K : CONN.Sb q}
    {x : (H : CONN.Sb q) → Nat.card ↥↑H < Nat.card ↥↑K → CONN.Nod N H} {y : CONN.Nod N K}
    (e0 : ↥(PT4.Grp.combAut q) → I → y.V) (e : (H : CONN.Sb q) → (a : CONN.Arr H K) → (x H ⋯).V → y.V)
    (ρ : (H : CONN.Sb q) → (a : CONN.Arr H K) → PT4.G.Cls y.v → PT4.G.Cls (x H ⋯).v)
    (r0 : ∀ (g : ↥(PT4.Grp.combAut q)), PT4.Mp.IsRes q y.v (e0 g) fun (c : PT4.G.Cls y.v) ↦ g⁻¹ • y.res c)
    (r1 : ∀ (H : CONN.Sb q) (a : CONN.Arr H K), PT4.Mp.IsRes (x H ⋯).v y.v (e H a) (ρ H a))
    (c1 : ∀ (H : CONN.Sb q) (a : CONN.Arr H K) (c : PT4.G.Cls y.v), (x H ⋯).res (ρ H a c) = (↑a)⁻¹ • y.res c)
    (d0 : ∀ (g g' : ↥(PT4.Grp.combAut q)), g ≠ g' → Disjoint (Set.range (e0 g)) (Set.range (e0 g')))
    (d1 :
      ∀ (g : ↥(PT4.Grp.combAut q)) (H : CONN.Sb q) (a : CONN.Arr H K), Disjoint (Set.range (e0 g)) (Set.range (e H a)))
    (d2 :
      ∀ (i j : (H : CONN.Sb q) × CONN.Arr H K),
        i ≠ j → Disjoint (Set.range (e i.fst i.snd)) (Set.range (e j.fst j.snd)))
    (m0 : ∀ (n : ↥(CONN.Nm K)) (g : ↥(PT4.Grp.combAut q)) (i : I), e0 (↑n * g) i = ↑(y.s n) (e0 g i))
    (m1 : ∀ (n : ↥(CONN.Nm K)) (H : CONN.Sb q) (a : CONN.Arr H K) (i : (x H ⋯).V), e H (n • a) i = ↑(y.s n) (e H a i)) :
    CONN.Fcs N K x y
```

Uses: [`CONN.Nm`](#def-conn-nm), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`CONN.Nod`](#def-conn-nod), [`CONN.dm`](#def-conn-dm), [`PT4.Mp.IsRes`](#def-pt4-mp-isres), [`CONN.arrA`](#def-conn-arra), [`PT4.G.Cls`](#def-pt4-g-cls), [`CONN.Arr`](#def-conn-arr), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.Sb`](#def-conn-sb).

### File `Library/MilnorLevels/LevelOneFree.lean`

<a id="def-milnorfibres-levelonefree-main"></a>
**`MilnorFibres.LevelOneFree.Main`** (line 158). The conclusion of Theorem 1.1 at the level one.

```lean
def MilnorFibres.LevelOneFree.Main : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) ↦
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (1 * χ.order + 2) Q) ∧
    ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (1 * χ.order + 2) Q) (s : Bool),
      ∃ (a : MulAction (MILROT.GG cs (1 * χ.order + 2)) (MILROT.VT χ 1)) (h : MILROT.IsRot χ 1 s a),
        MILROT.CpfEquiv χ 1 a (MilnorFibres.LevelOneFree.Main._proof_1 χ s a h) ↥hQ.Lev
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`MILROT.IsRot`](#def-milrot-isrot), [`MILROT.CpfEquiv`](#def-milrot-cpfequiv), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.VT`](#def-milrot-vt), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorLevels/ParabolicShapes.lean`

<a id="def-conn-isflatx"></a>
**`CONN.IsFlatX`** (line 89). X is an intersection of mirrors: the vectors that are orthogonal to the roots in a set S.

```lean
def CONN.IsFlatX : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Prop :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  ∃ S ⊆ F16.roots cs, ∀ (x : B →₀ ℝ), x ∈ X ↔ ∀ β ∈ S, ((F16.CoxeterMatrix.geometricForm M) β) x = 0
```

Uses: [`F16.roots`](#def-f16-roots), [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform).

<a id="def-conn-fl"></a>
**`CONN.Fl`** (line 92). The intersections X ≠ 0, V of mirrors.

```lean
@[reducible] def CONN.Fl : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  { X : Submodule ℝ (B →₀ ℝ) // CONN.IsFlatX cs X ∧ X ≠ ⊥ ∧ X ≠ ⊤ }
```

Uses: [`CONN.IsFlatX`](#def-conn-isflatx).

<a id="def-conn-wx"></a>
**`CONN.WX`** (line 95). W_X: the elements of W that fix X pointwise.

```lean
def CONN.WX : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Subgroup W :=
fun {B W : Type} {M : CoxeterMatrix B} [inst : Group W] (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  { carrier := {w : W | ∀ x ∈ X, ((F16.CoxeterSystem.geometricRepresentation cs) w) x = x},
    mul_mem' := @CONN.WX._proof_1 B W M inst cs X, one_mem' := CONN.WX._proof_2 cs X,
    inv_mem' := @CONN.WX._proof_3 B W M inst cs X }
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation).

<a id="def-conn-xc"></a>
**`CONN.XC`** (line 105). The complexification X_C in the coordinates of the simple roots: the real and the imaginary part are in X.

```lean
def CONN.XC : {B : Type} → Submodule ℝ (B →₀ ℝ) → Set (B → ℂ) :=
fun {B : Type} (X : Submodule ℝ (B →₀ ℝ)) ↦
  {z : B → ℂ | ∃ a ∈ X, ∃ b ∈ X, z = CLFOLDOPP.cv a + Complex.I • CLFOLDOPP.cv b}
```

Uses: [`CLFOLDOPP.cv`](#def-clfoldopp-cv).

<a id="def-conn-qx"></a>
**`CONN.QX`** (line 108). The Milnor fibre of the restriction of Q to X_C.

```lean
def CONN.QX : {B : Type} → MvPolynomial B ℂ → Submodule ℝ (B →₀ ℝ) → Set (B → ℂ) :=
fun {B : Type} (Q : MvPolynomial B ℂ) (X : Submodule ℝ (B →₀ ℝ)) ↦
  {z : B → ℂ | z ∈ CONN.XC X ∧ (MvPolynomial.eval z) Q = 1}
```

Uses: [`CONN.XC`](#def-conn-xc).

<a id="def-conn-gw"></a>
**`CONN.gw`** (line 154). The element (w, ζ) of W × μ_D.

```lean
def CONN.gw : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → (cs : CoxeterSystem M W) → (D : ℕ) → W → ↥(rootsOfUnity D ℂ) → MILROT.GG cs D :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) (w : W) (ζ : ↥(rootsOfUnity D ℂ)) ↦
  (w, ζ)
```

Uses: [`MILROT.GG`](#def-milrot-gg).

<a id="def-conn-parp"></a>
**`CONN.ParP`** (line 178). A polytope for X: its group is N_W(W_X) × μ_D and its shape space is the Milnor fibre of Q on X_C, equivariantly.

```lean
structure CONN.ParP {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (Q : MvPolynomial B ℂ)
  (cs : CoxeterSystem M W) (D N : ℕ) (X : Submodule ℝ (B →₀ ℝ)) : Type 1
number of parameters: 10
fields:
  CONN.ParP.dim : ℕ
  CONN.ParP.V : Type
  CONN.ParP.fin : Fintype self.V
  CONN.ParP.v : self.V → Fin self.dim → ℝ
  CONN.ParP.s : ↥(Subgroup.normalizer ↑(CONN.WX cs X)) × ↥(rootsOfUnity D ℂ) ≃* ↥(PT4.Grp.combAut self.v)
  CONN.ParP.Φ : PT4.G.Cls self.v ≃ₜ ↑(CONN.QX Q X)
  CONN.ParP.big : N < Fintype.card self.V
  CONN.ParP.poly : PU6.IsPolytope self.v
  CONN.ParP.eqv : ∀ (u : ↥(Subgroup.normalizer ↑(CONN.WX cs X))) (ζ : ↥(rootsOfUnity D ℂ)) (c : PT4.G.Cls self.v),
      ↑(self.Φ (self.s (u, ζ) • c)) = ↑↑ζ • (LINEZ.gC cs ↑u) ↑(self.Φ c)
constructor:
  CONN.ParP.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {Q : MvPolynomial B ℂ} {cs : CoxeterSystem M W}
    {D N : ℕ} {X : Submodule ℝ (B →₀ ℝ)} (dim : ℕ) (V : Type) (fin : Fintype V) (v : V → Fin dim → ℝ)
    (s : ↥(Subgroup.normalizer ↑(CONN.WX cs X)) × ↥(rootsOfUnity D ℂ) ≃* ↥(PT4.Grp.combAut v))
    (Φ : PT4.G.Cls v ≃ₜ ↑(CONN.QX Q X)) (big : N < Fintype.card V) (poly : PU6.IsPolytope v)
    (eqv :
      ∀ (u : ↥(Subgroup.normalizer ↑(CONN.WX cs X))) (ζ : ↥(rootsOfUnity D ℂ)) (c : PT4.G.Cls v),
        ↑(Φ (s (u, ζ) • c)) = ↑↑ζ • (LINEZ.gC cs ↑u) ↑(Φ c)) :
    CONN.ParP Q cs D N X
```

Uses: [`CONN.QX`](#def-conn-qx), [`LINEZ.EndV`](#def-linez-endv), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`CONN.WX`](#def-conn-wx), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`LINEZ.gC`](#def-linez-gc), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/MilnorLevels/ShapeFibres.lean`

<a id="def-conn-dimok"></a>
**`CONN.DimOK`** (line 166). The hypothesis on the dimension: d ≥ n + 3, or -1 is not in W and d ≥ 2n.

```lean
def CONN.DimOK : {B W : Type} → [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (d : ℕ) ↦
  Fintype.card B + 3 ≤ d ∨
    (∀ (w : W), ¬∀ (v : B →₀ ℝ), ((F16.CoxeterSystem.geometricRepresentation cs) w) v = -v) ∧ 2 * Fintype.card B ≤ d
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation).

<a id="def-conn-vias"></a>
**`CONN.viaS`** (line 204). W × μ_(mh+2) acts on the space of the realizations through s.

```lean
@[instance_reducible] def CONN.viaS : {G V : Type} →
  [inst : Group G] → {d : ℕ} → {v : V → Fin d → ℝ} → G ≃* ↥(PT4.Grp.combAut v) → MulAction G (PT4.G.Cls v) :=
fun {G V : Type} [Group G] {d : ℕ} {v : V → Fin d → ℝ} (s : G ≃* ↥(PT4.Grp.combAut v)) ↦
  MulAction.compHom (PT4.G.Cls v) s.toMonoidHom
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact).

### File `Library/MilnorSteps/EvenPeriodRetraction.lean`

<a id="def-z3evper-evenconcl"></a>
**`Z3EvPer.EvenConcl`** (line 155). The conclusions of Theorem 6.2 for the map `q`: the form `⟨q, q⟩` is good and has real coefficients; it is positive on the period cone; the map of the complex into the level set is an equivariant homotopy equivalence; and the retraction along the rays exists, is unique and has the printed properties.

```lean
def Z3EvPer.EvenConcl : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {m : ℕ} →
                  F16.IsIrreducible M →
                    2 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} →
                            EXTENDM.IsHolForm cs χ st m Φ' → (B → MvPolynomial B ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') (q : B → MvPolynomial B ℂ) ↦
  ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)),
    (∃ (Q : MvPolynomial B ℝ), (MvPolynomial.map (algebraMap ℝ ℂ)) Q = EVMIL.sqQ M q) ∧
      (∀ z ∈ SETCMP.KC cs χ st m Φ',
          ((MvPolynomial.eval z) (EVMIL.sqQ M q)).im = 0 ∧ 0 < ((MvPolynomial.eval z) (EVMIL.sqQ M q)).re) ∧
        (∃ (f : C(↥(MILROT.KK hM χ hm2 hst hH), ↥hP.Lev)),
            (∀ (x : ↥(MILROT.KK hM χ hm2 hst hH)),
                ↑(f x) = (MvPolynomial.eval ↑x) (EVMIL.sqQ M q) ^ (-(1 / ↑(m * χ.order + 2))) • ↑x) ∧
              MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) f) ∧
          (∀ (x : ↥hP.Lev), ↑x ∈ SETCMP.KC cs χ st m Φ' ↔ ∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) ∧
            (∃! H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev), (∀ (x : ↥hP.Lev), H (0, x) = x) ∧ Z2EVEN.IsRay hP H) ∧
              ∀ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                (∀ (x : ↥hP.Lev), H (0, x) = x) →
                  Z2EVEN.IsRay hP H →
                    (∀ (x : ↥hP.Lev), ↑(H (1, x)) ∈ SETCMP.KC cs χ st m Φ') ∧
                      (∀ (t : ↑unitInterval) (x : ↥hP.Lev), ↑x ∈ SETCMP.KC cs χ st m Φ' → H (t, x) = x) ∧
                        (∀ (g : MILROT.GG cs (m * χ.order + 2)) (t : ↑unitInterval) (x : ↥hP.Lev),
                            H (t, g • x) = g • H (t, x)) ∧
                          ∀ (x : ↥hP.Lev),
                            ∃ (h : MILROT.cjv ↑x ∈ hP.Lev),
                              ∀ (t : ↑unitInterval), ↑(H (t, ⟨MILROT.cjv ↑x, h⟩)) = MILROT.cjv ↑(H (t, x))
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`F16.IsIrreducible`](#def-f16-isirreducible), [`EVMIL.sqQ`](#def-evmil-sqq), [`FUSSPL.Fw`](#def-fusspl-fw), [`MILROT.GG`](#def-milrot-gg), [`MILROT.KK`](#def-milrot-kk), [`EXTENDM.IsHolForm`](#def-extendm-isholform), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`Z2EVEN.IsRay`](#def-z2even-isray), [`CLCHART.VC`](#def-clchart-vc), [`MILROT.IsGood`](#def-milrot-isgood), [`SETCMP.KC`](#def-setcmp-kc), [`MILROT.IsGHE`](#def-milrot-isghe), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.cjv`](#def-milrot-cjv), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorSteps/EvenRetraction.lean`

<a id="def-z2even-isray"></a>
**`Z2EVEN.IsRay`** (line 112). The property of the homotopy.

```lean
def Z2EVEN.IsRay : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {q : B → MvPolynomial B ℂ} →
                {D : ℕ} →
                  {P : MvPolynomial B ℂ} → (hP : MILROT.IsGood cs D P) → C(↑unitInterval × ↥hP.Lev, ↥hP.Lev) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {q : B → MvPolynomial B ℂ} {D : ℕ} {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P)
    (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)) ↦
  ∀ (t : ↑unitInterval) (x : ↥hP.Lev),
    ∃ (ν : ℝ),
      0 < ν ∧
        ∀ (i : B),
          (MvPolynomial.eval ↑(H (t, x))) (q i) =
            ↑ν * (↑((MvPolynomial.eval ↑x) (q i)).re + ↑((1 - ↑t) * ((MvPolynomial.eval ↑x) (q i)).im) * Complex.I)
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`MILROT.GG`](#def-milrot-gg), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.instGroupGG`](#def-milrot-instgroupgg).

### File `Library/MilnorSteps/ExplicitSdr.lean`

<a id="def-plf5-iscopy"></a>
**`PLF5.IsCopy`** (line 221). `X` contains an equivariant copy of `A` as a closed subset that is a strong equivariant deformation retract.

```lean
def PLF5.IsCopy : {G A X : Type} →
  [inst : Group G] → [TopologicalSpace A] → [TopologicalSpace X] → [MulAction G X] → (G → A → A) → Prop :=
fun {G A X : Type} [Group G] [TopologicalSpace A] [TopologicalSpace X] [MulAction G X] (aA : G → A → A) ↦
  ∃ (ι : C(A, X)),
    Topology.IsClosedEmbedding ⇑ι ∧
      (∀ (g : G) (t : A), ι (aA g t) = g • ι t) ∧
        ∃ (H : C(↑unitInterval × X, X)),
          (∀ (x : X), H (0, x) = x) ∧
            (∀ (x : X), H (1, x) ∈ Set.range ⇑ι) ∧
              (∀ (s : ↑unitInterval) (t : A), H (s, ι t) = ι t) ∧
                ∀ (g : G) (s : ↑unitInterval) (x : X), H (s, g • x) = g • H (s, x)
```

### File `Library/MilnorSteps/FacetBasis.lean`

<a id="def-z3per-ispr"></a>
**`Z3Per.IsPR`** (line 104). `Φ'` (the inverse of the map `Ψ` of the paper) is a period map, and near each regular point the flat coordinates of the fan are a frame of REAL flat functions.

```lean
structure Z3Per.IsPR {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ))
  (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) : Prop
number of parameters: 13
fields:
  Z3Per.IsPR.hol : EXTENDM.IsHolForm cs χ st m Φ'
  Z3Per.IsPR.real : Z3Flat.IsRl cs χ m R
  Z3Per.IsPR.perR : ∀ (e : ↑(CLCHART.Reg cs)) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W)
      (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x : B → ℤ × B),
      VIII11M.Fct χ st m C y f A →
        VIII11M.Enu χ st m C x →
          (∃ (w : B → ℂ), HOLM.FlatCo cs χ st m C y A x (Φ' ↑e) w) →
            ∃ (g : (B → ℂ) → B → ℂ),
              ORTHM.IsFramem cs χ m g e ∧
                (∀ (i : B), (fun (z : B → ℂ) ↦ g z i) ∈ R e) ∧
                  ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
                    ∀ (w : B → ℂ), HOLM.FlatCo cs χ st m C y A x (Φ' ↑e') w → w = g (CLFOLDOPP.vc cs ↑e')
constructor:
  Z3Per.IsPR.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
    {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hol : EXTENDM.IsHolForm cs χ st m Φ') (real : Z3Flat.IsRl cs χ m R)
    (perR :
      ∀ (e : ↑(CLCHART.Reg cs)) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ))))
        (x : B → ℤ × B),
        VIII11M.Fct χ st m C y f A →
          VIII11M.Enu χ st m C x →
            (∃ (w : B → ℂ), HOLM.FlatCo cs χ st m C y A x (Φ' ↑e) w) →
              ∃ (g : (B → ℂ) → B → ℂ),
                ORTHM.IsFramem cs χ m g e ∧
                  (∀ (i : B), (fun (z : B → ℂ) ↦ g z i) ∈ R e) ∧
                    ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
                      ∀ (w : B → ℂ), HOLM.FlatCo cs χ st m C y A x (Φ' ↑e') w → w = g (CLFOLDOPP.vc cs ↑e')) :
    Z3Per.IsPR cs χ st m R Φ'
```

Uses: [`VIII11M.Enu`](#def-viii11m-enu), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`Z3Flat.IsRl`](#def-z3flat-isrl), [`CLCHART.Reg`](#def-clchart-reg), [`EXTENDM.IsHolForm`](#def-extendm-isholform), [`HOLM.FlatCo`](#def-holm-flatco), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`ORTHM.IsFramem`](#def-orthm-isframem), [`VIII11M.Fct`](#def-viii11m-fct), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc).

<a id="def-z3per-ch"></a>
**`Z3Per.Ch`** (line 417). The open chamber `C`, as a set of points of `V_ℂ`.

```lean
def Z3Per.Ch : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  {e : CLCHART.VC cs | e.2 = 0 ∧ ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) (CLFOLDOPP.vc cs e)).re}
```

Uses: [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`CLCHART.VC`](#def-clchart-vc), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-z3per-c1o"></a>
**`Z3Per.C1o`** (line 420). The open cone `C_1(A)°` over the facet `A` of the first copy.

```lean
def Z3Per.C1o : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  {z : CLCHART.VC cs |
    ∃ (ψ : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
      (∀ a ∈ A, 0 < ψ a) ∧ z = (CLCHART.toVC cs) (∑ a ∈ A, ψ a • VIII11M.rv χ m false a)}
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`VIII11M.rv`](#def-viii11m-rv), [`CLCHART.toVC`](#def-clchart-tovc), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc).

### File `Library/MilnorSteps/LemSigclosed.lean`

<a id="def-z3flat-issector"></a>
**`Z3Flat.IsSector`** (line 284). A SECTOR at `z` for a number `e` of modulus one, in a small ball: a component of the set of the `x` near `z` with `Re (e b(x)) ≠ 0` for all roots `b` with `b(z) = 0`.

```lean
def Z3Flat.IsSector : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → (B → ℂ) → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (z : B → ℂ) (S : Set (B → ℂ)) ↦
  ∃ (e : ℂ) (r : ℝ) (x₀ : B → ℂ),
    ‖e‖ = 1 ∧
      0 < r ∧
        (∀ x ∈ Metric.ball z r, ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) z ≠ 0 → (CLFOLDOPP.pr M b) x ≠ 0) ∧
          x₀ ∈
              {x : B → ℂ |
                x ∈ Metric.ball z r ∧
                  ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) z = 0 → (e * (CLFOLDOPP.pr M b) x).re ≠ 0} ∧
            S =
              connectedComponentIn
                {x : B → ℂ |
                  x ∈ Metric.ball z r ∧
                    ∀ b ∈ F16.roots cs, (CLFOLDOPP.pr M b) z = 0 → (e * (CLFOLDOPP.pr M b) x).re ≠ 0}
                x₀
```

Uses: [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`F16.roots`](#def-f16-roots).

<a id="def-z3flat-isrl"></a>
**`Z3Flat.IsRl`** (line 383). `R` IS THE REAL STRUCTURE `𝒮_ℝ`: `R e` is the set of the germs at the regular point `e` of the real flat functions.

```lean
structure Z3Flat.IsRl {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) : Prop
number of parameters: 11
fields:
  Z3Flat.IsRl.form : HREALM.IsRealFormm cs χ m R
  Z3Flat.IsRl.span : ∃ (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ),
      F8.IsFundamentalWeights M ω ∧ ORTHM.IsEdgeBasism cs χ m ω p ∧ FLOWM.SpanOn cs (ODDPLAN.uS χ m) p R
constructor:
  Z3Flat.IsRl.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)}
    (form : HREALM.IsRealFormm cs χ m R)
    (span :
      ∃ (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ),
        F8.IsFundamentalWeights M ω ∧ ORTHM.IsEdgeBasism cs χ m ω p ∧ FLOWM.SpanOn cs (ODDPLAN.uS χ m) p R) :
    Z3Flat.IsRl cs χ m R
```

Uses: [`FLOWM.SpanOn`](#def-flowm-spanon), [`CLCHART.Reg`](#def-clchart-reg), [`ORTHM.IsEdgeBasism`](#def-orthm-isedgebasism), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`F8.IsFundamentalWeights`](#def-f8-isfundamentalweights), [`ODDPLAN.uS`](#def-oddplan-us), [`HREALM.IsRealFormm`](#def-hrealm-isrealformm).

<a id="def-z3flat-rlon"></a>
**`Z3Flat.RlOn`** (line 472). `f` is a real flat function on `S`.

```lean
def Z3Flat.RlOn : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → ℕ → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → Set (B → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (S : Set (B → ℂ)) (f : (B → ℂ) → ℂ) ↦
  (∀ z ∈ S, SOLM.IsSolm cs χ m f z) ∧ ∀ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e ∈ S → f ∈ R e
```

Uses: [`SOLM.IsSolm`](#def-solm-issolm), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLCHART.Reg`](#def-clchart-reg), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc).

<a id="def-z3flat-rlim"></a>
**`Z3Flat.RLim`** (line 475). All real flat functions on `S` have a real limit at `x`.

```lean
def Z3Flat.RLim : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → ℕ → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → (B → ℂ) → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (x : B → ℂ) (S : Set (B → ℂ)) ↦
  ∀ (f : (B → ℂ) → ℂ), Z3Flat.RlOn cs χ m R S f → ∃ (y : ℝ), Filter.Tendsto f (nhdsWithin x S) (nhds ↑y)
```

Uses: [`Z3Flat.RlOn`](#def-z3flat-rlon), [`CLCHART.Reg`](#def-clchart-reg), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc).

<a id="def-z3flat-sig"></a>
**`Z3Flat.Sig`** (line 478). **def:Sig**: the points `x` such that for one sector at `x` all real flat functions on this sector have a real limit at `x`.

```lean
def Z3Flat.Sig : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) ↦
  {x : B → ℂ | ∃ (S : Set (B → ℂ)), Z3Flat.IsSector cs x S ∧ Z3Flat.RLim cs χ m R x S}
```

Uses: [`Z3Flat.IsSector`](#def-z3flat-issector), [`CLCHART.Reg`](#def-clchart-reg), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`Z3Flat.RLim`](#def-z3flat-rlim).

### File `Library/MilnorSteps/MainLevels.lean`

<a id="def-plz1m-unit-main"></a>
**`PLZ1M.UNIT_MAIN`** (line 37). The proposition that `PLZ1M.main_thm` proves.

```lean
def PLZ1M.UNIT_MAIN : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      2 ≤ m →
        (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
          ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
            ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
              MILROT.CpfEquiv χ m a h.inv ↥hQ.Lev
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`F16.IsIrreducible`](#def-f16-isirreducible), [`MILROT.IsRot`](#def-milrot-isrot), [`MILROT.CpfEquiv`](#def-milrot-cpfequiv), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.VT`](#def-milrot-vt), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorSteps/OddPositiveSigma.lean`

<a id="def-plz1s-oddtype"></a>
**`PLZ1S.OddType`** (line 133). The Gram matrices of the types in thm:oddpos.

```lean
inductive PLZ1S.OddType : (B : Type) → (B → B → ℝ) → Prop
number of parameters: 0
constructors:
PLZ1S.OddType.A : ∀ (n : ℕ), 1 ≤ n → PLZ1S.OddType (Fin n) (THMRED.gramOf (CoxeterMatrix.A n))
PLZ1S.OddType.B : ∀ (n : ℕ), 2 ≤ n → PLZ1S.OddType (Fin n) (THMRED.gramOf (CoxeterMatrix.B n))
PLZ1S.OddType.D : ∀ (n : ℕ), 4 ≤ n → PLZ1S.OddType (Fin n) fun (i j : Fin n) ↦ ↑(CartanMatrix.D n i j)
PLZ1S.OddType.H3 : PLZ1S.OddType (Fin 3) (THMRED.gramOf CoxeterMatrix.H₃)
PLZ1S.OddType.I2 : ∀ (s : ℕ), 1 ≤ s → PLZ1S.OddType (Fin 2) (THMRED.gramOf (CoxeterMatrix.I s))
```

Uses: [`THMRED.gramOf`](#def-thmred-gramof).

<a id="def-plz1s-unit-oddsig"></a>
**`PLZ1S.UNIT_ODDSIG`** (line 141). The statement of thm:oddpos with the set of the print.

```lean
def PLZ1S.UNIT_ODDSIG : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] [Nonempty B] (M : CoxeterMatrix B) [inst_3 : Group W]
  [inst_4 : Finite W] (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      Odd m →
        ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)),
          Z3Flat.IsRl cs χ m R →
            ∀ (E : Type) [inst_5 : NormedAddCommGroup E] [inst_6 : InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
              (Φ : Set E) (a : B → E),
              SETCMP.IsGram M a →
                FOLDU.IsRootSystem Φ →
                  FOLDU.IsSimpleSystem Φ a →
                    FOLDU.Irred (FOLDU.reflGroup Φ) →
                      (PLZ1S.OddType B fun (i j : B) ↦ inner ℝ (a i) (a j)) →
                        ∃ (P : E × E → ℂ),
                          THMRED.IsForm ⊤ (m * χ.order + 2) P ∧
                            (∀ g ∈ FOLDU.reflGroup Φ, ∀ (z : E × E), P (g z.1, g z.2) = P z) ∧
                              ∀ x ∈ Z3Flat.Sig cs χ m R, x ≠ 0 → 0 < (P ((SETCMP.TC a) x)).re
```

Uses: [`F16.IsIrreducible`](#def-f16-isirreducible), [`SETCMP.TC`](#def-setcmp-tc), [`THMRED.IsForm`](#def-thmred-isform), [`FOLDU.IsRootSystem`](#def-foldu-isrootsystem), [`Z3Flat.Sig`](#def-z3flat-sig), [`Z3Flat.IsRl`](#def-z3flat-isrl), [`CLCHART.Reg`](#def-clchart-reg), [`SETCMP.IsGram`](#def-setcmp-isgram), [`F16.Bicolouring`](#def-f16-bicolouring), [`FOLDU.Irred`](#def-foldu-irred), [`CLCHART.VC`](#def-clchart-vc), [`FOLDU.IsSimpleSystem`](#def-foldu-issimplesystem), [`PLZ1S.OddType`](#def-plz1s-oddtype), [`F16.Bicolouring.order`](#def-f16-bicolouring-order), [`FOLDU.reflGroup`](#def-foldu-reflgroup).

### File `Library/MilnorSteps/OddRetraction.lean`

<a id="def-plf5-sdrat"></a>
**`PLF5.SdrAt`** (line 44). The statement for one group, one colouring and one level: good forms exist, both rotation actions exist, and for EACH good form `Q` and each of the two signs the fibre `{Q = 1}` contains a `W × μ_D`-equivariant copy of the complex as a closed strong equivariant deformation retract.

```lean
def PLF5.SdrAt : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs (m * χ.order + 2) Q) ∧
    (∀ (s : Bool), ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)), MILROT.IsRot χ m s a) ∧
      ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool)
        (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
        PLF5.IsCopy fun (g : MILROT.GG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)) ↦ g • t
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`MILROT.IsRot`](#def-milrot-isrot), [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord), [`PLF5.IsCopy`](#def-plf5-iscopy), [`MILROT.instFintypeVT`](#def-milrot-instfintypevt), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](#def-hxp3t95ht-r), [`MILROT.VT`](#def-milrot-vt), [`N3REC.ractR`](#def-n3rec-ractr), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.Kx`](#def-milrot-kx), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-plf5-unit-sdrodd"></a>
**`PLF5.UNIT_SDRODD`** (line 84). The proposition that `PLF5.unit_sdrodd` proves.

```lean
def PLF5.UNIT_SDRODD : Prop :=
∀ (m : ℕ),
  Odd m →
    3 ≤ m →
      (∀ (n : ℕ),
          1 ≤ n →
            ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.A n) W)
              (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
        (∀ (n : ℕ),
            2 ≤ n →
              ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W)
                (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
          (∀ (n : ℕ),
              4 ≤ n →
                ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (TYPED.coxD n) W)
                  (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
            (∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem CoxeterMatrix.H₃ W)
                (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m) ∧
              ∀ (s : ℕ),
                1 ≤ s →
                  ∀ (W : Type) [inst : Group W] [inst_1 : Finite W] (cs : CoxeterSystem (CoxeterMatrix.I s) W)
                    (χ : F16.Bicolouring cs), PLF5.SdrAt cs χ m
```

Uses: [`PLF5.SdrAt`](#def-plf5-sdrat), [`TYPED.coxD`](#def-typed-coxd), [`F16.Bicolouring`](#def-f16-bicolouring).

### File `Library/MilnorSteps/ParkingSystemTools.lean`

<a id="def-paperp-rott"></a>
**`PaperP.rotT`** (line 49). A permutation of the lists of `m + 2` elements of a group. With `u = c v_last c⁻¹` it takes `(v_0, v_1, …, v_last)` to `(u v_0 u⁻¹, u, v_1, …)`.

```lean
def PaperP.rotT : {G : Type} → [Group G] → G → {m : ℕ} → Equiv.Perm (Fin (m + 2) → G) :=
fun {G : Type} [Group G] (c : G) {m : ℕ} ↦
  {
    toFun := fun (v : Fin (m + 2) → G) ↦
      Fin.cons (c * v (Fin.last (m + 1)) * c⁻¹ * v 0 * (c * v (Fin.last (m + 1)) * c⁻¹)⁻¹)
        (Fin.cons (c * v (Fin.last (m + 1)) * c⁻¹) fun (i : Fin m) ↦ v i.succ.castSucc),
    invFun := fun (v : Fin (m + 2) → G) ↦
      Fin.cons ((v 1)⁻¹ * v 0 * v 1) (Fin.snoc (fun (i : Fin m) ↦ v i.succ.succ) (c⁻¹ * v 1 * c)),
    left_inv := PaperP.rotT._proof_2 c, right_inv := PaperP.rotT._proof_3 c }
```

<a id="def-paperp-rmul"></a>
**`PaperP.rmul`** (line 70). Right multiplication of a set by an element.

```lean
def PaperP.rmul : {G : Type} → [Group G] → Set G → G → Set G :=
fun {G : Type} [Group G] (C : Set G) (x : G) ↦ {g : G | ∃ t ∈ C, g = t * x}
```

<a id="def-paperp-rot"></a>
**`PaperP.rot`** (line 83). **the rotation** `g (C; v_0, .., v_k) = (C b⁻¹; b v_0 b⁻¹, b, v_1, .., v_(k-1))`, `b = c v_k c⁻¹`, `k = m + 1`, as a permutation of all pairs.

```lean
def PaperP.rot : {G : Type} → [Group G] → G → {m : ℕ} → Equiv.Perm (Set G × (Fin (m + 2) → G)) :=
fun {G : Type} [Group G] (c : G) {m : ℕ} ↦
  {
    toFun := fun (a : Set G × (Fin (m + 2) → G)) ↦
      (PaperP.rmul a.1 ((List.ofFn (Fin.init a.2)).prod * c⁻¹), (PaperP.rotT c) a.2),
    invFun := fun (a : Set G × (Fin (m + 2) → G)) ↦
      (PaperP.rmul a.1 ((List.ofFn (Fin.init ((Equiv.symm (PaperP.rotT c)) a.2))).prod * c⁻¹)⁻¹,
        (Equiv.symm (PaperP.rotT c)) a.2),
    left_inv := PaperP.rot._proof_1 c, right_inv := PaperP.rot._proof_2 c }
```

Uses: [`PaperP.rmul`](#def-paperp-rmul), [`PaperP.rotT`](#def-paperp-rott).

<a id="def-paperp-lact"></a>
**`PaperP.lact`** (line 104). Left multiplication on the coset.

```lean
def PaperP.lact : {G : Type} → [Group G] → G → {k : ℕ} → Equiv.Perm (Set G × (Fin k → G)) :=
fun {G : Type} [Group G] (w : G) {k : ℕ} ↦
  { toFun := fun (a : Set G × (Fin k → G)) ↦ ({g : G | ∃ t ∈ a.1, g = w * t}, a.2),
    invFun := fun (a : Set G × (Fin k → G)) ↦ ({g : G | ∃ t ∈ a.1, g = w⁻¹ * t}, a.2),
    left_inv := PaperP.lact._proof_1 w, right_inv := PaperP.lact._proof_2 w }
```

<a id="def-paperp-issys"></a>
**`PaperP.IsSys`** (line 198). A system of degree `D`: a homogeneous map `T : V → V` of degree `D` over `ℂ` that commutes with `W` and has the only zero `0`.

```lean
def PaperP.IsSys : {n : ℕ} →
  Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → Prop :=
fun {n : ℕ} (W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) (D : ℕ)
    (T : Fin n → MvPolynomial (Fin n) ℂ) ↦
  T ∈ GSTRONG.HomW W D ∧ ∀ (x : Fin n → ℂ), (∀ (i : Fin n), (MvPolynomial.eval x) (T i) = 0) → x = 0
```

Uses: [`GSTRONG.HomW`](#def-gstrong-homw).

<a id="def-paperp-reduced"></a>
**`PaperP.Reduced`** (line 202). reduced: each fixed point is simple, that is, `1` is not an eigenvalue of `dT(x)`.

```lean
def PaperP.Reduced : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → Prop :=
fun {n : ℕ} (T : Fin n → MvPolynomial (Fin n) ℂ) ↦
  ∀ x ∈ ComplexParking.VT T,
    ∀ (u : Fin n → ℂ),
      (Matrix.of fun (i j : Fin n) ↦ (MvPolynomial.eval x) ((MvPolynomial.pderiv j) (T i))).mulVec u = u → u = 0
```

Uses: [`ComplexParking.VT`](#def-complexparking-vt).

<a id="def-paperp-omr"></a>
**`PaperP.omR`** (line 208). `ω = exp(2 π i / (k h))`, `k = m + 1`, `h` the order of `c`.

```lean
def PaperP.omR : {n : ℕ} → {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} → ↥W → ℕ → ℂ :=
fun {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (c : ↥W) (m : ℕ) ↦
  Complex.exp (2 * ↑Real.pi * Complex.I / (↑(m + 1) * ↑(orderOf c)))
```

<a id="def-paperp-isor"></a>
**`PaperP.IsoR`** (line 211). A bijection `V^T → Park_c(k)`, `k = m + 1`, that commutes with `W` and carries the multiplication by `ω` to `g`.

```lean
def PaperP.IsoR : {n : ℕ} →
  {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} →
    ↥W → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → Prop :=
fun {n : ℕ} {W : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))} (c : ↥W) (m : ℕ)
    (T : Fin n → MvPolynomial (Fin n) ℂ) ↦
  ∃ (Φ : (Fin n → ℂ) → Set ↥W × (Fin (m + 2) → ↥W)),
    Set.BijOn Φ (ComplexParking.VT T) (C86.RPark W c (m + 1)) ∧
      (∀ (w : ↥W),
          ∀ x ∈ ComplexParking.VT T,
            (C86.cM W w).mulVec x ∈ ComplexParking.VT T ∧ Φ ((C86.cM W w).mulVec x) = (PaperP.lact w) (Φ x)) ∧
        ∀ x ∈ ComplexParking.VT T,
          PaperP.omR c m • x ∈ ComplexParking.VT T ∧ Φ (PaperP.omR c m • x) = (PaperP.rot c) (Φ x)
```

Uses: [`C86.RPark`](#def-c86-rpark), [`PaperP.rot`](#def-paperp-rot), [`PaperP.lact`](#def-paperp-lact), [`ComplexParking.VT`](#def-complexparking-vt), [`C86.cM`](#def-c86-cm), [`PaperP.omR`](#def-paperp-omr).

### File `Library/MilnorSteps/RealLevelSets.lean`

<a id="def-pldih-dg"></a>
**`PLDIH.DG`** (line 44). The group `W × D_{2D}`; `DihedralGroup D` has order `2D`.

```lean
@[reducible] def PLDIH.DG : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℕ → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (_cs : CoxeterSystem M W) (D : ℕ) ↦ W × DihedralGroup D
```

<a id="def-pldih-isdih"></a>
**`PLDIH.IsDih`** (line 362). `a` is the action of `W × D_{2D}` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points, `r` acts as the rotation `R` (`s = true`) or as `R⁻¹` (`s = false`), and the reflection `sr 0` acts as `S₁ = R^(D-m) S`, where `S` is the reflection automorphism `R3EVEN.fuS`; the action maps faces to faces.

```lean
structure PLDIH.IsDih {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (m : ℕ) (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)) : Prop
number of parameters: 11
fields:
  PLDIH.IsDih.W : ∀ (w : W) (v : MILROT.VT χ m), MILROT.vv (SMul.smul (w, 1) v) = R3EVEN.fuAct cs w (MILROT.vv v)
  PLDIH.IsDih.R : ∀ (v : MILROT.VT χ m),
      if s = true then MILROT.vv (SMul.smul (1, DihedralGroup.r 1) v) = R3EVEN.fuR χ m (MILROT.vv v)
      else R3EVEN.fuR χ m (MILROT.vv (SMul.smul (1, DihedralGroup.r 1) v)) = MILROT.vv v
  PLDIH.IsDih.S : ∀ (v : MILROT.VT χ m),
      MILROT.vv (SMul.smul (1, DihedralGroup.sr 0) v) =
        (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (MILROT.vv v))
  PLDIH.IsDih.inv : ∀ (g : PLDIH.DG cs (m * χ.order + 2)),
      ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m
constructor:
  PLDIH.IsDih.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {s : Bool} {a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)} :
    (∀ (w : W) (v : MILROT.VT χ m), MILROT.vv (SMul.smul (w, 1) v) = R3EVEN.fuAct cs w (MILROT.vv v)) →
      ∀
        (R :
          ∀ (v : MILROT.VT χ m),
            if s = true then MILROT.vv (SMul.smul (1, DihedralGroup.r 1) v) = R3EVEN.fuR χ m (MILROT.vv v)
            else R3EVEN.fuR χ m (MILROT.vv (SMul.smul (1, DihedralGroup.r 1) v)) = MILROT.vv v)
        (S :
          ∀ (v : MILROT.VT χ m),
            MILROT.vv (SMul.smul (1, DihedralGroup.sr 0) v) =
              (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (MILROT.vv v)))
        (inv :
          ∀ (g : PLDIH.DG cs (m * χ.order + 2)), ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m),
        PLDIH.IsDih χ m s a
```

Uses: [`R3EVEN.fuS`](#def-r3even-fus), [`R3EVEN.fuR`](#def-r3even-fur), [`MILROT.vv`](#def-milrot-vv), [`F16.Bicolouring`](#def-f16-bicolouring), [`R3EVEN.fuAct`](#def-r3even-fuact), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`MILROT.VT`](#def-milrot-vt), [`MILROT.Kx`](#def-milrot-kx), [`PLDIH.DG`](#def-pldih-dg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-pldih-iscj"></a>
**`PLDIH.IsCj`** (line 370). `a` is the action of `W × D_{2D}` on `V_ℂ` in which `W` acts linearly, `r` as the scalar `exp(2πi/D)` and `sr 0` as complex conjugation.

```lean
structure PLDIH.IsCj {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ)
  (a : MulAction (PLDIH.DG cs D) (B → ℂ)) : Prop
number of parameters: 8
fields:
  PLDIH.IsCj.W : ∀ (w : W) (z : B → ℂ), SMul.smul (w, 1) z = (LINEZ.gC cs w) z
  PLDIH.IsCj.R : ∀ (z : B → ℂ), SMul.smul (1, DihedralGroup.r 1) z = Complex.exp (2 * ↑Real.pi * Complex.I / ↑D) • z
  PLDIH.IsCj.S : ∀ (z : B → ℂ) (i : B), SMul.smul (1, DihedralGroup.sr 0) z i = (starRingEnd ℂ) (z i)
constructor:
  PLDIH.IsCj.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {D : ℕ}
    {a : MulAction (PLDIH.DG cs D) (B → ℂ)} :
    (∀ (w : W) (z : B → ℂ), SMul.smul (w, 1) z = (LINEZ.gC cs w) z) →
      ∀ (R : ∀ (z : B → ℂ), SMul.smul (1, DihedralGroup.r 1) z = Complex.exp (2 * ↑Real.pi * Complex.I / ↑D) • z)
        (S : ∀ (z : B → ℂ) (i : B), SMul.smul (1, DihedralGroup.sr 0) z i = (starRingEnd ℂ) (z i)), PLDIH.IsCj cs D a
```

Uses: [`LINEZ.EndV`](#def-linez-endv), [`LINEZ.gC`](#def-linez-gc), [`PLDIH.DG`](#def-pldih-dg).

<a id="def-pldih-unit-dihev"></a>
**`PLDIH.UNIT_DIHEV`** (line 555). The proposition that `PLDIH.dihev` proves.

```lean
def PLDIH.UNIT_DIHEV : Prop :=
∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      Even m →
        2 ≤ m →
          ∃ (q : B → MvPolynomial B ℂ),
            (∀ (i : B), (q i).IsHomogeneous ((m * χ.order + 2) / 2)) ∧
              (∀ (w : W) (z : B → ℂ),
                  (fun (i : B) ↦ (MvPolynomial.eval ((LINEZ.gC cs w) z)) (q i)) =
                    (LINEZ.gC cs w) fun (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
                (∀ (v : B → ℝ) (i : B), ((MvPolynomial.eval fun (j : B) ↦ ↑(v j)) (q i)).im = 0) ∧
                  (∀ (z : B → ℂ), (∀ (i : B), (MvPolynomial.eval z) (q i) = 0) ↔ z = 0) ∧
                    ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (AC :
                      MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
                      PLDIH.IsCj cs (m * χ.order + 2) AC ∧
                        ∃ (AY : MulAction (PLDIH.DG cs (m * χ.order + 2)) ↥hP.Lev),
                          (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev), ↑(SMul.smul g x) = SMul.smul g ↑x) ∧
                            (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev),
                                (∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) →
                                  ∀ (i : B), ((MvPolynomial.eval ↑(SMul.smul g x)) (q i)).im = 0) ∧
                              (∃ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                                  (∀ (x : ↥hP.Lev), H (0, x) = x) ∧
                                    (∀ (x : ↥hP.Lev) (i : B), ((MvPolynomial.eval ↑(H (1, x))) (q i)).im = 0) ∧
                                      (∀ (t : ↑unitInterval) (x : ↥hP.Lev),
                                          (∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0) → H (t, x) = x) ∧
                                        ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : ↑unitInterval) (x : ↥hP.Lev),
                                          H (t, SMul.smul g x) = SMul.smul g (H (t, x))) ∧
                                (∀ (s : Bool),
                                    ∃ (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)),
                                      PLDIH.IsDih χ m s a) ∧
                                  ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m))
                                    (h : PLDIH.IsDih χ m s a),
                                    (∃ (e :
                                        HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ
                                          { x : ↥hP.Lev // ∀ (i : B), ((MvPolynomial.eval ↑x) (q i)).im = 0 }),
                                        ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                          ↑(e (g • t)) = SMul.smul g ↑(e t)) ∧
                                      N3REC.GEquiv (PLDIH.DG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m))
                                          ↥hP.Lev ∧
                                        ∃ (hN : MILROT.IsGood cs (m * χ.order + 2) (-EVMIL.sqQ M q)),
                                          (∀ (z : B → ℂ),
                                              (MvPolynomial.eval (MILROT.cjv z)) (-EVMIL.sqQ M q) =
                                                (starRingEnd ℂ) ((MvPolynomial.eval z) (-EVMIL.sqQ M q))) ∧
                                            ¬∃ (f : C(HXP3T95HT.R (MILROT.Kx χ m), ↥hN.Lev)),
                                                ∀ (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                                  ↑(f ((1, DihedralGroup.sr 0) • t)) = MILROT.cjv ↑(f t)
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`N3REC.GEquiv`](#def-n3rec-gequiv), [`F16.IsIrreducible`](#def-f16-isirreducible), [`LINEZ.EndV`](#def-linez-endv), [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord), [`EVMIL.sqQ`](#def-evmil-sqq), [`PLDIH.IsCj`](#def-pldih-iscj), [`MILROT.instFintypeVT`](#def-milrot-instfintypevt), [`MILROT.GG`](#def-milrot-gg), [`LINEZ.gC`](#def-linez-gc), [`PLDIH.IsDih`](#def-pldih-isdih), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](#def-hxp3t95ht-r), [`MILROT.VT`](#def-milrot-vt), [`N3REC.ractR`](#def-n3rec-ractr), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.cjv`](#def-milrot-cjv), [`MILROT.Kx`](#def-milrot-kx), [`PLDIH.DG`](#def-pldih-dg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/BiUnionMapAtomEmb.lean`

<a id="def-fussred-cop"></a>
**`FUSSRED.Cop`** (line 31). A vertex `vx` of `V` in the copy `cp`.

```lean
structure FUSSRED.Cop (κ V : Type) : Type
number of parameters: 2
fields:
  FUSSRED.Cop.cp : κ
  FUSSRED.Cop.vx : V
constructor:
  FUSSRED.Cop.mk {κ V : Type} (cp : κ) (vx : V) : FUSSRED.Cop κ V
```

<a id="def-fussred-cop-linearorder"></a>
**`FUSSRED.Cop.linearOrder`** (line 38). A linear order on `Cop κ V` (any order would do); a local instance.

```lean
@[instance_reducible] def FUSSRED.Cop.linearOrder : (κ V : Type) → LinearOrder (FUSSRED.Cop κ V) :=
fun (κ V : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`FUSSRED.Cop`](#def-fussred-cop).

<a id="def-fussred-s12"></a>
**`FUSSRED.S12`** (line 51). Two maps of the labels, with `D = mh + 2` and the maps `R` and `S` of the labels: `R^(D-m) S` for `false` and `R^(D-m+1) S` for `true`.

```lean
def FUSSRED.S12 : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (x : Bool) ↦
  match (motive := Bool → FUSS.FussVtx B → FUSS.FussVtx B) x with
  | false => fun (v : FUSS.FussVtx B) ↦ (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m v)
  | true => fun (v : FUSS.FussVtx B) ↦ (R3EVEN.fuR χ m)^[m * χ.order + 2 - m + 1] (R3EVEN.fuS χ m v)
```

Uses: [`R3EVEN.fuS`](#def-r3even-fus), [`R3EVEN.fuR`](#def-r3even-fur), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/ColOmOther.lean`

<a id="def-fusspl-fw"></a>
**`FUSSPL.Fw`** (line 38). `F_t ∈ W`, `t ∈ ℤ`: `F_0 = 1`, `F_(t+1) = F_t c_t`, with `c_t = c_K` for even `t` and `c_t = c_J` for odd `t` (`K` colour `false`, `J` colour `true`).

```lean
def FUSSPL.Fw : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) ↦
  (χ.prod false * χ.prod true) ^ (t / 2) * if t % 2 = 0 then 1 else χ.prod false
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod).

<a id="def-fusspl-ispl"></a>
**`FUSSPL.IsPl`** (line 43). A PLACE `(t, i)`: a time `t ∈ ℤ` and a node `i`, in `K` for even `t` and in `J` for odd `t`.

```lean
def FUSSPL.IsPl : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : ℤ × B) ↦
  χ.colour x.2 = decide (x.1 % 2 = 1)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-fusspl-dv"></a>
**`FUSSPL.dv`** (line 46). `d_x = F_t α_i`.

```lean
def FUSSPL.dv : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ x.1)) (F16.simpleRoot x.2)
```

Uses: [`FUSSPL.Fw`](#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-fusspl-lv"></a>
**`FUSSPL.lv`** (line 50). `l_x = F_t ω_i`, `ω_i` the fundamental weight.

```lean
def FUSSPL.lv : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : ℤ × B) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ x.1)) (TWM.fundW M x.2)
```

Uses: [`FUSSPL.Fw`](#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`TWM.fundW`](#def-twm-fundw).

<a id="def-fusspl-sgv"></a>
**`FUSSPL.sgv`** (line 55). `(-1)^n y`.

```lean
def FUSSPL.sgv : {B : Type} → ℤ → (B →₀ ℝ) → B →₀ ℝ :=
fun {B : Type} (n : ℤ) (y : B →₀ ℝ) ↦ if Even n then y else -y
```

<a id="def-fusspl-up"></a>
**`FUSSPL.up`** (line 58). `x[1] = (t + h, i*)`; `st` is `i ↦ i*`.

```lean
def FUSSPL.up : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℤ × B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (x : ℤ × B) ↦
  (x.1 + ↑χ.order, st x.2)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fusspl-shk"></a>
**`FUSSPL.shk`** (line 62). `sh_m^k (t, i) = (t + k(mh + 2), i with mk stars)`.

```lean
def FUSSPL.shk : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (k : ℤ) (x : ℤ × B) ↦
  (x.1 + k * (↑m * ↑χ.order + 2), if Even (↑m * k) then x.2 else st x.2)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fusspl-cmp"></a>
**`FUSSPL.Cmp`** (line 66). An `m`-COMPATIBLE set of places in the window `[s, s + mh + 1]`: for two different places `x`, `y` of the set with `t_x ≤ t_y`, `⟨d_x, l_y⟩ = 0`.

```lean
def FUSSPL.Cmp : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ → Finset (ℤ × B) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (s : ℤ) (C : Finset (ℤ × B)) ↦
  (∀ x ∈ C, FUSSPL.IsPl χ x ∧ s ≤ x.1 ∧ x.1 ≤ s + ↑m * ↑χ.order + 1) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ y.1 → ((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ x)) (FUSSPL.lv χ y) = 0
```

Uses: [`FUSSPL.dv`](#def-fusspl-dv), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSSPL.lv`](#def-fusspl-lv), [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform), [`FUSSPL.IsPl`](#def-fusspl-ispl), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fusspl-unit-fusspl"></a>
**`FUSSPL.UNIT_FUSSPL`** (line 74). The proposition that `FUSSPL.unitProof_FUSSPL` proves.

```lean
def FUSSPL.UNIT_FUSSPL : Prop :=
∀ (B W : Type) [inst : Fintype B] [DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W] [inst_3 : Finite W]
  (cs : CoxeterSystem M W),
  F16.IsIrreducible M →
    ∀ (χ : F16.Bicolouring cs) (m : ℕ),
      1 ≤ m →
        ∃ (st : B → B) (V : ℤ × B → (B →₀ ℝ) → FUSS.FussVtx B),
          (∀ (i : B),
              st (st i) = i ∧
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) ∧
            (∀ (x : ℤ × B),
                FUSSPL.IsPl χ x →
                  (FUSSPL.IsPl χ (FUSSPL.up χ st x) ∧
                      FUSSPL.dv χ (FUSSPL.up χ st x) = -FUSSPL.dv χ x ∧
                        FUSSPL.lv χ (FUSSPL.up χ st x) = -FUSSPL.lv χ x) ∧
                    (FUSSPL.dv χ (x.1 + 2, x.2) =
                          ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                            (FUSSPL.dv χ x) ∧
                        FUSSPL.lv χ (x.1 + 2, x.2) =
                            ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                              (FUSSPL.lv χ x) ∧
                          FUSSPL.dv χ x =
                            FUSSPL.lv χ x -
                              ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                                (FUSSPL.lv χ x)) ∧
                      FUSSPL.IsPl χ (FUSSPL.shk χ st m 1 x) ∧
                        FUSSPL.dv χ (FUSSPL.shk χ st m 1 x) =
                            FUSSPL.sgv (↑m)
                              (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                                (FUSSPL.dv χ x)) ∧
                          FUSSPL.lv χ (FUSSPL.shk χ st m 1 x) =
                            FUSSPL.sgv (↑m)
                              (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                                (FUSSPL.lv χ x))) ∧
              (∀ (x y : ℤ × B),
                  FUSSPL.IsPl χ x →
                    FUSSPL.IsPl χ y →
                      ((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ y))
                          (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true))
                            (FUSSPL.lv χ x)) =
                        -((F16.CoxeterMatrix.geometricForm M) (FUSSPL.dv χ x)) (FUSSPL.lv χ y)) ∧
                ((∀ (x : ℤ × B),
                      FUSSPL.IsPl χ x →
                        ∀ (g : W),
                          V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) ∈
                              F16.verts (P1OF.cpfL cs χ m) ∧
                            ∀ (b : Bool),
                              FUSSRAY.ray χ m b
                                  (V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) =
                                (ROTCM.rotL B (Real.pi * (↑m * ↑x.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2)))
                                  (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x), 0)) ∧
                    (∀ v ∈ F16.verts (P1OF.cpfL cs χ m),
                        ∃ (x : ℤ × B) (g : W),
                          FUSSPL.IsPl χ x ∧
                            0 ≤ x.1 ∧
                              x.1 ≤ ↑m * ↑χ.order + 1 ∧
                                v = V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
                      ∀ (x x' : ℤ × B),
                        FUSSPL.IsPl χ x →
                          FUSSPL.IsPl χ x' →
                            ∀ (g g' : W),
                              V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) =
                                  V x' (((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSPL.lv χ x')) ↔
                                ∃ (k : ℤ),
                                  x' = FUSSPL.shk χ st m k x ∧
                                    ((F16.CoxeterSystem.geometricRepresentation cs) g') (FUSSPL.lv χ x') =
                                      FUSSPL.sgv (↑m * k)
                                        (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x))) ∧
                  (∀ (x : ℤ × B),
                      FUSSPL.IsPl χ x →
                        ∀ (g : W) (y : B →₀ ℝ),
                          y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x) →
                            (x.1 = 0 →
                                V x y =
                                  {
                                    root :=
                                      ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) (FUSSPL.dv χ x),
                                    colour := 1, pt := y }) ∧
                              (∀ (k : ℕ),
                                  1 ≤ k →
                                    k ≤ m →
                                      (↑k - 1) * ↑χ.order < x.1 →
                                        x.1 ≤ ↑k * ↑χ.order →
                                          V x y =
                                            {
                                              root :=
                                                FUSSPL.sgv (↑k - 1)
                                                  (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                                    (FUSSPL.dv χ x)),
                                              colour := k, pt := FUSSPL.sgv (↑k - 1) y }) ∧
                                (x.1 = ↑m * ↑χ.order + 1 →
                                  V x y =
                                    {
                                      root :=
                                        FUSSPL.sgv (↑m - 1)
                                          (((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false))
                                            (FUSSPL.dv χ x)),
                                      colour := 1, pt := FUSSPL.sgv (↑m - 1) y })) ∧
                    (∀ (x : ℤ × B),
                        FUSSPL.IsPl χ x →
                          ∀ (g : W) (y : B →₀ ℝ),
                            y = ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x) →
                              (∀ (w : W),
                                  R3EVEN.fuAct cs w (V x y) =
                                    V x (((F16.CoxeterSystem.geometricRepresentation cs) w) y)) ∧
                                R3EVEN.fuR χ m (V x y) = V (FUSSPL.up χ st x) (-y) ∧
                                  (R3EVEN.fuR χ m)^[m * χ.order + 2 - m] (R3EVEN.fuS χ m (V x y)) = V (-x.1, x.2) y) ∧
                      (∀ (s : ℤ) (f : Finset (FUSS.FussVtx B)),
                          f ∈ P1OF.cpfL cs χ m ↔
                            ∃ (C : Finset (ℤ × B)) (g : W),
                              FUSSPL.Cmp χ m s C ∧
                                f =
                                  Finset.image
                                    (fun (x : ℤ × B) ↦
                                      V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)))
                                    C) ∧
                        ∀ (s : ℤ) (C : Finset (ℤ × B)),
                          FUSSPL.Cmp χ m s C →
                            (∀ (g : W),
                                Set.InjOn
                                  (fun (x : ℤ × B) ↦
                                    V x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)))
                                  ↑C) ∧
                              LinearIndependent ℝ fun (x : ↥C) ↦ FUSSPL.lv χ ↑x
```

Uses: [`FUSSPL.dv`](#def-fusspl-dv), [`FUSSPL.shk`](#def-fusspl-shk), [`F16.IsIrreducible`](#def-f16-isirreducible), [`R3EVEN.fuS`](#def-r3even-fus), [`ROTCM.rotL`](#def-rotcm-rotl), [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`FUSSPL.up`](#def-fusspl-up), [`FUSSPL.Cmp`](#def-fusspl-cmp), [`FUSSPL.sgv`](#def-fusspl-sgv), [`FUSSPL.Fw`](#def-fusspl-fw), [`R3EVEN.fuR`](#def-r3even-fur), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`R3EVEN.fuAct`](#def-r3even-fuact), [`FUSSPL.lv`](#def-fusspl-lv), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform), [`FUSSPL.IsPl`](#def-fusspl-ispl), [`FUSSRAY.ray`](#def-fussray-ray), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/ConeDense.lean`

<a id="def-setcmp-cone1"></a>
**`SETCMP.Cone1`** (line 449). **THE CONE OVER THE FIRST COPY** of `CPF^(m)(W)` in the space with the fan: the sums `∑ λ_a ρ_1(a)` over the vertices `a` of one facet `A`, all `λ_a ≥ 0`.

```lean
def SETCMP.Cone1 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {z : CLCHART.VC cs |
    ∃ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ↑A ∈ VIII11M.Fcs χ st m ∧
        ∃ (lam : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
          (∀ (a : Set ((ℤ × B) × (B →₀ ℝ))), 0 ≤ lam a) ∧
            z = (CLCHART.toVC cs) (∑ a ∈ A, lam a • VIII11M.rv χ m false a)}
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`VIII11M.rv`](#def-viii11m-rv), [`CLCHART.toVC`](#def-clchart-tovc), [`VIII11M.Fcs`](#def-viii11m-fcs), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc).

<a id="def-setcmp-k1"></a>
**`SETCMP.K1`** (line 453). **`K_1`**: the points that the period map `Φ'` carries into the cone over the first copy.

```lean
def SETCMP.K1 : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  {e : CLCHART.VC cs | Φ' e ∈ SETCMP.Cone1 cs χ st m}
```

Uses: [`SETCMP.Cone1`](#def-setcmp-cone1), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc).

<a id="def-setcmp-isgram"></a>
**`SETCMP.IsGram`** (line 577). The simple roots `a_i` of the root system have the Gram matrix `-2 cos(π / M_ij)` of `W`.

```lean
def SETCMP.IsGram.{u_1} : {B : Type} →
  {E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → CoxeterMatrix B → (B → E) → Prop :=
fun {B : Type} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : CoxeterMatrix B) (a : B → E) ↦
  ∀ (i j : B), inner ℝ (a i) (a j) = 2 * ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)
```

Uses: [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-setcmp-tr"></a>
**`SETCMP.Tr`** (line 580). The vector with the coordinates `x` in the simple roots `a_i`.

```lean
def SETCMP.Tr.{u_1} : {B : Type} →
  [Fintype B] →
    {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → (B → E) → (B → ℝ) →L[ℝ] E :=
fun {B : Type} [Fintype B] {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : B → E) ↦
  ∑ i : B, (ContinuousLinearMap.proj i).smulRight (a i)
```

<a id="def-setcmp-tc"></a>
**`SETCMP.TC`** (line 585). The point of `E × E` (that is `x + i y`) with the complex coordinates `z` in the simple roots `a_i`.

```lean
def SETCMP.TC.{u_1} : {B : Type} →
  [Fintype B] →
    {E : Type u_1} → [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → (B → E) → (B → ℂ) →L[ℝ] E × E :=
fun {B : Type} [Fintype B] {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : B → E) ↦
  (SETCMP.Tr a ∘SL ContinuousLinearMap.pi fun (i : B) ↦ Complex.reCLM ∘SL ContinuousLinearMap.proj i).prod
    (SETCMP.Tr a ∘SL ContinuousLinearMap.pi fun (i : B) ↦ Complex.imCLM ∘SL ContinuousLinearMap.proj i)
```

Uses: [`SETCMP.Tr`](#def-setcmp-tr).

### File `Library/MilnorTools/ConnectedOfCentre.lean`

<a id="def-thmred-isform"></a>
**`THMRED.IsForm`** (line 38). `f` is a form of degree `D` on `V_ℂ` with coefficients in `S`: a homogeneous polynomial of degree `D`, with coefficients in `S`, in finitely many linear forms `z ↦ b(z)`, `b` in the real space `V`.

```lean
def THMRED.IsForm.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → Subring ℂ → ℕ → (E × E → ℂ) → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : Subring ℂ) (D : ℕ) (f : E × E → ℂ) ↦
  ∃ (n : ℕ) (b : Fin n → E) (P : MvPolynomial (Fin n) ℂ),
    P.IsHomogeneous D ∧
      (∀ (d : Fin n →₀ ℕ), P.coeff d ∈ S) ∧
        ∀ (z : E × E), f z = (MvPolynomial.eval fun (i : Fin n) ↦ FOLDU.cval (b i) z) P
```

Uses: [`FOLDU.cval`](#def-foldu-cval).

<a id="def-thmred-gramof"></a>
**`THMRED.gramOf`** (line 433). The Gram matrix of the simple roots for a Coxeter matrix: `-2 cos (π / m_ij)`.

```lean
def THMRED.gramOf.{u_1} : {ι : Type u_1} → CoxeterMatrix ι → ι → ι → ℝ :=
fun {ι : Type u_1} (M : CoxeterMatrix ι) (i j : ι) ↦ -2 * Real.cos (Real.pi / ↑(M.M i j))
```

### File `Library/MilnorTools/DetNeReg.lean`

<a id="def-evretract-val"></a>
**`EVRETRACT.val`** (line 364). The polynomial map `V_C → V_C` of `f`.

```lean
def EVRETRACT.val : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → (Fin n → ℂ) → Fin n → ℂ :=
fun {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (i : Fin n) ↦ (MvPolynomial.eval x) (f i)
```

### File `Library/MilnorTools/DvdDetOfComb.lean`

<a id="def-flatmap-lf"></a>
**`FLATMAP.lf`** (line 43). The linear form `x ↦ ⟨b, x⟩` of a real vector `b`, as a polynomial with complex coefficients in the coordinates of `V_C`.

```lean
def FLATMAP.lf : {n : ℕ} → NCL.EV n → MvPolynomial (Fin n) ℂ :=
fun {n : ℕ} (b : NCL.EV n) ↦ ∑ i : Fin n, MvPolynomial.C ↑(b.ofLp i) * MvPolynomial.X i
```

Uses: [`NCL.EV`](#def-ncl-ev).

<a id="def-flatmap-pair"></a>
**`FLATMAP.pair`** (line 46). The polynomial `b ∘ f = ∑ b_i f_i` of a polynomial map `f = (f_1, ..., f_n)` of `V_C`.

```lean
def FLATMAP.pair : {n : ℕ} → NCL.EV n → (Fin n → MvPolynomial (Fin n) ℂ) → MvPolynomial (Fin n) ℂ :=
fun {n : ℕ} (b : NCL.EV n) (f : Fin n → MvPolynomial (Fin n) ℂ) ↦ ∑ i : Fin n, MvPolynomial.C ↑(b.ofLp i) * f i
```

Uses: [`NCL.EV`](#def-ncl-ev).

<a id="def-flatmap-jac"></a>
**`FLATMAP.Jac`** (line 50). The Jacobian matrix `df = (∂f_i/∂x_j)`.

```lean
def FLATMAP.Jac : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
fun {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) ↦ Matrix.of fun (i j : Fin n) ↦ (MvPolynomial.pderiv j) (f i)
```

<a id="def-flatmap-refl"></a>
**`FLATMAP.Refl`** (line 54). The reflections of `W`.

```lean
@[reducible] def FLATMAP.Refl : {n : ℕ} → Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) → Type :=
fun {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) ↦ { g : NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n // g ∈ W ∧ NCCount.IsRefl g }
```

Uses: [`NCL.EV`](#def-ncl-ev), [`NCCount.IsRefl`](#def-nccount-isrefl).

<a id="def-flatmap-flat"></a>
**`FLATMAP.Flat`** (line 57). The polynomial map `f` is homogeneous of degree `kh + 1` and commutes with `W`, and for each reflection of `W`, in a vector `b`, the power `b^(2k+1)` of the linear form of `b` divides the pairing of `b` with `f`.

```lean
structure FLATMAP.Flat {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (h k : ℕ)
  (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop
number of parameters: 5
fields:
  FLATMAP.Flat.hom : ∀ (i : Fin n), (f i).IsHomogeneous (k * h + 1)
  FLATMAP.Flat.equ : ∀ g ∈ W,
      ∀ (x : Fin n → ℂ),
        (fun (i : Fin n) ↦ (MvPolynomial.eval ((NCL.cmat g).mulVec x)) (f i)) =
          (NCL.cmat g).mulVec fun (i : Fin n) ↦ (MvPolynomial.eval x) (f i)
  FLATMAP.Flat.dvd : ∀ (b : NCL.EV n), ∀ g ∈ W, NCCount.IsReflIn b g → FLATMAP.lf b ^ (2 * k + 1) ∣ FLATMAP.pair b f
constructor:
  FLATMAP.Flat.mk {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {h k : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ}
    (hom : ∀ (i : Fin n), (f i).IsHomogeneous (k * h + 1))
    (equ :
      ∀ g ∈ W,
        ∀ (x : Fin n → ℂ),
          (fun (i : Fin n) ↦ (MvPolynomial.eval ((NCL.cmat g).mulVec x)) (f i)) =
            (NCL.cmat g).mulVec fun (i : Fin n) ↦ (MvPolynomial.eval x) (f i))
    (dvd : ∀ (b : NCL.EV n), ∀ g ∈ W, NCCount.IsReflIn b g → FLATMAP.lf b ^ (2 * k + 1) ∣ FLATMAP.pair b f) :
    FLATMAP.Flat W h k f
```

Uses: [`NCL.cmat`](#def-ncl-cmat), [`FLATMAP.lf`](#def-flatmap-lf), [`NCCount.IsReflIn`](#def-nccount-isreflin), [`FLATMAP.pair`](#def-flatmap-pair), [`NCL.EV`](#def-ncl-ev).

<a id="def-flatmap-detf"></a>
**`FLATMAP.DetF`** (line 62). The Jacobian determinant of `f` is a nonzero constant times the product of the `2k`-th powers of the linear forms of the reflections.

```lean
def FLATMAP.DetF : {n : ℕ} → Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → Prop :=
fun {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)) (k : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) ↦
  ∀ [inst : Fintype (FLATMAP.Refl W)] (β : FLATMAP.Refl W → NCL.EV n),
    (∀ (s : FLATMAP.Refl W), NCCount.IsReflIn (β s) ↑s) →
      ∃ (c : ℂ), c ≠ 0 ∧ (FLATMAP.Jac f).det = MvPolynomial.C c * ∏ s : FLATMAP.Refl W, FLATMAP.lf (β s) ^ (2 * k)
```

Uses: [`FLATMAP.Jac`](#def-flatmap-jac), [`FLATMAP.lf`](#def-flatmap-lf), [`NCCount.IsReflIn`](#def-nccount-isreflin), [`FLATMAP.Refl`](#def-flatmap-refl), [`NCL.EV`](#def-ncl-ev), [`NCCount.IsRefl`](#def-nccount-isrefl).

<a id="def-flatmap-realon"></a>
**`FLATMAP.RealOn`** (line 66). `f` is real on `V`.

```lean
def FLATMAP.RealOn : {n : ℕ} → (Fin n → MvPolynomial (Fin n) ℂ) → Prop :=
fun {n : ℕ} (f : Fin n → MvPolynomial (Fin n) ℂ) ↦
  ∀ (x : Fin n → ℝ) (i : Fin n), ((MvPolynomial.eval fun (j : Fin n) ↦ ↑(x j)) (f i)).im = 0
```

### File `Library/MilnorTools/EvalSmul.lean`

<a id="def-setcmp-kc"></a>
**`SETCMP.KC`** (line 197). The punctured cone `K_1 - 0` in the coordinates of the simple roots.

```lean
def SETCMP.KC : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  {z : B → ℂ | z ≠ 0 ∧ ∃ e ∈ SETCMP.K1 cs χ st m Φ', CLFOLDOPP.vc cs e = z}
```

Uses: [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`SETCMP.K1`](#def-setcmp-k1), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc).

### File `Library/MilnorTools/ForkAltProdZero.lean`

<a id="def-rotcm-rotl"></a>
**`ROTCM.rotL`** (line 100). Multiplication by `exp(iθ)` on `V ⊗ ℂ = V × V` (real part, imaginary part).

```lean
def ROTCM.rotL : (B : Type) → ℝ → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) (θ : ℝ) ↦
  (Real.cos θ • LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ) - Real.sin θ • LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ)).prod
    (Real.sin θ • LinearMap.fst ℝ (B →₀ ℝ) (B →₀ ℝ) + Real.cos θ • LinearMap.snd ℝ (B →₀ ℝ) (B →₀ ℝ))
```

### File `Library/MilnorTools/FrameNhds.lean`

<a id="def-flowm-spanon"></a>
**`FLOWM.SpanOn`** (line 68). `R` is on the tube the real span of the functions `u_j p_j`.

```lean
def FLOWM.SpanOn : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → (B → ℂ) → (B → (B → ℂ) → ℂ) → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (u : B → ℂ) (p : B → (B → ℂ) → ℂ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) ↦
  ∀ (e : ↑(CLCHART.Reg cs)),
    CLFOLDOPP.vc cs ↑e ∈ OBEDGE.tube M →
      ∀ (f : (B → ℂ) → ℂ),
        f ∈ R e ↔ ∃ (c : B → ℝ), ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e), f z = ∑ i : B, ↑(c i) * (u i * p i z)
```

Uses: [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLCHART.Reg`](#def-clchart-reg), [`CLCHART.VC`](#def-clchart-vc), [`OBEDGE.tube`](#def-obedge-tube).

### File `Library/MilnorTools/FrameSymm.lean`

<a id="def-extendm-isholform"></a>
**`EXTENDM.IsHolForm`** (line 85). The clauses of `HOLM.HolFormm` for one map `Φ'` of `V_ℂ`.

```lean
def EXTENDM.IsHolForm : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  Φ' ((CLCHART.toVC cs) 0) = (CLCHART.toVC cs) 0 ∧
    (∀ (g : W) (e : CLCHART.VC cs), Φ' (g • e) = g • Φ' e) ∧
      (∀ (e : CLCHART.VC cs), Φ' (CLHALF.cj cs e) = CLHALF.cj cs (Φ' e)) ∧
        (∀ (e : CLCHART.VC cs),
            Φ' (CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) e) = CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) (Φ' e)) ∧
          (∀ (e : CLCHART.VC cs),
              (e.2 = 0 ∧ ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) (CLFOLDOPP.vc cs e)).re) ↔
                (Φ' e).2 = 0 ∧ ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) (CLFOLDOPP.vc cs (Φ' e))).re) ∧
            HOLM.IsPerm cs χ st m Φ'
```

Uses: [`CLHALF.zc`](#def-clhalf-zc), [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](#def-clchart-tovc), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLHALF.cj`](#def-clhalf-cj), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`F16.Bicolouring`](#def-f16-bicolouring), [`HOLM.IsPerm`](#def-holm-isperm), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc), [`F16.simpleRoot`](#def-f16-simpleroot), [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/HSubOfGt.lean`

<a id="def-n3cor-vx"></a>
**`N3Cor.Vx`** (line 48). The vertices of the full complex `Σ = CPF^(m)(W)`.

```lean
@[reducible] def N3Cor.Vx : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → [Finite W] → {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Type :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↥(F16.verts (P1OF.cpfL cs χ m))
```

Uses: [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx).

<a id="def-n3cor-face"></a>
**`N3Cor.Face`** (line 52). The faces of `Σ_A`: the sets of vertices that are faces of `Σ` with all points in `A`; the empty face is one of them.

```lean
def N3Cor.Face : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            (χ : F16.Bicolouring cs) → (m : ℕ) → Submodule ℝ (B →₀ ℝ) → Finset (Finset (N3Cor.Vx cs χ m)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (A : Submodule ℝ (B →₀ ℝ)) ↦
  {F : Finset (N3Cor.Vx cs χ m) |
    Finset.map (Function.Embedding.subtype fun (v : FUSS.FussVtx B) ↦ v ∈ F16.verts (P1OF.cpfL cs χ m)) F ∈
      FUSSRAY.cpfmOn cs χ m A}
```

Uses: [`FUSSRAY.cpfmOn`](#def-fussray-cpfmon), [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`N3Cor.Vx`](#def-n3cor-vx).

### File `Library/MilnorTools/HeqOfHomotopic.lean`

<a id="def-n3rec-fx"></a>
**`N3REC.Fx`** (line 693). The points fixed by a subgroup.

```lean
def N3REC.Fx : {G : Type} → [inst : Group G] → Subgroup G → (X : Type) → [MulAction G X] → Set X :=
fun {G : Type} [Group G] (H : Subgroup G) (X : Type) [MulAction G X] ↦ {x : X | ∀ g ∈ H, g • x = x}
```

<a id="def-n3rec-eqv"></a>
**`N3REC.Eqv`** (line 842). Equivariant maps.

```lean
def N3REC.Eqv : (G : Type) →
  [inst : Group G] →
    {A B : Type} →
      [inst_1 : TopologicalSpace A] →
        [inst_2 : TopologicalSpace B] → [MulAction G A] → [MulAction G B] → C(A, B) → Prop :=
fun (G : Type) [Group G] {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]
    (f : C(A, B)) ↦
  ∀ (g : G) (x : A), f (g • x) = g • f x
```

<a id="def-n3rec-gho"></a>
**`N3REC.GHo`** (line 845). **`G`-homotopic maps**: a homotopy through equivariant maps.

```lean
def N3REC.GHo : (G : Type) →
  [inst : Group G] →
    {A B : Type} →
      [inst_1 : TopologicalSpace A] →
        [inst_2 : TopologicalSpace B] → [MulAction G A] → [MulAction G B] → C(A, B) → C(A, B) → Prop :=
fun (G : Type) [Group G] {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B]
    (f f' : C(A, B)) ↦
  ∃ (H : f.Homotopy f'), ∀ (g : G) (t : ↑unitInterval) (x : A), H (t, g • x) = g • H (t, x)
```

<a id="def-n3rec-gequiv"></a>
**`N3REC.GEquiv`** (line 883). **`G`-homotopy equivalence** of two spaces with an action of `G`.

```lean
def N3REC.GEquiv : (G : Type) →
  [inst : Group G] →
    (A B : Type) → [TopologicalSpace A] → [TopologicalSpace B] → [MulAction G A] → [MulAction G B] → Prop :=
fun (G : Type) [Group G] (A B : Type) [TopologicalSpace A] [TopologicalSpace B] [MulAction G A] [MulAction G B] ↦
  ∃ (f : C(A, B)) (f' : C(B, A)),
    N3REC.Eqv G f ∧
      N3REC.Eqv G f' ∧ N3REC.GHo G (f'.comp f) (ContinuousMap.id A) ∧ N3REC.GHo G (f.comp f') (ContinuousMap.id B)
```

Uses: [`N3REC.Eqv`](#def-n3rec-eqv), [`N3REC.GHo`](#def-n3rec-gho).

<a id="def-n3rec-wdg"></a>
**`N3REC.Wdg`** (line 3142). The wedge of `r` spheres of dimension `q`.

```lean
@[reducible] def N3REC.Wdg : ℕ → ℕ → Type :=
fun (r q : ℕ) ↦ ↑(TopCat.sphereWedge fun (x : Fin r) ↦ q)
```

Uses: [`TopCat.sphereWedge`](#def-topcat-spherewedge).

<a id="def-n3rec-ginv"></a>
**`N3REC.GInv`** (line 3522). `G` acts on the family `L`.

```lean
class N3REC.GInv (G : Type) {V : Type} [Group G] [DecidableEq V] [MulAction G V] (L : Finset (Finset V)) : Prop
number of parameters: 6
fields:
  N3REC.GInv.img : ∀ (g : G), ∀ s ∈ L, Finset.image (fun (x : V) ↦ g • x) s ∈ L
constructor:
  N3REC.GInv.mk {G V : Type} [Group G] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)}
    (img : ∀ (g : G), ∀ s ∈ L, Finset.image (fun (x : V) ↦ g • x) s ∈ L) : N3REC.GInv G L
```

<a id="def-n3rec-ractr"></a>
**`N3REC.ractR`** (line 3533). An instance: `MulAction G (HXP3T95HT.R L)`.

```lean
@[instance_reducible] def N3REC.ractR : {G V : Type} →
  [inst : Group G] →
    [Fintype V] →
      [inst_2 : DecidableEq V] →
        [inst_3 : MulAction G V] → {L : Finset (Finset V)} → [N3REC.GInv G L] → MulAction G (HXP3T95HT.R L) :=
fun {G V : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V] {L : Finset (Finset V)} [N3REC.GInv G L] ↦
  { smul := fun (g : G) (x : HXP3T95HT.R L) ↦ ⟨fun (v : V) ↦ ↑x (g⁻¹ • v), N3REC.ractR._proof_1 g x⟩,
    mul_smul := N3REC.ractR._proof_2, one_smul := N3REC.ractR._proof_3 }
```

Uses: [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord), [`N3REC.GInv`](#def-n3rec-ginv), [`HXP3T95HT.R`](#def-hxp3t95ht-r).

### File `Library/MilnorTools/HolFormm.lean`

<a id="def-holm-flatco"></a>
**`HOLM.FlatCo`** (line 29). `z` is in the cone of a linked pair `(A, A')` with the coordinates `λ, μ ≥ 0`, and `w` is the vector `λ + i G μ` of its flat coordinates.

```lean
def HOLM.FlatCo : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        (cs : CoxeterSystem M W) →
          F16.Bicolouring cs →
            (B → B) →
              ℕ →
                Set (ℤ × B) →
                  (ℤ × B → B →₀ ℝ) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → (B → ℤ × B) → CLCHART.VC cs → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x : B → ℤ × B)
    (z : CLCHART.VC cs) (w : B → ℂ) ↦
  ∃ (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x' : B → ℤ × B) (G :
    ℤ × B → ℤ × B → ℝ) (lam : B → ℝ) (mu : B → ℝ),
    VIII11M.Fct χ st m D y' f' A' ∧
      VIII11M.Linked χ st m A A' ∧
        VIII11M.Enu χ st m D x' ∧
          VIII11M.IsG χ m C D G ∧
            (∀ (i : B), 0 ≤ lam i) ∧
              (∀ (j : B), 0 ≤ mu j) ∧
                (CLCHART.toVC cs).symm z =
                    ∑ i : B, lam i • VIII11M.rf χ st m x x' y y' (Sum.inl i) +
                      ∑ j : B, mu j • VIII11M.rf χ st m x x' y y' (Sum.inr j) ∧
                  w = CLHALF.cx lam ((VIII11M.Gm χ st m G x x').mulVec mu)
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`VIII11M.Enu`](#def-viii11m-enu), [`CLCHART.toVC`](#def-clchart-tovc), [`VIII11M.Linked`](#def-viii11m-linked), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLHALF.cx`](#def-clhalf-cx), [`CLCHART.VC`](#def-clchart-vc), [`VIII11M.Gm`](#def-viii11m-gm), [`VIII11M.IsG`](#def-viii11m-isg), [`VIII11M.Fct`](#def-viii11m-fct), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc), [`VIII11M.rf`](#def-viii11m-rf).

<a id="def-holm-isperm"></a>
**`HOLM.IsPerm`** (line 35). The homeomorphism `Φ : V_ℂ → V_ℂ` (from the complex space with the system to the space with the fan `Fan_m`) is a PERIOD MAP of level `m`: near each regular point `e`, for each facet `A` with `Φ(e) ∈ St(A)`, there is a map `G` of `z`, holomorphic with an invertible derivative at `e`, that gives the flat coordinates of `Φ(e')` at `A` for all `e'` near `e` with `Φ(e') ∈ St(A)`, and the elements of `Sol_m(W)` near `e` are exactly the linear combinations of the coordinates of `G`.

```lean
def HOLM.IsPerm : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  ∀ e ∈ CLCHART.Reg cs,
    ∀ (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (x : B → ℤ × B),
      VIII11M.Fct χ st m C y f A →
        VIII11M.Enu χ st m C x →
          (∃ (w : B → ℂ), HOLM.FlatCo cs χ st m C y A x (Φ e) w) →
            ∃ (G : (B → ℂ) → B → ℂ),
              (∀ᶠ (e' : CLCHART.VC cs) in nhds e,
                  ∀ (w : B → ℂ), HOLM.FlatCo cs χ st m C y A x (Φ e') w → w = G (CLFOLDOPP.vc cs e')) ∧
                (∀ (i : B), SOLM.IsSolm cs χ m (fun (z : B → ℂ) ↦ G z i) (CLFOLDOPP.vc cs e)) ∧
                  (fderiv ℂ G (CLFOLDOPP.vc cs e)).IsInvertible ∧
                    ∀ (f : (B → ℂ) → ℂ),
                      SOLM.IsSolm cs χ m f (CLFOLDOPP.vc cs e) →
                        ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs e), f z = ∑ i : B, c i * G z i
```

Uses: [`VIII11M.Enu`](#def-viii11m-enu), [`SOLM.IsSolm`](#def-solm-issolm), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLCHART.Reg`](#def-clchart-reg), [`HOLM.FlatCo`](#def-holm-flatco), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`VIII11M.Fct`](#def-viii11m-fct), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc).

<a id="def-holm-holformm"></a>
**`HOLM.HolFormm`** (line 42). **The period theorem at the level `m`** for `W` with the colouring `χ`: a period map `Φ` with `Φ(0) = 0` that commutes with `W`, with the complex conjugation and with the multiplication by `ζ = e^(πi/(mh+2))`, and carries the open chamber to itself.

```lean
def HOLM.HolFormm : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  ∃ (Φ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
    Φ ((CLCHART.toVC cs) 0) = (CLCHART.toVC cs) 0 ∧
      (∀ (g : W) (e : CLCHART.VC cs), Φ (g • e) = g • Φ e) ∧
        (∀ (e : CLCHART.VC cs), Φ (CLHALF.cj cs e) = CLHALF.cj cs (Φ e)) ∧
          (∀ (e : CLCHART.VC cs),
              Φ (CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) e) = CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) (Φ e)) ∧
            (∀ (e : CLCHART.VC cs),
                (e.2 = 0 ∧ ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) (CLFOLDOPP.vc cs e)).re) ↔
                  (Φ e).2 = 0 ∧ ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) (CLFOLDOPP.vc cs (Φ e))).re) ∧
              HOLM.IsPerm cs χ st m Φ
```

Uses: [`CLHALF.zc`](#def-clhalf-zc), [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](#def-clchart-tovc), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLHALF.cj`](#def-clhalf-cj), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`F16.Bicolouring`](#def-f16-bicolouring), [`HOLM.IsPerm`](#def-holm-isperm), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc), [`F16.simpleRoot`](#def-f16-simpleroot), [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/HopfGeTwo.lean`

<a id="def-milrot-fxs"></a>
**`MILROT.fxS`** (line 1282). The fixed space of a subgroup, as a complex subspace.

```lean
def MILROT.fxS : {G : Type} →
  [inst : Group G] →
    {Z : Type} →
      [inst_1 : NormedAddCommGroup Z] →
        [inst_2 : NormedSpace ℂ Z] →
          [inst_3 : DistribMulAction G Z] → [SMulCommClass G ℂ Z] → Subgroup G → Submodule ℂ Z :=
fun {G : Type} [inst : Group G] {Z : Type} [inst_1 : NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [inst_3 : DistribMulAction G Z] [SMulCommClass G ℂ Z] (H : Subgroup G) ↦
  { carrier := {z : Z | ∀ g ∈ H, g • z = z}, add_mem' := @MILROT.fxS._proof_1 G inst Z inst_1 inst_3 H,
    zero_mem' := MILROT.fxS._proof_2 H, smul_mem' := MILROT.fxS._proof_3 H }
```

<a id="def-milrot-gg"></a>
**`MILROT.GG`** (line 1389). The group `W × μ_D`.

```lean
def MILROT.GG : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℕ → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) ↦ W × ↥(rootsOfUnity D ℂ)
```

<a id="def-milrot-instgroupgg"></a>
**`MILROT.instGroupGG`** (line 1394). An instance: `Group (MILROT.GG cs D)`.

```lean
@[instance_reducible] def MILROT.instGroupGG : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → (D : ℕ) → Group (MILROT.GG cs D) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) ↦
  { one := MILROT.instGroupGG._aux_1 cs D, mul := MILROT.instGroupGG._aux_3 cs D,
    mul_assoc := MILROT.instGroupGG._proof_5 cs D, one_mul := MILROT.instGroupGG._proof_6 cs D,
    mul_one := MILROT.instGroupGG._proof_7 cs D, npow := MILROT.instGroupGG._aux_8 cs D,
    npow_zero := MILROT.instGroupGG._proof_10 cs D, npow_succ := MILROT.instGroupGG._proof_11 cs D,
    inv := MILROT.instGroupGG._aux_12 cs D, div := MILROT.instGroupGG._aux_14 cs D,
    zpow := MILROT.instGroupGG._aux_16 cs D, div_eq_mul_inv := MILROT.instGroupGG._proof_18 cs D,
    zpow_zero' := MILROT.instGroupGG._proof_19 cs D, zpow_succ' := MILROT.instGroupGG._proof_20 cs D,
    zpow_neg' := MILROT.instGroupGG._proof_21 cs D, inv_mul_cancel := MILROT.instGroupGG._proof_22 cs D }
```

Uses: [`MILROT.GG`](#def-milrot-gg).

<a id="def-milrot-instdistribmulactionggforallcomplex"></a>
**`MILROT.instDistribMulActionGGForallComplex`** (line 1398). `(w, ζ) z = ζ · w z` on `V_ℂ`.

```lean
@[instance_reducible] def MILROT.instDistribMulActionGGForallComplex : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → (D : ℕ) → DistribMulAction (MILROT.GG cs D) (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (D : ℕ) ↦
  { smul := fun (g : MILROT.GG cs D) (z : B → ℂ) ↦ ↑↑g.2 • (LINEZ.gC cs g.1) z,
    mul_smul := MILROT.instDistribMulActionGGForallComplex._proof_1 cs D,
    one_smul := MILROT.instDistribMulActionGGForallComplex._proof_2 cs D,
    smul_zero := MILROT.instDistribMulActionGGForallComplex._proof_3 cs D,
    smul_add := MILROT.instDistribMulActionGGForallComplex._proof_4 cs D }
```

Uses: [`LINEZ.EndV`](#def-linez-endv), [`MILROT.GG`](#def-milrot-gg), [`LINEZ.gC`](#def-linez-gc), [`MILROT.instGroupGG`](#def-milrot-instgroupgg).

<a id="def-milrot-kk"></a>
**`MILROT.KK`** (line 1645). The period cone without 0, as an invariant set.

```lean
def MILROT.KK : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} →
                    2 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} →
                            EXTENDM.IsHolForm cs χ st m Φ' → SubMulAction (MILROT.GG cs (m * χ.order + 2)) (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') ↦
  { carrier := SETCMP.KC cs χ st m Φ',
    smul_mem' := fun (g : MILROT.GG cs (m * χ.order + 2)) (x : B → ℂ) (hz : x ∈ SETCMP.KC cs χ st m Φ') ↦
      MILROT.KC_G hM χ hm2 hst hH g hz }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`F16.IsIrreducible`](#def-f16-isirreducible), [`FUSSPL.Fw`](#def-fusspl-fw), [`MILROT.GG`](#def-milrot-gg), [`EXTENDM.IsHolForm`](#def-extendm-isholform), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`SETCMP.KC`](#def-setcmp-kc), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-milrot-isgood"></a>
**`MILROT.IsGood`** (line 2878). A GOOD form of degree `D`: homogeneous, `W`-invariant, only `0` is critical.

```lean
structure MILROT.IsGood {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ)
  (P : MvPolynomial B ℂ) : Prop
number of parameters: 8
fields:
  MILROT.IsGood.hom : P.IsHomogeneous D
  MILROT.IsGood.inv : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P
  MILROT.IsGood.crit : ∀ (x : B → ℂ), (∀ (i : B), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) = 0) → x = 0
constructor:
  MILROT.IsGood.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {D : ℕ}
    {P : MvPolynomial B ℂ} (hom : P.IsHomogeneous D)
    (inv : ∀ (w : W) (z : B → ℂ), (MvPolynomial.eval ((LINEZ.gC cs w) z)) P = (MvPolynomial.eval z) P)
    (crit : ∀ (x : B → ℂ), (∀ (i : B), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) = 0) → x = 0) :
    MILROT.IsGood cs D P
```

Uses: [`LINEZ.EndV`](#def-linez-endv), [`LINEZ.gC`](#def-linez-gc).

<a id="def-milrot-isgood-lev"></a>
**`MILROT.IsGood.Lev`** (line 2887). The level `P = 1` with the action of `W × μ_D`.

```lean
def MILROT.IsGood.Lev : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {D : ℕ} → {P : MvPolynomial B ℂ} → MILROT.IsGood cs D P → SubMulAction (MILROT.GG cs D) (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}
    {P : MvPolynomial B ℂ} (h : MILROT.IsGood cs D P) ↦
  { carrier := {z : B → ℂ | (MvPolynomial.eval z) P = 1}, smul_mem' := MILROT.IsGood.Lev._proof_1 h }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.GG`](#def-milrot-gg), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.instGroupGG`](#def-milrot-instgroupgg).

<a id="def-milrot-isghe"></a>
**`MILROT.IsGHE`** (line 2894). `f` is a `G`-homotopy equivalence.

```lean
def MILROT.IsGHE : (G : Type) →
  [inst : Group G] →
    {X Y : Type} →
      [inst_1 : TopologicalSpace X] →
        [inst_2 : TopologicalSpace Y] → [MulAction G X] → [MulAction G Y] → C(X, Y) → Prop :=
fun (G : Type) [Group G] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (f : C(X, Y)) ↦
  N3REC.Eqv G f ∧
    ∃ (f' : C(Y, X)),
      N3REC.Eqv G f' ∧ N3REC.GHo G (f'.comp f) (ContinuousMap.id X) ∧ N3REC.GHo G (f.comp f') (ContinuousMap.id Y)
```

Uses: [`N3REC.Eqv`](#def-n3rec-eqv), [`N3REC.GHo`](#def-n3rec-gho).

<a id="def-milrot-vt"></a>
**`MILROT.VT`** (line 3125). The vertices of `CPF^(m)(W)`.

```lean
def MILROT.VT : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↥(F16.verts (P1OF.cpfL cs χ m))
```

Uses: [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx).

<a id="def-milrot-instfintypevt"></a>
**`MILROT.instFintypeVT`** (line 3128). An instance: `Fintype (MILROT.VT χ m)`.

```lean
@[instance_reducible] def MILROT.instFintypeVT : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] → {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → (m : ℕ) → Fintype (MILROT.VT χ m) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  { elems := MILROT.instFintypeVT._aux_1 χ m, complete := MILROT.instFintypeVT._proof_3 χ m }
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.VT`](#def-milrot-vt).

<a id="def-milrot-instdecidableeqvt"></a>
**`MILROT.instDecidableEqVT`** (line 3130). An instance: `DecidableEq (MILROT.VT χ m)`.

```lean
@[instance_reducible] def MILROT.instDecidableEqVT : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → (m : ℕ) → DecidableEq (MILROT.VT χ m) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  MILROT.instDecidableEqVT._aux_1 χ m
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.VT`](#def-milrot-vt).

<a id="def-milrot-vv"></a>
**`MILROT.vv`** (line 3132). A vertex as a triple (root, colour, point).

```lean
def MILROT.vv : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → {χ : F16.Bicolouring cs} → {m : ℕ} → MILROT.VT χ m → FUSS.FussVtx B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (v : MILROT.VT χ m) ↦
  ↑v
```

Uses: [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`MILROT.VT`](#def-milrot-vt).

<a id="def-milrot-kx"></a>
**`MILROT.Kx`** (line 3139). The complex `CPF^(m)(W)` as a family of sets of its vertices.

```lean
def MILROT.Kx : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → (m : ℕ) → Finset (Finset (MILROT.VT χ m)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {s : Finset (MILROT.VT χ m) | Finset.image MILROT.vv s ∈ P1OF.cpfL cs χ m}
```

Uses: [`P1OF.cpfL`](#def-p1of-cpfl), [`MILROT.instFintypeVT`](#def-milrot-instfintypevt), [`MILROT.vv`](#def-milrot-vv), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`MILROT.VT`](#def-milrot-vt).

<a id="def-milrot-stpn"></a>
**`MILROT.stpn`** (line 3168). The number of rotation steps of a root of unity.

```lean
def MILROT.stpn : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → {m : ℕ} → MILROT.GG cs (m * χ.order + 2) → ℕ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (g : MILROT.GG cs (m * χ.order + 2)) ↦
  (MILROT.stpn._proof_1 χ g).choose
```

Uses: [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-milrot-mvx"></a>
**`MILROT.mvx`** (line 3175). The vertex `R^j (w v)` for `ζ^(-1) = exp(2πij/D)`.

```lean
def MILROT.mvx : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} → 2 ≤ m → MILROT.GG cs (m * χ.order + 2) → MILROT.VT χ m → MILROT.VT χ m :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) (g : MILROT.GG cs (m * χ.order + 2))
    (v : MILROT.VT χ m) ↦
  ⟨FUSSRAY.rotT χ m (MILROT.stpn χ g, g.1) (MILROT.vv v), MILROT.mvx._proof_1 hM χ hm2 g v⟩
```

Uses: [`F16.IsIrreducible`](#def-f16-isirreducible), [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`FUSSRAY.rotT`](#def-fussray-rott), [`MILROT.GG`](#def-milrot-gg), [`MILROT.vv`](#def-milrot-vv), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`MILROT.stpn`](#def-milrot-stpn), [`MILROT.VT`](#def-milrot-vt), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-milrot-vta"></a>
**`MILROT.vtA`** (line 3183). The action of `W × μ_D` on the vertices: `(w, ζ) v = R^j (w v)` for `ζ^(-1) = exp(2πij/D)`.

```lean
@[reducible] def MILROT.vtA : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} → 2 ≤ m → MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 2 ≤ m) ↦
  { smul := fun (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m) ↦ MILROT.mvx hM χ hm2 g v,
    mul_smul := MILROT.vtA._proof_1 hM χ hm2, one_smul := MILROT.vtA._proof_2 hM χ hm2 }
```

Uses: [`F16.IsIrreducible`](#def-f16-isirreducible), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.mvx`](#def-milrot-mvx), [`MILROT.VT`](#def-milrot-vt), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-milrot-cjv"></a>
**`MILROT.cjv`** (line 3368). Conjugation of the coordinates.

```lean
def MILROT.cjv : {B : Type} → (B → ℂ) → B → ℂ :=
fun {B : Type} (z : B → ℂ) (i : B) ↦ (starRingEnd ℂ) (z i)
```

<a id="def-milrot-isrot"></a>
**`MILROT.IsRot`** (line 3642). `a` is the action of `W × μ_D` on the vertices of `CPF^(m)(W)` in which `W` acts by its action on the points and `exp(2πi/D)` acts as the rotation `R` (`s = true`) or as `R^(-1)` (`s = false`).

```lean
structure MILROT.IsRot {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (m : ℕ) (s : Bool) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) : Prop
number of parameters: 11
fields:
  MILROT.IsRot.W : ∀ (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m),
      g.2 = 1 → MILROT.vv (SMul.smul g v) = R3EVEN.fuAct cs g.1 (MILROT.vv v)
  MILROT.IsRot.R : ∀ (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m),
      g.1 = 1 →
        ↑↑g.2 = Complex.exp (2 * ↑Real.pi * Complex.I / ↑(m * χ.order + 2)) →
          if s = true then MILROT.vv (SMul.smul g v) = R3EVEN.fuR χ m (MILROT.vv v)
          else R3EVEN.fuR χ m (MILROT.vv (SMul.smul g v)) = MILROT.vv v
  MILROT.IsRot.inv : ∀ (g : MILROT.GG cs (m * χ.order + 2)),
      ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m
constructor:
  MILROT.IsRot.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {s : Bool} {a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)} :
    (∀ (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m),
        g.2 = 1 → MILROT.vv (SMul.smul g v) = R3EVEN.fuAct cs g.1 (MILROT.vv v)) →
      ∀
        (R :
          ∀ (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m),
            g.1 = 1 →
              ↑↑g.2 = Complex.exp (2 * ↑Real.pi * Complex.I / ↑(m * χ.order + 2)) →
                if s = true then MILROT.vv (SMul.smul g v) = R3EVEN.fuR χ m (MILROT.vv v)
                else R3EVEN.fuR χ m (MILROT.vv (SMul.smul g v)) = MILROT.vv v)
        (inv :
          ∀ (g : MILROT.GG cs (m * χ.order + 2)), ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m),
        MILROT.IsRot χ m s a
```

Uses: [`R3EVEN.fuR`](#def-r3even-fur), [`MILROT.GG`](#def-milrot-gg), [`MILROT.vv`](#def-milrot-vv), [`F16.Bicolouring`](#def-f16-bicolouring), [`R3EVEN.fuAct`](#def-r3even-fuact), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`MILROT.VT`](#def-milrot-vt), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.Kx`](#def-milrot-kx), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-milrot-cpfequiv"></a>
**`MILROT.CpfEquiv`** (line 3649). The complex `CPF^(m)(W)` with the action `a` is `G`-homotopy equivalent to `Y`.

```lean
def MILROT.CpfEquiv : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (m : ℕ) →
                (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) →
                  (∀ (g : MILROT.GG cs (m * χ.order + 2)),
                      ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m) →
                    (Y : Type) → [TopologicalSpace Y] → [MulAction (MILROT.GG cs (m * χ.order + 2)) Y] → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m))
    (h : ∀ (g : MILROT.GG cs (m * χ.order + 2)), ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m)
    (Y : Type) [TopologicalSpace Y] [MulAction (MILROT.GG cs (m * χ.order + 2)) Y] ↦
  N3REC.GEquiv (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) Y
```

Uses: [`N3REC.GEquiv`](#def-n3rec-gequiv), [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord), [`MILROT.instFintypeVT`](#def-milrot-instfintypevt), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](#def-hxp3t95ht-r), [`MILROT.VT`](#def-milrot-vt), [`N3REC.ractR`](#def-n3rec-ractr), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.Kx`](#def-milrot-kx), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/InnerNonnegOfPos.lean`

<a id="def-foldu-refl"></a>
**`FOLDU.refl`** (line 45). The orthogonal reflection in the hyperplane `r^⊥`.

```lean
def FOLDU.refl.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → E → E ≃ₗᵢ[ℝ] E :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : E) ↦ (ℝ ∙ r)ᗮ.reflection
```

<a id="def-foldu-isrootsystem"></a>
**`FOLDU.IsRootSystem`** (line 48). A finite root system with one pair of roots `±b`, `⟪b, b⟫ = 2`, for each mirror.

```lean
structure FOLDU.IsRootSystem.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E) : Prop
number of parameters: 4
fields:
  FOLDU.IsRootSystem.finite : Φ.Finite
  FOLDU.IsRootSystem.norm : ∀ b ∈ Φ, inner ℝ b b = 2
  FOLDU.IsRootSystem.stable : ∀ b ∈ Φ, ∀ c ∈ Φ, (FOLDU.refl b) c ∈ Φ
constructor:
  FOLDU.IsRootSystem.mk.{u_1} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : Set E}
    (finite : Φ.Finite) (norm : ∀ b ∈ Φ, inner ℝ b b = 2) (stable : ∀ b ∈ Φ, ∀ c ∈ Φ, (FOLDU.refl b) c ∈ Φ) :
    FOLDU.IsRootSystem Φ
```

Uses: [`FOLDU.refl`](#def-foldu-refl).

<a id="def-foldu-reflgroup"></a>
**`FOLDU.reflGroup`** (line 54). The reflection group of `Φ`: the group generated by the reflections in the roots.

```lean
def FOLDU.reflGroup.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → Set E → Subgroup (E ≃ₗᵢ[ℝ] E) :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Φ : Set E) ↦ Subgroup.closure (FOLDU.refl '' Φ)
```

Uses: [`FOLDU.refl`](#def-foldu-refl).

<a id="def-foldu-issimplesystem"></a>
**`FOLDU.IsSimpleSystem`** (line 57). `a` is a system of simple roots of `Φ`: independent roots, and each root is a linear combination of them with all coefficients `≥ 0` or all coefficients `≤ 0`.

```lean
structure FOLDU.IsSimpleSystem.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2}
  [Fintype ι] (Φ : Set E) (a : ι → E) : Prop
number of parameters: 7
fields:
  FOLDU.IsSimpleSystem.mem : ∀ (i : ι), a i ∈ Φ
  FOLDU.IsSimpleSystem.indep : LinearIndependent ℝ a
  FOLDU.IsSimpleSystem.sign : ∀ b ∈ Φ,
      ∃ (n : ι → ℝ), b = ∑ i : ι, n i • a i ∧ ((∀ (i : ι), 0 ≤ n i) ∨ ∀ (i : ι), n i ≤ 0)
constructor:
  FOLDU.IsSimpleSystem.mk.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type u_2}
    [Fintype ι] {Φ : Set E} {a : ι → E} (mem : ∀ (i : ι), a i ∈ Φ) (indep : LinearIndependent ℝ a)
    (sign : ∀ b ∈ Φ, ∃ (n : ι → ℝ), b = ∑ i : ι, n i • a i ∧ ((∀ (i : ι), 0 ≤ n i) ∨ ∀ (i : ι), n i ≤ 0)) :
    FOLDU.IsSimpleSystem Φ a
```

<a id="def-foldu-irred"></a>
**`FOLDU.Irred`** (line 71). The group `G` acts irreducibly on `E`, and `E` is not zero.

```lean
def FOLDU.Irred.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℝ E] → Subgroup (E ≃ₗᵢ[ℝ] E) → Prop :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : Subgroup (E ≃ₗᵢ[ℝ] E)) ↦
  Nontrivial E ∧ ∀ (S : Submodule ℝ E), (∀ g ∈ G, ∀ x ∈ S, g x ∈ S) → S = ⊥ ∨ S = ⊤
```

### File `Library/MilnorTools/InnerSmulSmul.lean`

<a id="def-n3ratl-ua"></a>
**`N3RATL.UA`** (line 295). A unitary action.

```lean
class N3RATL.UA (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] : Prop
number of parameters: 6
fields:
  N3RATL.UA.comm : ∀ (g : G) (c : ℂ) (x : E), g • c • x = c • g • x
  N3RATL.UA.nrm : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖
constructor:
  N3RATL.UA.mk {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]
    (comm : ∀ (g : G) (c : ℂ) (x : E), g • c • x = c • g • x) (nrm : ∀ (g : G) (x : E), ‖g • x‖ = ‖x‖) : N3RATL.UA G E
```

<a id="def-n3ratl-iv"></a>
**`N3RATL.Iv`** (line 300). An invariant function.

```lean
class N3RATL.Iv (G : Type) {E : Type} [Group G] [NormedAddCommGroup E] [DistribMulAction G E] (f : E → ℂ) : Prop
number of parameters: 6
fields:
  N3RATL.Iv.inv : ∀ (g : G) (x : E), f (g • x) = f x
constructor:
  N3RATL.Iv.mk {G E : Type} [Group G] [NormedAddCommGroup E] [DistribMulAction G E] {f : E → ℂ}
    (inv : ∀ (g : G) (x : E), f (g • x) = f x) : N3RATL.Iv G f
```

<a id="def-n3ratl-lv"></a>
**`N3RATL.Lv`** (line 311). The level `f = 1`.

```lean
def N3RATL.Lv : {E : Type} → (E → ℂ) → Type :=
fun {E : Type} (f : E → ℂ) ↦ { x : E // f x = 1 }
```

<a id="def-n3ratl-insttopologicalspacelv"></a>
**`N3RATL.instTopologicalSpaceLv`** (line 316). An instance: `TopologicalSpace (N3RATL.Lv f)`.

```lean
@[instance_reducible] def N3RATL.instTopologicalSpaceLv : {E : Type} →
  [TopologicalSpace E] → (f : E → ℂ) → TopologicalSpace (N3RATL.Lv f) :=
fun {E : Type} [TopologicalSpace E] (f : E → ℂ) ↦ instTopologicalSpaceSubtype
```

Uses: [`N3RATL.Lv`](#def-n3ratl-lv).

<a id="def-n3ratl-lvact"></a>
**`N3RATL.lvAct`** (line 329). An instance: `MulAction G (N3RATL.Lv f)`.

```lean
@[instance_reducible] def N3RATL.lvAct : {G E : Type} →
  [inst : Group G] →
    [inst_1 : NormedAddCommGroup E] →
      [InnerProductSpace ℂ E] →
        [inst_3 : DistribMulAction G E] → (f : E → ℂ) → [N3RATL.Iv G f] → MulAction G (N3RATL.Lv f) :=
fun {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] (f : E → ℂ)
    [N3RATL.Iv G f] ↦
  { smul := fun (g : G) (x : N3RATL.Lv f) ↦ ⟨g • ↑x, N3RATL.lvAct._proof_1 f g x⟩, mul_smul := N3RATL.lvAct._proof_2 f,
    one_smul := N3RATL.lvAct._proof_3 f }
```

Uses: [`N3RATL.Lv`](#def-n3ratl-lv), [`N3RATL.Iv`](#def-n3ratl-iv).

<a id="def-n3ratl-crd"></a>
**`N3RATL.crd`** (line 653). Fixed coordinates.

```lean
def N3RATL.crd : (E : Type) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] → [FiniteDimensional ℂ E] → E ≃ₗ[ℂ] Fin (Module.finrank ℂ E) → ℂ :=
fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] ↦ (Module.finBasis ℂ E).equivFun
```

<a id="def-n3ratl-polf"></a>
**`N3RATL.PolF`** (line 656). A polynomial form of degree `D`.

```lean
def N3RATL.PolF : {E : Type} →
  [inst : NormedAddCommGroup E] → [inst_1 : InnerProductSpace ℂ E] → [FiniteDimensional ℂ E] → ℕ → (E → ℂ) → Prop :=
fun {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (D : ℕ) (f : E → ℂ) ↦
  ∃ (p : N3LAST.Po (Module.finrank ℂ E)),
    MvPolynomial.IsHomogeneous p D ∧ ∀ (x : E), f x = (MvPolynomial.eval ((N3RATL.crd E) x)) p
```

Uses: [`N3LAST.Po`](#def-n3last-po), [`N3RATL.crd`](#def-n3ratl-crd).

### File `Library/MilnorTools/IsSolCongr.lean`

<a id="def-solm-issolm"></a>
**`SOLM.IsSolm`** (line 44). `f ∈ Sol_m(W)` near `z₀`, the flat functions of the connection `d - m ∑_b dlog(b) π_b`: `f` is holomorphic near `z₀`, and near `z₀` `d_ξ d_η f = ∑_u m ((u, ξ) (u, η) / (u, z)) d_u f` (sum over the positive roots `u`, of length 1) and `d_z f = ((m h + 2) / 2) f`.

```lean
def SOLM.IsSolm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ((B → ℂ) → ℂ) → (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (f : (B → ℂ) → ℂ) (z₀ : B → ℂ) ↦
  AnalyticAt ℂ f z₀ ∧
    ∀ᶠ (z : B → ℂ) in nhds z₀,
      (∀ (ξ η : B → ℂ),
          (fderiv ℂ (fun (w : B → ℂ) ↦ (fderiv ℂ f w) η) z) ξ =
            ∑ u : VIII10A.Lbl cs,
              if F16.IsNonneg ↑u then
                ↑m *
                  ((CLFOLDOPP.pr M ↑u) ξ * (CLFOLDOPP.pr M ↑u) η / (CLFOLDOPP.pr M ↑u) z *
                    (fderiv ℂ f z) (CLFOLDOPP.cv ↑u))
              else 0) ∧
        (fderiv ℂ f z) z = (↑m * ↑χ.order + 2) / 2 * f z
```

Uses: [`F16.aPos`](#def-f16-apos), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`F16.Bicolouring`](#def-f16-bicolouring), [`VIII10A.Lbl`](#def-viii10a-lbl), [`F16.IsNonneg`](#def-f16-isnonneg), [`CLFOLDOPP.cv`](#def-clfoldopp-cv), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/IsolNotRel.lean`

<a id="def-r3even-fus"></a>
**`R3EVEN.fuS`** (line 40). The reflection `S` on the point vertices `(a, p)`.

```lean
def R3EVEN.fuS : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  if ∃ (i : B), χ.colour i = false ∧ v.root = -F16.simpleRoot i then { root := -v.root, colour := m, pt := -v.pt }
  else
    if ∃ (j : B), χ.colour j = true ∧ v.root = -F16.simpleRoot j then v
    else
      if ∃ (i : B), χ.colour i = false ∧ v.root = F16.simpleRoot i then
        if v.colour < m then { root := v.root, colour := m - v.colour, pt := v.pt }
        else { root := -v.root, colour := 1, pt := -v.pt }
      else
        { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false)) v.root, colour := m + 1 - v.colour,
          pt := -v.pt }
```

Uses: [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-r3even-fur"></a>
**`R3EVEN.fuR`** (line 50). The rotation `R` on the point vertices: the label goes by `P1OF.rotP`; the point is kept, except that it is negated in the two cases `α_j^m ↦ -α_j`, `j ∈ J`, and `-α_i ↦ α_i^1`, `i ∈ K`, where the root is negated.

```lean
def R3EVEN.fuR : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  if v.root ∈ F16.positiveRoots cs ∧ v.colour < m then { root := v.root, colour := v.colour + 1, pt := v.pt }
  else
    if
        (∃ (j : B), χ.colour j = true ∧ v.root = F16.simpleRoot j) ∨
          ∃ (i : B), χ.colour i = false ∧ v.root = -F16.simpleRoot i then
      { root := -v.root, colour := 1, pt := -v.pt }
    else
      { root := ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) v.root, colour := 1,
        pt := v.pt }
```

Uses: [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.positiveRoots`](#def-f16-positiveroots).

<a id="def-r3even-fuact"></a>
**`R3EVEN.fuAct`** (line 60). `w ∈ W` on the point vertices: `(a, p) ↦ (a, w p)`.

```lean
def R3EVEN.fuAct : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (v : FUSS.FussVtx B) ↦
  { root := v.root, colour := v.colour, pt := ((F16.CoxeterSystem.geometricRepresentation cs) w) v.pt }
```

Uses: [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation).

### File `Library/MilnorTools/LColFalse.lean`

<a id="def-fussray-turns"></a>
**`FUSSRAY.turns`** (line 36). The number of half turns of a point vertex `(a, p)`: `k - 1` for a label `b^k` or `-α_i` (colour 1), `i ∈ K`, and `m - 1` for `-α_j`, `j ∈ J`.

```lean
def FUSSRAY.turns : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  if ∃ (j : B), χ.colour j = true ∧ v.root = -F16.simpleRoot j then m - 1 else v.colour - 1
```

Uses: [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-fussray-phase"></a>
**`FUSSRAY.phase`** (line 40). The phase number `m t - (mh + 2) (turns)`, where `t` is the position of the label (`P1OF.pos`, from `0` to `mh + 1`) and `h` is the order of the Coxeter element.

```lean
def FUSSRAY.phase : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSS.FussVtx B → ℤ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (v : FUSS.FussVtx B) ↦
  ↑m * ↑(P1OF.pos χ m (v.root, v.colour)) - (↑m * ↑χ.order + 2) * ↑(FUSSRAY.turns χ m v)
```

Uses: [`FUSS.FussVtx`](#def-fuss-fussvtx), [`FUSSRAY.turns`](#def-fussray-turns), [`F16.Bicolouring`](#def-f16-bicolouring), [`P1OF.pos`](#def-p1of-pos), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fussray-ray"></a>
**`FUSSRAY.ray`** (line 44). The rays of the two copies, in `V ⊗ ℂ = V × V` (real part, imaginary part): with `ζ = exp(πi/(mh + 2))` and the phase number `n` of `v = (a, p)`, the vector `ρ₁(v) = ζ^n p` (`b = false`) and `ρ₂(v) = ζ^(n+1) p` (`b = true`).

```lean
def FUSSRAY.ray : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → FUSS.FussVtx B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (v : FUSS.FussVtx B) ↦
  (ROTCM.rotL B (Real.pi * (↑(FUSSRAY.phase χ m v) + if b = true then 1 else 0) / (↑m * ↑χ.order + 2))) (v.pt, 0)
```

Uses: [`FUSSRAY.phase`](#def-fussray-phase), [`ROTCM.rotL`](#def-rotcm-rotl), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fussray-cj"></a>
**`FUSSRAY.cj`** (line 49). Complex conjugation on `V ⊗ ℂ`.

```lean
def FUSSRAY.cj : {B : Type} → (B →₀ ℝ) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B : Type} (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦ (z.1, -z.2)
```

<a id="def-fussray-wl"></a>
**`FUSSRAY.wL`** (line 52). `w ∈ W` on `V ⊗ ℂ`.

```lean
def FUSSRAY.wL : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) w).prodMap ((F16.CoxeterSystem.geometricRepresentation cs) w)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation).

<a id="def-fussray-cpfmon"></a>
**`FUSSRAY.cpfmOn`** (line 57). The part of `CPF^(m)(W)` over a real subspace `Y` of `V`: the faces with all points in `Y`.

```lean
def FUSSRAY.cpfmOn : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] →
        [Finite W] →
          (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Submodule ℝ (B →₀ ℝ) → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (Y : Submodule ℝ (B →₀ ℝ)) ↦
  {t ∈ P1OF.cpfL cs χ m | ∀ v ∈ t, v.pt ∈ Y}
```

Uses: [`P1OF.cpfL`](#def-p1of-cpfl), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx).

<a id="def-fussray-rott"></a>
**`FUSSRAY.rotT`** (line 61). The vertex map `R^j ∘ w`, for `p = (j, w)`.

```lean
def FUSSRAY.rotT : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ × W → FUSS.FussVtx B → FUSS.FussVtx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℕ × W) (v : FUSS.FussVtx B) ↦
  (R3EVEN.fuR χ m)^[p.1] (R3EVEN.fuAct cs p.2 v)
```

Uses: [`R3EVEN.fuR`](#def-r3even-fur), [`F16.Bicolouring`](#def-f16-bicolouring), [`R3EVEN.fuAct`](#def-r3even-fuact), [`FUSS.FussVtx`](#def-fuss-fussvtx).

### File `Library/MilnorTools/ListOfFace.lean`

<a id="def-clstab-act"></a>
**`CLSTAB.act`** (line 39). The diagonal action of the group on the pairs of vectors.

```lean
def CLSTAB.act : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) ↦
  ((F16.CoxeterSystem.geometricRepresentation cs) g).prodMap ((F16.CoxeterSystem.geometricRepresentation cs) g)
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation).

### File `Library/MilnorTools/LocClosed.lean`

<a id="def-evmil-t"></a>
**`EVMIL.T`** (line 165). The coordinates of `z` in an orthonormal basis.

```lean
def EVMIL.T : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → {n : ℕ} → C86.Rlz cs n → (B → ℂ) → Fin n → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {n : ℕ} (R : C86.Rlz cs n)
    (z : B → ℂ) (k : Fin n) ↦
  ∑ b : B, z b * ↑((R.φ (F16.simpleRoot b)).ofLp k)
```

Uses: [`C86.EV`](#def-c86-ev), [`C86.Rlz`](#def-c86-rlz), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-evmil-sqq"></a>
**`EVMIL.sqQ`** (line 304). `∑ (α_i, α_j) q_i q_j`, the Coxeter form of the polynomial map `q`.

```lean
def EVMIL.sqQ : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → MvPolynomial B ℂ) → MvPolynomial B ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (q : B → MvPolynomial B ℂ) ↦
  ∑ i : B,
    ∑ j : B, MvPolynomial.C ↑(((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) * q i * q j
```

Uses: [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](#def-f16-simpleroot).

### File `Library/MilnorTools/LocOfDeriv.lean`

<a id="def-clhalf-zc"></a>
**`CLHALF.zc`** (line 65). Multiplication by `e^(iθ)` on `V_ℂ`.

```lean
def CLHALF.zc : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → ℝ → CLCHART.VC cs → CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (θ : ℝ) (e : CLCHART.VC cs) ↦
  (CLCHART.toVC cs) ((ROTCM.rotL B θ) ((CLCHART.toVC cs).symm e))
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](#def-clchart-tovc), [`ROTCM.rotL`](#def-rotcm-rotl), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc).

<a id="def-clhalf-cx"></a>
**`CLHALF.cx`** (line 78). The vector `u + i v`.

```lean
def CLHALF.cx : {B : Type} → (B → ℝ) → (B → ℝ) → B → ℂ :=
fun {B : Type} (u v : B → ℝ) (i : B) ↦ ↑(u i) + ↑(v i) * Complex.I
```

<a id="def-clhalf-cj"></a>
**`CLHALF.cj`** (line 95). Complex conjugation of `V_ℂ`.

```lean
def CLHALF.cj : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → CLCHART.VC cs → CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (e : CLCHART.VC cs) ↦
  (CLCHART.toVC cs) (((CLCHART.toVC cs).symm e).1, -((CLCHART.toVC cs).symm e).2)
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](#def-clchart-tovc), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc).

### File `Library/MilnorTools/NoMirrorTube.lean`

<a id="def-obedge-tube"></a>
**`OBEDGE.tube`** (line 42). The tube `C + iV` over the open chamber: `Re (α_j, z) > 0` for each simple root `α_j`.

```lean
def OBEDGE.tube : {B : Type} → [Fintype B] → [DecidableEq B] → CoxeterMatrix B → Set (B → ℂ) :=
fun {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) ↦
  {z : B → ℂ | ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) z).re}
```

Uses: [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`F16.simpleRoot`](#def-f16-simpleroot).

### File `Library/MilnorTools/NonnegOfRay.lean`

<a id="def-clfoldopp-pr"></a>
**`CLFOLDOPP.pr`** (line 131). The linear form `z ↦ (u, z)` on `V_ℂ` for a real vector `u`; `z` has its coordinates in the basis of the simple roots, and `( , )` is the complex bilinear extension of the reflection form (the roots have length 1).

```lean
def CLFOLDOPP.pr : {B : Type} → [Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℂ) →L[ℂ] ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) ↦
  ∑ i : B, ↑(((F16.CoxeterMatrix.geometricForm M) u) (F16.simpleRoot i)) • ContinuousLinearMap.proj i
```

Uses: [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-clfoldopp-cv"></a>
**`CLFOLDOPP.cv`** (line 135). A real vector as a point of `V_ℂ`.

```lean
def CLFOLDOPP.cv : {B : Type} → (B →₀ ℝ) → B → ℂ :=
fun {B : Type} (u : B →₀ ℝ) (i : B) ↦ ↑(u i)
```

<a id="def-clfoldopp-vc"></a>
**`CLFOLDOPP.vc`** (line 138). A point of `V_ℂ`, given as a pair (real part, imaginary part), as a complex coordinate vector.

```lean
def CLFOLDOPP.vc : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → CLCHART.VC cs → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (e : CLCHART.VC cs) ↦ CLHALF.cx e.1 e.2
```

Uses: [`CLHALF.cx`](#def-clhalf-cx), [`CLCHART.VC`](#def-clchart-vc).

### File `Library/MilnorTools/NumberEqAbs.lean`

<a id="def-p7c55s-spherewedgetop"></a>
**`P7C55S.sphereWedgeTop`** (line 84). The wedge of `k` spheres of dimension `d`, as an object of `TopCat`; in dimension `d < 0` it is the empty space (the sphere of dimension `-1`).

```lean
def P7C55S.sphereWedgeTop : ℤ → ℕ → TopCat :=
fun (d : ℤ) (k : ℕ) ↦ if d < 0 then ↧Empty else TopCat.sphereWedge fun (x : ULift.{0, 0} (Fin k)) ↦ d.toNat
```

Uses: [`TopCat.sphereWedge`](#def-topcat-spherewedge).

<a id="def-p7c55s-spherewedge"></a>
**`P7C55S.SphereWedge`** (line 89). The wedge of `k` spheres of dimension `d` as a space.

```lean
@[reducible] def P7C55S.SphereWedge : ℤ → ℕ → Type :=
fun (d : ℤ) (k : ℕ) ↦ ↑(P7C55S.sphereWedgeTop d k)
```

Uses: [`P7C55S.sphereWedgeTop`](#def-p7c55s-spherewedgetop).

### File `Library/MilnorTools/OmmNonneg.lean`

<a id="def-boundm-bvm"></a>
**`BOUNDM.BVm`** (line 63). `F` gives the boundary values of the solution `f` on `R`: `F` is continuous on the closure of `R` and equal to `f` on `R`.

```lean
def BOUNDM.BVm : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set (B → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (R : Set (B → ℂ)) (F : (B → ℂ) → ℂ) ↦
  (∀ z ∈ R, SOLM.IsSolm cs χ m F z) ∧ ContinuousOn F (closure R)
```

Uses: [`SOLM.IsSolm`](#def-solm-issolm), [`F16.Bicolouring`](#def-f16-bicolouring).

### File `Library/MilnorTools/OpenSumCongr.lean`

<a id="def-viii10a-lbl"></a>
**`VIII10A.Lbl`** (line 39). The labels.

```lean
@[reducible] def VIII10A.Lbl : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦ ↥(F16.aPos cs)
```

Uses: [`F16.aPos`](#def-f16-apos).

### File `Library/MilnorTools/PPAnBridge.lean`

<a id="def-orthm-isedgebasism"></a>
**`ORTHM.IsEdgeBasism`** (line 46). `p` is the EDGE BASIS of level `m`: solutions `p_j` on the tube `C + iV`, continuous on its closure, with `p_j(ω_i) = δ_ij`.

```lean
def ORTHM.IsEdgeBasism : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → (B → B →₀ ℝ) → (B → (B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (ω : B → B →₀ ℝ) (p : B → (B → ℂ) → ℂ) ↦
  (∀ (j : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p j)) ∧ ∀ (i j : B), p j (CLFOLDOPP.cv (ω i)) = if i = j then 1 else 0
```

Uses: [`BOUNDM.BVm`](#def-boundm-bvm), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLFOLDOPP.cv`](#def-clfoldopp-cv), [`OBEDGE.tube`](#def-obedge-tube).

<a id="def-orthm-isframem"></a>
**`ORTHM.IsFramem`** (line 59). `g` is a frame of level `m` at the regular point `e`: `n` solutions near `e` with independent gradients.

```lean
def ORTHM.IsFramem : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ((B → ℂ) → B → ℂ) → ↑(CLCHART.Reg cs) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (g : (B → ℂ) → B → ℂ) (e : ↑(CLCHART.Reg cs)) ↦
  (∀ (i : B), SOLM.IsSolm cs χ m (fun (z : B → ℂ) ↦ g z i) (CLFOLDOPP.vc cs ↑e)) ∧
    (fderiv ℂ g (CLFOLDOPP.vc cs ↑e)).IsInvertible
```

Uses: [`SOLM.IsSolm`](#def-solm-issolm), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLCHART.Reg`](#def-clchart-reg), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc).

### File `Library/MilnorTools/PfSubIff.lean`

<a id="def-p1of-laml"></a>
**`P1OF.lamL`** (line 35). `λ` of Section 4.1 on a label, the colour forgotten: `λ(b) = Σ_{j ∈ J} b_j ω_j - Σ_{i ∈ K} b_i ω_i`, where `J` is the class of the black nodes (colour `true`) and `K` the class of the white nodes (colour `false`); this is `TWU.lamV χ` (`λ(α_i) = ε_i ω_i`, `ε_i = 1` on black and `-1` on white nodes, `ω_i` the fundamental weights).

```lean
def P1OF.lamL : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) × ℕ → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (a : (B →₀ ℝ) × ℕ) ↦
  TWU.lamV χ a.1
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`TWU.lamV`](#def-twu-lamv).

<a id="def-p1of-rp"></a>
**`P1OF.RP`** (line 42). The paper's ROTATION on the almost positive roots (Section 4.1), `t_K t_J` (`t_J` first), `J` the black class (colour `true`), `K` the white class: `t_J` fixes `-α_i` for `i ∈ K` and is `c_J` elsewhere, `t_K` likewise.

```lean
def P1OF.RP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (x : B →₀ ℝ) ↦
  if ∃ (j : B), χ.colour j = true ∧ x = F16.simpleRoot j then -x
  else
    if ∃ (i : B), χ.colour i = false ∧ x = -F16.simpleRoot i then -x
    else ((F16.CoxeterSystem.geometricRepresentation cs) (χ.prod false * χ.prod true)) x
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-p1of-rotp"></a>
**`P1OF.rotP`** (line 53). The ROTATION `R` of the labels (Section 4.1): `b^k ↦ b^(k+1)` for a positive root `b` and `k < m`; on `b^m` and on `-α_i` it is `t_K t_J` (`RP`), the result getting the colour `1`.

```lean
def P1OF.rotP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if a.1 ∈ F16.positiveRoots cs ∧ a.2 < m then (a.1, a.2 + 1) else (P1OF.RP χ a.1, 1)
```

Uses: [`P1OF.RP`](#def-p1of-rp), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.positiveRoots`](#def-f16-positiveroots).

<a id="def-p1of-compatp"></a>
**`P1OF.CompatP`** (line 59). COMPATIBLE (Section 4.1): the `R`-invariant relation in which `-α_i` and `a` are compatible iff `a_i = 0`, in the exists form: for some `n` and `i`, `R^n a = -α_i` and the `α_i`-coefficient of `R^n b` is `0` (that the relation exists and is symmetric, and every orbit meets a `-α_i`, is cited: (Z2), [4, Theorem 3.4]).

```lean
def P1OF.CompatP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a b : (B →₀ ℝ) × ℕ) ↦
  ∃ (n : ℕ) (i : B), (P1OF.rotP χ m)^[n] a = (-F16.simpleRoot i, 1) ∧ ((P1OF.rotP χ m)^[n] b).1 i = 0
```

Uses: [`P1OF.rotP`](#def-p1of-rotp), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-p1of-gammap"></a>
**`P1OF.gammaP`** (line 66). The `m`-CLUSTER COMPLEX of Section 4.1 for the colouring `(J, K)` (`J` black): the sets of labels (`FUSS.labelsM`) that are pairwise compatible.

```lean
def P1OF.gammaP : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Finset (Finset ((B →₀ ℝ) × ℕ)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {f ∈ (FUSS.labelsM cs m).powerset | ∀ a ∈ f, ∀ b ∈ f, a ≠ b → P1OF.CompatP χ m a b}
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.labelsM`](#def-fuss-labelsm), [`P1OF.CompatP`](#def-p1of-compatp).

<a id="def-p1of-inslice"></a>
**`P1OF.InSlice`** (line 79). The root `b` lies in SLICE `s` (Section 4.1): `1 ≤ s ≤ h` (`h = χ.order`, the order of `c_J c_K`) and `b = c_J c_K c_J ⋯ α_i` (`s - 1` factors, starting with `c_J`) with `i ∈ J` for `s` odd and `i ∈ K` for `s` even.

```lean
def P1OF.InSlice : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (s : ℕ)
    (b : B →₀ ℝ) ↦
  1 ≤ s ∧
    s ≤ χ.order ∧
      ∃ (i : B),
        χ.colour i = decide (s % 2 = 1) ∧
          ((F16.CoxeterSystem.geometricRepresentation cs) (F16.altProd (χ.prod true) (χ.prod false) (s - 1)))
              (F16.simpleRoot i) =
            b
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.altProd`](#def-f16-altprod), [`F16.Bicolouring.prod`](#def-f16-bicolouring-prod), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-p1of-sliceof"></a>
**`P1OF.sliceOf`** (line 85). The slice of a root: the least `s` with `InSlice χ s b` (each positive root lies in exactly one slice, (Z1), cited).

```lean
def P1OF.sliceOf : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (b : B →₀ ℝ) ↦
  sInf {s : ℕ | P1OF.InSlice χ s b}
```

Uses: [`P1OF.InSlice`](#def-p1of-inslice), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-p1of-pos"></a>
**`P1OF.pos`** (line 90). The POSITION of a label (Section 4.1): `pos(-α_i) = 0` for `i ∈ K`, `pos(b^k) = s + (k - 1) h` for `b` in slice `s`, and `pos(-α_j) = m h + 1` for `j ∈ J`.

```lean
def P1OF.pos : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → ℕ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  if ∃ (i : B), χ.colour i = false ∧ a.1 = -F16.simpleRoot i then 0
  else
    if ∃ (j : B), χ.colour j = true ∧ a.1 = -F16.simpleRoot j then m * χ.order + 1
    else P1OF.sliceOf χ a.1 + (a.2 - 1) * χ.order
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`P1OF.sliceOf`](#def-p1of-sliceof), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-p1of-pf"></a>
**`P1OF.pf`** (line 125). The face `[f, z] = {(a, z λ(a)) : a ∈ f}` (Section 5.1), a vertex being (root, colour, point).

```lean
def P1OF.pf : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {cs : CoxeterSystem M W} → F16.Bicolouring cs → Finset ((B →₀ ℝ) × ℕ) → W → Finset (FUSS.FussVtx B) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (f : Finset ((B →₀ ℝ) × ℕ)) (z : W) ↦
  Finset.image
    (fun (a : (B →₀ ℝ) × ℕ) ↦
      { root := a.1, colour := a.2, pt := ((F16.CoxeterSystem.geometricRepresentation cs) z) (P1OF.lamL χ a) })
    f
```

Uses: [`P1OF.lamL`](#def-p1of-laml), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx).

<a id="def-p1of-cpfl"></a>
**`P1OF.cpfL`** (line 131). `CPF^(m)(W)` as in Section 5.1: the faces `[f, z]`, `f` a face of the `m`-cluster complex `gammaP`, `z ∈ W`.

```lean
def P1OF.cpfL : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Fintype B] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Finset (Finset (FUSS.FussVtx B)) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Finset.image (fun (p : Finset ((B →₀ ℝ) × ℕ) × W) ↦ P1OF.pf χ p.1 p.2) (P1OF.gammaP χ m ×ˢ Finset.univ)
```

Uses: [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`P1OF.pf`](#def-p1of-pf), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`P1OF.gammaP`](#def-p1of-gammap).

### File `Library/MilnorTools/PlanCloses.lean`

<a id="def-even-deg"></a>
**`EVEN.deg`** (line 53). The degree `d = (m/2) h + 1` of the flat map.

```lean
def EVEN.deg : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  m / 2 * χ.order + 1
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-even-rc"></a>
**`EVEN.rc`** (line 56). A real vector as a point of `V_ℂ` (`OBEDGE.re2c`).

```lean
def EVEN.rc : {B : Type} → (B → ℝ) → B → ℂ :=
fun {B : Type} (v : B → ℝ) (i : B) ↦ ↑(v i)
```

<a id="def-even-wc"></a>
**`EVEN.wC`** (line 59). The action of `g` on `V_ℂ` (the map `CLHREAL.wC`).

```lean
def EVEN.wC : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) (z : B → ℂ) ↦
  ∑ k : B, z k • CLFOLDOPP.cv (((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.simpleRoot k))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`CLFOLDOPP.cv`](#def-clfoldopp-cv), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-even-rg"></a>
**`EVEN.Rg`** (line 62). The points on no mirror (`POLYM.Rg`).

```lean
def EVEN.Rg : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  {z : B → ℂ | ∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → (CLFOLDOPP.pr M ↑u) z ≠ 0}
```

Uses: [`F16.aPos`](#def-f16-apos), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`VIII10A.Lbl`](#def-viii10a-lbl), [`F16.IsNonneg`](#def-f16-isnonneg).

<a id="def-even-cham"></a>
**`EVEN.Cham`** (line 65). The open chamber.

```lean
def EVEN.Cham : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℂ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦
  {z : B → ℂ | ∃ (v : B → ℝ), z = EVEN.rc v ∧ ∀ (j : B), 0 < ((CLFOLDOPP.pr M (F16.simpleRoot j)) (EVEN.rc v)).re}
```

Uses: [`EVEN.rc`](#def-even-rc), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-even-ep"></a>
**`EVEN.ep`** (line 68). The sign `ε_j`: `1` at the colour `0`, `(-1)^(m/2)` at the colour `1`.

```lean
def EVEN.ep : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → B → ℝ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (j : B) ↦
  if χ.colour j = true then (-1) ^ (m / 2) else 1
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-even-isq"></a>
**`EVEN.IsQ`** (line 74). **`Q` is the equivariant flat map of the even level `m`**.

```lean
structure EVEN.IsQ {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (m : ℕ) (Q : (B → ℂ) → B → ℂ) : Prop
number of parameters: 10
fields:
  EVEN.IsQ.ana : ∀ (z : B → ℂ), AnalyticAt ℂ Q z
  EVEN.IsQ.hom : ∀ (c : ℂ) (z : B → ℂ), Q (c • z) = c ^ EVEN.deg χ m • Q z
  EVEN.IsQ.grow : ∃ (δ : ℝ), 0 < δ ∧ ∀ (z : B → ℂ), δ * ‖z‖ ^ EVEN.deg χ m ≤ ‖Q z‖
  EVEN.IsQ.equi : ∀ (g : W) (z : B → ℂ), Q (EVEN.wC cs g z) = EVEN.wC cs g (Q z)
  EVEN.IsQ.real : ∀ (z : B → ℂ), (Q fun (i : B) ↦ (starRingEnd ℂ) (z i)) = fun (i : B) ↦ (starRingEnd ℂ) (Q z i)
  EVEN.IsQ.inv : ∀ (z : B → ℂ), (fderiv ℂ Q z).IsInvertible ↔ z ∈ EVEN.Rg cs
  EVEN.IsQ.sol : ∀ z₀ ∈ EVEN.Rg cs,
      ∀ (f : (B → ℂ) → ℂ),
        SOLM.IsSolm cs χ m f z₀ ↔ ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, f z = ∑ i : B, c i * Q z i
  EVEN.IsQ.chm : ∀ z ∈ EVEN.Cham M, ∀ (j : B), 0 < EVEN.ep χ m j * ((CLFOLDOPP.pr M (F16.simpleRoot j)) (Q z)).re
constructor:
  EVEN.IsQ.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {Q : (B → ℂ) → B → ℂ} (ana : ∀ (z : B → ℂ), AnalyticAt ℂ Q z)
    (hom : ∀ (c : ℂ) (z : B → ℂ), Q (c • z) = c ^ EVEN.deg χ m • Q z)
    (grow : ∃ (δ : ℝ), 0 < δ ∧ ∀ (z : B → ℂ), δ * ‖z‖ ^ EVEN.deg χ m ≤ ‖Q z‖)
    (equi : ∀ (g : W) (z : B → ℂ), Q (EVEN.wC cs g z) = EVEN.wC cs g (Q z))
    (real : ∀ (z : B → ℂ), (Q fun (i : B) ↦ (starRingEnd ℂ) (z i)) = fun (i : B) ↦ (starRingEnd ℂ) (Q z i))
    (inv : ∀ (z : B → ℂ), (fderiv ℂ Q z).IsInvertible ↔ z ∈ EVEN.Rg cs)
    (sol :
      ∀ z₀ ∈ EVEN.Rg cs,
        ∀ (f : (B → ℂ) → ℂ),
          SOLM.IsSolm cs χ m f z₀ ↔ ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, f z = ∑ i : B, c i * Q z i)
    (chm : ∀ z ∈ EVEN.Cham M, ∀ (j : B), 0 < EVEN.ep χ m j * ((CLFOLDOPP.pr M (F16.simpleRoot j)) (Q z)).re) :
    EVEN.IsQ cs χ m Q
```

Uses: [`EVEN.Rg`](#def-even-rg), [`SOLM.IsSolm`](#def-solm-issolm), [`EVEN.ep`](#def-even-ep), [`EVEN.wC`](#def-even-wc), [`EVEN.deg`](#def-even-deg), [`CLFOLDOPP.pr`](#def-clfoldopp-pr), [`EVEN.Cham`](#def-even-cham), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.simpleRoot`](#def-f16-simpleroot).

### File `Library/MilnorTools/PlanOddOfOne.lean`

<a id="def-oddplan-us"></a>
**`ODDPLAN.uS`** (line 104). The real form of the fan in the edge basis: on the tube `C + iV` it is the real span of `p_j` (colour FALSE) and `i^m p_j` (colour TRUE).

```lean
def ODDPLAN.uS : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → B → ℂ :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (j : B) ↦
  if χ.colour j = true then Complex.I ^ m else 1
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-oddplan-goal"></a>
**`ODDPLAN.GOAL`** (line 207). The goal for the levels in `E`.

```lean
def ODDPLAN.GOAL : (ℕ → Prop) → Prop :=
fun (E : ℕ → Prop) ↦
  ∀ (B W : Type) [inst : Fintype B] [inst_1 : DecidableEq B] (M : CoxeterMatrix B) [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W),
    F16.IsIrreducible M →
      ∀ (χ : F16.Bicolouring cs) (m : ℕ),
        E m →
          ∀ (st : B → B),
            (∀ (i : B),
                ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                  -F16.simpleRoot (st i)) →
              HOLM.HolFormm cs χ st m
```

Uses: [`F16.IsIrreducible`](#def-f16-isirreducible), [`FUSSPL.Fw`](#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`HOLM.HolFormm`](#def-holm-holformm), [`F16.simpleRoot`](#def-f16-simpleroot), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `Library/MilnorTools/ProjOnLine.lean`

<a id="def-foldu-cval"></a>
**`FOLDU.cval`** (line 44). A point of `V_ℂ` is a pair `z = (x, y)`, for `x + i y`.

```lean
def FOLDU.cval.{u_1} : {E : Type u_1} → [inst : NormedAddCommGroup E] → [InnerProductSpace ℝ E] → E → E × E → ℂ :=
fun {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : E) (z : E × E) ↦
  { re := inner ℝ b z.1, im := inner ℝ b z.2 }
```

### File `Library/MilnorTools/PureMinusOne.lean`

<a id="def-twm-corootpair"></a>
**`TWM.corootPair`** (line 686 of `Library/MilnorTools/PureMinusOneParts/Part1.lean`). The number `2 B(x, α_i) / B(α_i, α_i)`: the pairing of `x` with the simple coroot of `α_i`.

```lean
def TWM.corootPair : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → B → ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (x : B →₀ ℝ) (i : B) ↦
  2 * ((F16.CoxeterMatrix.geometricForm M) x) (F16.simpleRoot i) /
    ((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot i)
```

Uses: [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](#def-f16-simpleroot).

<a id="def-twm-fundw"></a>
**`TWM.fundW`** (line 691 of `Library/MilnorTools/PureMinusOneParts/Part1.lean`). The fundamental weight `ω_m`: a vector with `(ω_m, α_j^∨) = 1` for `j = m` and `0` otherwise.

```lean
def TWM.fundW : {B : Type} → CoxeterMatrix B → B → B →₀ ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (m : B) ↦
  Classical.epsilon fun (x : B →₀ ℝ) ↦ ∀ (j : B), TWM.corootPair M x j = if j = m then 1 else 0
```

Uses: [`TWM.corootPair`](#def-twm-corootpair).

<a id="def-twu-epscol"></a>
**`TWU.epsCol`** (line 724 of `Library/MilnorTools/PureMinusOneParts/Part1.lean`). `ε_i`: `+1` on black nodes, `-1` on white nodes.

```lean
def TWU.epsCol : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → B → ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) ↦
  if χ.colour i = true then 1 else -1
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-twu-lamv"></a>
**`TWU.lamV`** (line 728 of `Library/MilnorTools/PureMinusOneParts/Part1.lean`). `λ`: the linear map with `λ(α_i) = ε_i ω_i`, i.e.

```lean
def TWU.lamV : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B →₀ ℝ) → B →₀ ℝ :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (x : B →₀ ℝ) ↦
  x.sum fun (i : B) (t : ℝ) ↦ (t * TWU.epsCol χ i) • TWM.fundW M i
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`TWU.epsCol`](#def-twu-epscol), [`TWM.fundW`](#def-twm-fundw).

### File `Library/MilnorTools/RankMapField.lean`

<a id="def-c86-ev"></a>
**`C86.EV`** (line 546). The Euclidean space `ℝ^n`.

```lean
@[reducible] def C86.EV : ℕ → Type :=
fun (n : ℕ) ↦ EuclideanSpace ℝ (Fin n)
```

<a id="def-c86-rlz"></a>
**`C86.Rlz`** (line 573). The geometric representation as a group of isometries of a Euclidean space.

```lean
structure C86.Rlz {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (n : ℕ) : Type
number of parameters: 6
fields:
  C86.Rlz.φ : (B →₀ ℝ) ≃ₗ[ℝ] C86.EV n
  C86.Rlz.f : W →* C86.EV n ≃ₗᵢ[ℝ] C86.EV n
  C86.Rlz.inner : ∀ (x y : B →₀ ℝ), inner ℝ (self.φ x) (self.φ y) = ((F16.CoxeterMatrix.geometricForm M) x) y
  C86.Rlz.apply : ∀ (w : W) (v : B →₀ ℝ),
      (self.f w) (self.φ v) = self.φ (((F16.CoxeterSystem.geometricRepresentation cs) w) v)
constructor:
  C86.Rlz.mk {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {n : ℕ} (φ : (B →₀ ℝ) ≃ₗ[ℝ] C86.EV n)
    (f : W →* C86.EV n ≃ₗᵢ[ℝ] C86.EV n)
    (inner : ∀ (x y : B →₀ ℝ), inner ℝ (φ x) (φ y) = ((F16.CoxeterMatrix.geometricForm M) x) y)
    (apply : ∀ (w : W) (v : B →₀ ℝ), (f w) (φ v) = φ (((F16.CoxeterSystem.geometricRepresentation cs) w) v)) :
    C86.Rlz cs n
```

Uses: [`C86.EV`](#def-c86-ev), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform).

<a id="def-c86-rlz-g"></a>
**`C86.Rlz.G`** (line 606). The image group.

```lean
@[reducible] def C86.Rlz.G : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → {n : ℕ} → C86.Rlz cs n → Subgroup (C86.EV n ≃ₗᵢ[ℝ] C86.EV n) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {n : ℕ} (R : C86.Rlz cs n) ↦ R.f.range
```

Uses: [`C86.Rlz`](#def-c86-rlz), [`C86.EV`](#def-c86-ev).

### File `Library/MilnorTools/RegSmulIff.lean`

<a id="def-clchart-vc"></a>
**`CLCHART.VC`** (line 93). `V_ℂ = V + iV`, a pair `(real part, imaginary part)` in the coordinates of the simple roots, with the product topology.

```lean
def CLCHART.VC : {B W : Type} → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (x : CoxeterSystem M W) ↦ (B → ℝ) × (B → ℝ)
```

<a id="def-clchart-insttopologicalspacevc"></a>
**`CLCHART.instTopologicalSpaceVC`** (line 97). An instance: `TopologicalSpace (CLCHART.VC cs)`.

```lean
@[instance_reducible] def CLCHART.instTopologicalSpaceVC : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → TopologicalSpace (CLCHART.VC cs) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦ CLCHART.instTopologicalSpaceVC._aux_1 cs
```

Uses: [`CLCHART.VC`](#def-clchart-vc).

<a id="def-clchart-instaddcommgroupvc"></a>
**`CLCHART.instAddCommGroupVC`** (line 99). An instance: `AddCommGroup (CLCHART.VC cs)`.

```lean
@[instance_reducible] def CLCHART.instAddCommGroupVC : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → AddCommGroup (CLCHART.VC cs) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  { zero := CLCHART.instAddCommGroupVC._aux_1 cs, add := CLCHART.instAddCommGroupVC._aux_3 cs,
    add_assoc := CLCHART.instAddCommGroupVC._proof_5 cs, zero_add := CLCHART.instAddCommGroupVC._proof_6 cs,
    add_zero := CLCHART.instAddCommGroupVC._proof_7 cs, nsmul := CLCHART.instAddCommGroupVC._aux_8 cs,
    nsmul_zero := CLCHART.instAddCommGroupVC._proof_10 cs, nsmul_succ := CLCHART.instAddCommGroupVC._proof_11 cs,
    neg := CLCHART.instAddCommGroupVC._aux_12 cs, sub := CLCHART.instAddCommGroupVC._aux_14 cs,
    zsmul := CLCHART.instAddCommGroupVC._aux_16 cs, sub_eq_add_neg := CLCHART.instAddCommGroupVC._proof_18 cs,
    zsmul_zero' := CLCHART.instAddCommGroupVC._proof_19 cs, zsmul_succ' := CLCHART.instAddCommGroupVC._proof_20 cs,
    zsmul_neg' := CLCHART.instAddCommGroupVC._proof_21 cs, neg_add_cancel := CLCHART.instAddCommGroupVC._proof_22 cs,
    add_comm := CLCHART.instAddCommGroupVC._proof_23 cs }
```

Uses: [`CLCHART.VC`](#def-clchart-vc).

<a id="def-clchart-instmodulerealvc"></a>
**`CLCHART.instModuleRealVC`** (line 101). An instance: `_root_.Module ℝ (CLCHART.VC cs)`.

```lean
@[instance_reducible] def CLCHART.instModuleRealVC : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → _root_.Module ℝ (CLCHART.VC cs) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  { smul := CLCHART.instModuleRealVC._aux_1 cs, mul_smul := CLCHART.instModuleRealVC._proof_3 cs,
    one_smul := CLCHART.instModuleRealVC._proof_4 cs, smul_zero := CLCHART.instModuleRealVC._proof_5 cs,
    smul_add := CLCHART.instModuleRealVC._proof_6 cs, add_smul := CLCHART.instModuleRealVC._proof_7 cs,
    zero_smul := CLCHART.instModuleRealVC._proof_8 cs }
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.VC`](#def-clchart-vc).

<a id="def-clchart-tovc"></a>
**`CLCHART.toVC`** (line 103). The pair of coordinate vectors of a pair of vectors.

```lean
def CLCHART.toVC : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → ((B →₀ ℝ) × (B →₀ ℝ)) ≃ₗ[ℝ] CLCHART.VC cs :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) ↦
  (Finsupp.linearEquivFunOnFinite ℝ ℝ B).prodCongr (Finsupp.linearEquivFunOnFinite ℝ ℝ B)
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc).

<a id="def-clchart-instmulactionvc"></a>
**`CLCHART.instMulActionVC`** (line 107). `W` acts on `V_ℂ` by the reflection representation on both parts.

```lean
@[instance_reducible] def CLCHART.instMulActionVC : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → MulAction W (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  { smul := fun (g : W) (e : CLCHART.VC cs) ↦ (CLCHART.toVC cs) ((CLSTAB.act cs g) ((CLCHART.toVC cs).symm e)),
    mul_smul := CLCHART.instMulActionVC._proof_1 cs, one_smul := CLCHART.instMulActionVC._proof_2 cs }
```

Uses: [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`CLCHART.toVC`](#def-clchart-tovc), [`CLCHART.VC`](#def-clchart-vc), [`CLSTAB.act`](#def-clstab-act), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc).

<a id="def-clchart-reg"></a>
**`CLCHART.Reg`** (line 118). The complement of the complexified reflecting hyperplanes: no reflection of `W` fixes the point.

```lean
def CLCHART.Reg : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → Set (CLCHART.VC cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  {e : CLCHART.VC cs | ∀ (t : W), cs.IsReflection t → t • e ≠ e}
```

Uses: [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc).

<a id="def-clchart-instmulactionelemvcreg"></a>
**`CLCHART.instMulActionElemVCReg`** (line 124). An instance: `MulAction W ↑(CLCHART.Reg cs)`.

```lean
@[instance_reducible] def CLCHART.instMulActionElemVCReg : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [inst_3 : Finite W] → (cs : CoxeterSystem M W) → MulAction W ↑(CLCHART.Reg cs) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  { smul := fun (g : W) (e : ↑(CLCHART.Reg cs)) ↦ ⟨g • ↑e, CLCHART.instMulActionElemVCReg._proof_1 cs g e⟩,
    mul_smul := CLCHART.instMulActionElemVCReg._proof_2 cs, one_smul := CLCHART.instMulActionElemVCReg._proof_3 cs }
```

Uses: [`CLCHART.Reg`](#def-clchart-reg), [`CLCHART.VC`](#def-clchart-vc), [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc).

### File `Library/MilnorTools/RemovableFinite.lean`

<a id="def-linez-endv"></a>
**`LINEZ.EndV`** (line 46). `End(V_ℂ)`.

```lean
@[reducible] def LINEZ.EndV : (B : Type) → [Fintype B] → Type :=
fun (B : Type) [Fintype B] ↦ (B → ℂ) →L[ℂ] B → ℂ
```

<a id="def-linez-gc"></a>
**`LINEZ.gC`** (line 60). The action of `g ∈ W` on `V_ℂ` in coordinates, as a complex linear map (the images of the simple roots are the columns).

```lean
def LINEZ.gC : {B W : Type} →
  [inst : Fintype B] → {M : CoxeterMatrix B} → [inst_1 : Group W] → CoxeterSystem M W → W → LINEZ.EndV B :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) ↦
  ∑ i : B,
    (ContinuousLinearMap.proj i).smulRight
      (CLFOLDOPP.cv (((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.simpleRoot i)))
```

Uses: [`LINEZ.EndV`](#def-linez-endv), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`CLFOLDOPP.cv`](#def-clfoldopp-cv), [`F16.simpleRoot`](#def-f16-simpleroot).

### File `Library/MilnorTools/RhoSimple.lean`

<a id="def-viii11m-ip"></a>
**`VIII11M.ip`** (line 52). The printed inner product `⟨u, v⟩`, with `⟨α, α⟩ = 2` for the roots.

```lean
def VIII11M.ip : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) →ₗ[ℝ] ℝ :=
fun {B : Type} (M : CoxeterMatrix B) ↦ 2 • F16.CoxeterMatrix.geometricForm M
```

Uses: [`F16.CoxeterMatrix.geometricForm`](#def-f16-coxetermatrix-geometricform).

<a id="def-viii11m-bk"></a>
**`VIII11M.bk`** (line 55). The printed bracket `⟨y | x⟩ = ⟨d_y, l_x⟩` of two places.

```lean
def VIII11M.bk : {B W : Type} →
  [Fintype B] →
    [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ × B → ℤ × B → ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (y x : ℤ × B) ↦
  ((VIII11M.ip M) (FUSSPL.dv χ y)) (FUSSPL.lv χ x)
```

Uses: [`FUSSPL.dv`](#def-fusspl-dv), [`VIII11M.ip`](#def-viii11m-ip), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSSPL.lv`](#def-fusspl-lv).

<a id="def-viii11m-lp"></a>
**`VIII11M.Lp`** (line 58). `L = mh + 2`.

```lean
def VIII11M.Lp : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℤ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ↑m * ↑χ.order + 2
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-viii11m-sl"></a>
**`VIII11M.SL`** (line 61). `x` and `y` are lifts of one `m`-label: they are in one orbit of `sh_m`.

```lean
def VIII11M.SL : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x y : ℤ × B) ↦
  ∃ (k : ℤ), y = FUSSPL.shk χ st m k x
```

Uses: [`FUSSPL.shk`](#def-fusspl-shk), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-cp"></a>
**`VIII11M.Cp`** (line 64). The `m`-labels of `x` and `y` are compatible: `⟨y' | x'⟩ = 0` for the lifts `x'` of one and `y'` of the other with `0 ≤ t_x' - t_y' ≤ L - 1`.

```lean
def VIII11M.Cp : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x y : ℤ × B) ↦
  ∀ (x' y' : ℤ × B),
    VIII11M.SL χ st m x x' →
      VIII11M.SL χ st m y y' → 0 ≤ x'.1 - y'.1 → x'.1 - y'.1 ≤ VIII11M.Lp χ m - 1 → VIII11M.bk χ y' x' = 0
```

Uses: [`VIII11M.bk`](#def-viii11m-bk), [`VIII11M.Lp`](#def-viii11m-lp), [`VIII11M.SL`](#def-viii11m-sl), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-ispc"></a>
**`VIII11M.IsPC`** (line 68). `C` is the set of all lifts of a set of pairwise compatible `m`-labels.

```lean
structure VIII11M.IsPC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) : Prop
number of parameters: 10
fields:
  VIII11M.IsPC.pl : ∀ x ∈ C, FUSSPL.IsPl χ x
  VIII11M.IsPC.sh : ∀ x ∈ C, ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ C
  VIII11M.IsPC.cp : ∀ x ∈ C, ∀ y ∈ C, ¬VIII11M.SL χ st m x y → VIII11M.Cp χ st m x y
constructor:
  VIII11M.IsPC.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {C : Set (ℤ × B)} (pl : ∀ x ∈ C, FUSSPL.IsPl χ x)
    (sh : ∀ x ∈ C, ∀ (k : ℤ), FUSSPL.shk χ st m k x ∈ C)
    (cp : ∀ x ∈ C, ∀ y ∈ C, ¬VIII11M.SL χ st m x y → VIII11M.Cp χ st m x y) : VIII11M.IsPC χ st m C
```

Uses: [`FUSSPL.shk`](#def-fusspl-shk), [`VIII11M.Cp`](#def-viii11m-cp), [`VIII11M.SL`](#def-viii11m-sl), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSSPL.IsPl`](#def-fusspl-ispl).

<a id="def-viii11m-iscl"></a>
**`VIII11M.IsCl`** (line 74). An `m`-CLUSTER (as the set of its lifts): a maximal set of pairwise compatible `m`-labels.

```lean
def VIII11M.IsCl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) ↦
  Maximal (VIII11M.IsPC χ st m) C
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`VIII11M.IsPC`](#def-viii11m-ispc).

<a id="def-viii11m-wn"></a>
**`VIII11M.Wn`** (line 78). The lifts of `C` in the window `[s, s + L - 1]`.

```lean
def VIII11M.Wn : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → ℤ → Finset (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C : Set (ℤ × B)) (s : ℤ) ↦
  {x ∈ Finset.Icc s (s + VIII11M.Lp χ m - 1) ×ˢ Finset.univ | x ∈ C}
```

Uses: [`VIII11M.Lp`](#def-viii11m-lp), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-cl"></a>
**`VIII11M.cl`** (line 530). The class `[x; y]` of the pair `(x, y)` for the relation `[sh_m x; (-1)^m y] = [x; y]`, as the set of its pairs.

```lean
def VIII11M.cl : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ × B → (B →₀ ℝ) → Set ((ℤ × B) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x : ℤ × B) (y : B →₀ ℝ) ↦
  {p : (ℤ × B) × (B →₀ ℝ) | ∃ (k : ℤ), p = (FUSSPL.shk χ st m k x, FUSSPL.sgv (↑m * k) y)}
```

Uses: [`FUSSPL.shk`](#def-fusspl-shk), [`FUSSPL.sgv`](#def-fusspl-sgv), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-fac"></a>
**`VIII11M.fac`** (line 534). `[C, g]_s = {[a; g l_a] : a ∈ C a lift in [s, s + L - 1]}`.

```lean
def VIII11M.fac : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → W → ℤ → Set (Set ((ℤ × B) × (B →₀ ℝ))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (g : W) (s : ℤ) ↦
  {v : Set ((ℤ × B) × (B →₀ ℝ)) |
    ∃ a ∈ VIII11M.Wn χ m C s,
      v = VIII11M.cl χ st m a (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ a))}
```

Uses: [`VIII11M.Wn`](#def-viii11m-wn), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSSPL.lv`](#def-fusspl-lv), [`VIII11M.cl`](#def-viii11m-cl).

<a id="def-viii11m-fct"></a>
**`VIII11M.Fct`** (line 543). `A` is a facet over the `m`-cluster `C` with the vectors `y_a` and the elements `f_s`.

```lean
structure VIII11M.Fct {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W)
  (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) : Prop
number of parameters: 13
fields:
  VIII11M.Fct.clu : VIII11M.IsCl χ st m C
  VIII11M.Fct.vec : ∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), v ∈ A ↔ ∃ a ∈ C, v = VIII11M.cl χ st m a (y a)
  VIII11M.Fct.tw : ∀ a ∈ C, y (FUSSPL.shk χ st m 1 a) = FUSSPL.sgv (↑m) (y a)
  VIII11M.Fct.el : ∀ (s : ℤ),
      ∀ a ∈ VIII11M.Wn χ m C s, y a = ((F16.CoxeterSystem.geometricRepresentation cs) (f s)) (FUSSPL.lv χ a)
constructor:
  VIII11M.Fct.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {C : Set (ℤ × B)} {y : ℤ × B → B →₀ ℝ} {f : ℤ → W}
    {A : Set (Set ((ℤ × B) × (B →₀ ℝ)))} (clu : VIII11M.IsCl χ st m C)
    (vec : ∀ (v : Set ((ℤ × B) × (B →₀ ℝ))), v ∈ A ↔ ∃ a ∈ C, v = VIII11M.cl χ st m a (y a))
    (tw : ∀ a ∈ C, y (FUSSPL.shk χ st m 1 a) = FUSSPL.sgv (↑m) (y a))
    (el :
      ∀ (s : ℤ),
        ∀ a ∈ VIII11M.Wn χ m C s, y a = ((F16.CoxeterSystem.geometricRepresentation cs) (f s)) (FUSSPL.lv χ a)) :
    VIII11M.Fct χ st m C y f A
```

Uses: [`FUSSPL.shk`](#def-fusspl-shk), [`VIII11M.Wn`](#def-viii11m-wn), [`FUSSPL.sgv`](#def-fusspl-sgv), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSSPL.lv`](#def-fusspl-lv), [`VIII11M.cl`](#def-viii11m-cl), [`VIII11M.IsCl`](#def-viii11m-iscl).

<a id="def-viii11m-lkv"></a>
**`VIII11M.LkV`** (line 551). Definition 11.5: the ordered pair `(v, v')` of vertices is LINKED.

```lean
def VIII11M.LkV : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  ∃ (x : ℤ × B) (x' : ℤ × B) (g : W),
    FUSSPL.IsPl χ x ∧
      FUSSPL.IsPl χ x' ∧
        0 ≤ x'.1 - x.1 ∧
          x'.1 - x.1 ≤ VIII11M.Lp χ m - 1 ∧
            v = VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x)) ∧
              v' = VIII11M.cl χ st m x' (((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSPL.lv χ x')) ∧
                (x'.1 - x.1 ≤ ↑χ.order ∨ VIII11M.bk χ x x' = 0)
```

Uses: [`VIII11M.bk`](#def-viii11m-bk), [`VIII11M.Lp`](#def-viii11m-lp), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSSPL.lv`](#def-fusspl-lv), [`FUSSPL.IsPl`](#def-fusspl-ispl), [`VIII11M.cl`](#def-viii11m-cl), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-viii11m-linked"></a>
**`VIII11M.Linked`** (line 557). The ordered pair `(A, A')` of facets is LINKED.

```lean
def VIII11M.Linked : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Set (Set ((ℤ × B) × (B →₀ ℝ))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) ↦
  ∀ v ∈ A, ∀ v' ∈ A', VIII11M.LkV χ st m v v'
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`VIII11M.LkV`](#def-viii11m-lkv).

<a id="def-viii11m-isg"></a>
**`VIII11M.IsG`** (line 925). `d_b = Σ_{a ∈ C, 0 ≤ t_b - t_a ≤ L - 1} G_ab d_a` for all lifts `b` of `D`.

```lean
def VIII11M.IsG : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Set (ℤ × B) → Set (ℤ × B) → (ℤ × B → ℤ × B → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (C D : Set (ℤ × B)) (G : ℤ × B → ℤ × B → ℝ) ↦
  ∀ b ∈ D, FUSSPL.dv χ b = ∑ a ∈ VIII11M.Wn χ m C (b.1 - VIII11M.Lp χ m + 1), G a b • FUSSPL.dv χ a
```

Uses: [`FUSSPL.dv`](#def-fusspl-dv), [`VIII11M.Lp`](#def-viii11m-lp), [`VIII11M.Wn`](#def-viii11m-wn), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-rr"></a>
**`VIII11M.rr`** (line 1113). `ρ₁ = ζ^(m t) y` (`b = false`) and `ρ₂ = ζ^(m t + 1) y` (`b = true`) for a pair `(x, y)`, `ζ = exp(πi/(mh + 2))`; `V ⊗ ℂ = V × V` (real part, imaginary part).

```lean
def VIII11M.rr : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → (ℤ × B) × (B →₀ ℝ) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (p : (ℤ × B) × (B →₀ ℝ)) ↦
  (ROTCM.rotL B (Real.pi * (↑m * ↑p.1.1 + if b = true then 1 else 0) / (↑m * ↑χ.order + 2))) (p.2, 0)
```

Uses: [`ROTCM.rotL`](#def-rotcm-rotl), [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-viii11m-rv"></a>
**`VIII11M.rv`** (line 1352). The vector `ρ_1(v)` (`b = false`) or `ρ_2(v)` (`b = true`) of a vertex `v = [x; y]`: it is computed from any pair `(x, y)` of the class.

```lean
def VIII11M.rv : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Bool → Set ((ℤ × B) × (B →₀ ℝ)) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (b : Bool) (v : Set ((ℤ × B) × (B →₀ ℝ))) ↦
  if h : v.Nonempty then VIII11M.rr χ m b h.some else 0
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`VIII11M.rr`](#def-viii11m-rr).

<a id="def-viii11m-fcs"></a>
**`VIII11M.Fcs`** (line 1375). The facets of the complex, as sets of classes.

```lean
def VIII11M.Fcs : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (Set (Set ((ℤ × B) × (B →₀ ℝ)))) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) ↦
  {A : Set (Set ((ℤ × B) × (B →₀ ℝ))) |
    ∃ (C : Set (ℤ × B)) (g : W), VIII11M.IsCl χ st m C ∧ A = VIII11M.fac χ st m C g 0}
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`VIII11M.IsCl`](#def-viii11m-iscl), [`VIII11M.fac`](#def-viii11m-fac).

<a id="def-viii11m-lif"></a>
**`VIII11M.lif`** (line 1985). The lift of the `m`-label of `a` in the window `[s, s + L - 1]`.

```lean
def VIII11M.lif : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ → ℤ × B → ℤ × B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (s : ℤ) (a : ℤ × B) ↦
  FUSSPL.shk χ st m (-((a.1 - s) / VIII11M.Lp χ m)) a
```

Uses: [`FUSSPL.shk`](#def-fusspl-shk), [`VIII11M.Lp`](#def-viii11m-lp), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-enu"></a>
**`VIII11M.Enu`** (line 1988). `x` lists the `m`-labels of `C`, each once, each by one of its lifts.

```lean
def VIII11M.Enu : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → (B → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (x : B → ℤ × B) ↦
  (∀ (i : B), x i ∈ C) ∧ ∀ a ∈ C, ∃! i : B, VIII11M.SL χ st m (x i) a
```

Uses: [`VIII11M.SL`](#def-viii11m-sl), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-gm"></a>
**`VIII11M.Gm`** (line 1994). The matrix `(G_ab)`, `a ∈ C`, `b ∈ D` `m`-labels, by the lifts with `0 ≤ t_b - t_a ≤ L - 1`.

```lean
def VIII11M.Gm : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → (ℤ × B → ℤ × B → ℝ) → (B → ℤ × B) → (B → ℤ × B) → Matrix B B ℝ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (G : ℤ × B → ℤ × B → ℝ) (x y : B → ℤ × B) ↦
  Matrix.of fun (i j : B) ↦ G (VIII11M.lif χ st m ((y j).1 - VIII11M.Lp χ m + 1) (x i)) (y j)
```

Uses: [`VIII11M.lif`](#def-viii11m-lif), [`VIII11M.Lp`](#def-viii11m-lp), [`F16.Bicolouring`](#def-f16-bicolouring).

<a id="def-viii11m-rf"></a>
**`VIII11M.rf`** (line 2687). The `2n` vectors `ρ_1(v)`, `v ∈ A`, and `ρ_2(v')`, `v' ∈ A'`, in the order of the lists `x` of the labels of `A` and `z` of the labels of `A'`.

```lean
def VIII11M.rf : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → (B → ℤ × B) → (B → ℤ × B) → (ℤ × B → B →₀ ℝ) → (ℤ × B → B →₀ ℝ) → B ⊕ B → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (x z : B → ℤ × B) (y y' : ℤ × B → B →₀ ℝ) ↦
  Sum.elim (fun (i : B) ↦ VIII11M.rv χ m false (VIII11M.cl χ st m (x i) (y (x i)))) fun (j : B) ↦
    VIII11M.rv χ m true (VIII11M.cl χ st m (z j) (y' (z j)))
```

Uses: [`VIII11M.rv`](#def-viii11m-rv), [`F16.Bicolouring`](#def-f16-bicolouring), [`VIII11M.cl`](#def-viii11m-cl).

### File `Library/MilnorTools/RowTToNMul.lean`

<a id="def-rothom-vc"></a>
**`ROTHOM.VC`** (line 815). The complex space `V_ℂ = ℂ ⊗ V`.

```lean
@[reducible] def ROTHOM.VC : Type → Type :=
fun (B : Type) ↦ TensorProduct ℝ ℂ (B →₀ ℝ)
```

### File `Library/MilnorTools/SegSwapE.lean`

<a id="def-typed-adj"></a>
**`TYPED.adj`** (line 117). The edges of the Coxeter diagram of type `D_n` on the numbers `0, …, n - 1`: the path on `0, …, n - 2`, and the edge between `n - 3` and `n - 1`.

```lean
def TYPED.adj : (n : ℕ) → Fin n → Fin n → Prop :=
fun (n : ℕ) (i j : Fin n) ↦
  (↑i + 1 = ↑j ∨ ↑j + 1 = ↑i) ∧ ↑i + 1 < n ∧ ↑j + 1 < n ∨ ↑i + 3 = n ∧ ↑j + 1 = n ∨ ↑j + 3 = n ∧ ↑i + 1 = n
```

<a id="def-typed-instdecidablerelfinadj"></a>
**`TYPED.instDecidableRelFinAdj`** (line 121). An instance: `DecidableRel (TYPED.adj n)`.

```lean
@[instance_reducible] def TYPED.instDecidableRelFinAdj : (n : ℕ) → DecidableRel (TYPED.adj n) :=
fun (n : ℕ) (i j : Fin n) ↦ id inferInstance
```

Uses: [`TYPED.adj`](#def-typed-adj).

<a id="def-typed-dm"></a>
**`TYPED.dM`** (line 126). The Coxeter matrix of `D_n` on the 0-based nodes: `1` on the diagonal, `3` on an edge, `2` otherwise.

```lean
def TYPED.dM : (n : ℕ) → Matrix (Fin n) (Fin n) ℕ :=
fun (n : ℕ) ↦ Matrix.of fun (i j : Fin n) ↦ if i = j then 1 else if TYPED.adj n i j then 3 else 2
```

Uses: [`TYPED.adj`](#def-typed-adj), [`TYPED.instDecidableRelFinAdj`](#def-typed-instdecidablerelfinadj).

<a id="def-typed-coxd"></a>
**`TYPED.coxD`** (line 129). The Coxeter matrix of `D_n` (Mathlib's `CoxeterMatrix.D` at this pin is a different matrix).

```lean
def TYPED.coxD : (n : ℕ) → CoxeterMatrix (Fin n) :=
fun (n : ℕ) ↦
  { M := TYPED.dM n, isSymm := TYPED.coxD._proof_1 n, diagonal := TYPED.coxD._proof_2 n,
    off_diagonal := TYPED.coxD._proof_3 n }
```

Uses: [`TYPED.dM`](#def-typed-dm).

### File `Library/MilnorTools/StokTransfer.lean`

<a id="def-fr1g3-dg"></a>
**`Fr1G3.dg`** (line 1336). `D = m h + 2`.

```lean
@[reducible] def Fr1G3.dg : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  m * χ.order + 2
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fr1g3-gd"></a>
**`Fr1G3.GD`** (line 1341). The group `W × μ_D`, the second factor written as `ℤ/D`.

```lean
@[reducible] def Fr1G3.GD : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Type :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  W × Multiplicative (ZMod (Fr1G3.dg χ m))
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg).

<a id="def-fr1g3-pr"></a>
**`Fr1G3.pr`** (line 1344). The pair `(k, w)` of the element `(w, k)`, for the map `R^k w`.

```lean
def Fr1G3.pr : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → {χ : F16.Bicolouring cs} → {m : ℕ} → Fr1G3.GD χ m → ℕ × W :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
    (g : Fr1G3.GD χ m) ↦
  ((Multiplicative.toAdd g.2).val, g.1)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd).

<a id="def-fr1g3-isfull"></a>
**`Fr1G3.IsFull`** (line 1347). `A` is the action of `W × ℤ/D` on the vertices of `CPF^(m)(W)`: `(w, k)` acts as `R^k w`.

```lean
def Fr1G3.IsFull : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} → {m : ℕ} → (Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  ∀ (g : Fr1G3.GD χ m) (v : N3Cor.Vx cs χ m), ↑((A g) v) = FUSSRAY.rotT χ m (Fr1G3.pr g) ↑v
```

Uses: [`F16.verts`](#def-f16-verts), [`P1OF.cpfL`](#def-p1of-cpfl), [`Fr1G3.pr`](#def-fr1g3-pr), [`FUSSRAY.rotT`](#def-fussray-rott), [`FUSS.FussVtx.linearOrder`](#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd), [`N3Cor.Vx`](#def-n3cor-vx).

<a id="def-fr1g3-va"></a>
**`Fr1G3.VA`** (line 1367). The vertices with the action.

```lean
def Fr1G3.VA : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} → {m : ℕ} → (Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → Type :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  N3Cor.Vx cs χ m
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd), [`N3Cor.Vx`](#def-n3cor-vx).

<a id="def-fr1g3-instfintypeva"></a>
**`Fr1G3.instFintypeVA`** (line 1372). An instance: `Fintype (Fr1G3.VA A)`.

```lean
@[instance_reducible] def Fr1G3.instFintypeVA : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} →
              {m : ℕ} → (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → Fintype (Fr1G3.VA A) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  { elems := Fr1G3.instFintypeVA._aux_1 A, complete := Fr1G3.instFintypeVA._proof_3 A }
```

Uses: [`Fr1G3.VA`](#def-fr1g3-va), [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd), [`N3Cor.Vx`](#def-n3cor-vx).

<a id="def-fr1g3-instdecidableeqva"></a>
**`Fr1G3.instDecidableEqVA`** (line 1374). An instance: `DecidableEq (Fr1G3.VA A)`.

```lean
@[instance_reducible] def Fr1G3.instDecidableEqVA : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} →
              {m : ℕ} → (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → DecidableEq (Fr1G3.VA A) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  Fr1G3.instDecidableEqVA._aux_1 A
```

Uses: [`Fr1G3.VA`](#def-fr1g3-va), [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd), [`N3Cor.Vx`](#def-n3cor-vx).

<a id="def-fr1g3-instmulactiongdva"></a>
**`Fr1G3.instMulActionGDVA`** (line 1376). An instance: `MulAction (Fr1G3.GD χ m) (Fr1G3.VA A)`.

```lean
@[instance_reducible] def Fr1G3.instMulActionGDVA : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} →
              {m : ℕ} → (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → MulAction (Fr1G3.GD χ m) (Fr1G3.VA A) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  { smul := fun (g : Fr1G3.GD χ m) (v : Fr1G3.VA A) ↦ (A g) v, mul_smul := Fr1G3.instMulActionGDVA._proof_1 A,
    one_smul := Fr1G3.instMulActionGDVA._proof_2 A }
```

Uses: [`Fr1G3.VA`](#def-fr1g3-va), [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd), [`N3Cor.Vx`](#def-n3cor-vx).

<a id="def-fr1g3-ka"></a>
**`Fr1G3.KA`** (line 1384). The complex `CPF^(m)(W)` on these vertices.

```lean
def Fr1G3.KA : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} →
              {m : ℕ} → (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → Finset (Finset (Fr1G3.VA A)) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  N3Cor.Face cs χ m ⊤
```

Uses: [`Fr1G3.VA`](#def-fr1g3-va), [`N3Cor.Face`](#def-n3cor-face), [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd), [`N3Cor.Vx`](#def-n3cor-vx).

<a id="def-fr1g3-sc"></a>
**`Fr1G3.sc`** (line 1452). The scalar `exp(2πi k/D)`.

```lean
def Fr1G3.sc : {B W : Type} →
  [Fintype B] → [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℕ → ℂ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (m k : ℕ) ↦
  Complex.exp (2 * ↑Real.pi * Complex.I * ↑k / (↑m * ↑χ.order + 2))
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

<a id="def-fr1g3-isvc"></a>
**`Fr1G3.IsVC`** (line 1455). **`E` is the space `V_ℂ` of the reflection representation**: `L : V_ℂ → E` is an isomorphism, `W` acts on `E` as on `V_ℂ`, and `(1, k)` acts as the scalar `exp(-2πi k/D)`.

```lean
structure Fr1G3.IsVC {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [DistribMulAction (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E) : Prop
number of parameters: 13
fields:
  Fr1G3.IsVC.w : ∀ (w : W) (x : ROTHOM.VC B),
      (w, 1) • L x = L ((LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) w)) x)
  Fr1G3.IsVC.z : ∀ (k : Multiplicative (ZMod (Fr1G3.dg χ m))) (x : E),
      (1, k) • x = (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ • x
constructor:
  Fr1G3.IsVC.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [DistribMulAction (Fr1G3.GD χ m) E] {L : ROTHOM.VC B ≃ₗ[ℂ] E}
    (w :
      ∀ (w : W) (x : ROTHOM.VC B),
        (w, 1) • L x = L ((LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) w)) x))
    (z :
      ∀ (k : Multiplicative (ZMod (Fr1G3.dg χ m))) (x : E),
        (1, k) • x = (Fr1G3.sc χ m (Multiplicative.toAdd k).val)⁻¹ • x) :
    Fr1G3.IsVC L
```

Uses: [`ROTHOM.VC`](#def-rothom-vc), [`Fr1G3.sc`](#def-fr1g3-sc), [`F16.CoxeterSystem.geometricRepresentation`](#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](#def-f16-bicolouring), [`Fr1G3.dg`](#def-fr1g3-dg), [`Fr1G3.GD`](#def-fr1g3-gd).

### File `Library/MilnorTools/SubMemMov.lean`

<a id="def-fuss-fussvtx"></a>
**`FUSS.FussVtx`** (line 31). A vertex `(β, k, y)` of the Fuss complex: a coloured label `(β, k)` (`β` an almost positive root, `k` its colour) and a point `y`.

```lean
structure FUSS.FussVtx (B : Type) : Type
number of parameters: 1
fields:
  FUSS.FussVtx.root : B →₀ ℝ
  FUSS.FussVtx.colour : ℕ
  FUSS.FussVtx.pt : B →₀ ℝ
constructor:
  FUSS.FussVtx.mk {B : Type} (root : B →₀ ℝ) (colour : ℕ) (pt : B →₀ ℝ) : FUSS.FussVtx B
```

<a id="def-fuss-fussvtx-linearorder"></a>
**`FUSS.FussVtx.linearOrder`** (line 40). The linear order of a well-order of the labels.

```lean
@[instance_reducible] def FUSS.FussVtx.linearOrder : (B : Type) → LinearOrder (FUSS.FussVtx B) :=
fun (B : Type) ↦ IsWellOrder.linearOrder WellOrderingRel
```

Uses: [`FUSS.FussVtx`](#def-fuss-fussvtx).

<a id="def-fuss-labelsm"></a>
**`FUSS.labelsM`** (line 51). The COLOURED LABELS for `m ≥ 1`: `(β, k)` with `β` a positive root and `1 ≤ k ≤ m`, and `(-α_i, 1)` with `α_i` a simple root: a negative simple root has the one colour `1`.

```lean
def FUSS.labelsM : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → [Finite W] → CoxeterSystem M W → ℕ → Finset ((B →₀ ℝ) × ℕ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) ↦
  {a ∈ F16.aPos cs ×ˢ Finset.Icc 1 m | a.1 ∈ F16.positiveRoots cs ∨ a.2 = 1}
```

Uses: [`F16.aPos`](#def-f16-apos), [`F16.positiveRoots`](#def-f16-positiveroots).

### File `Library/MilnorTools/TurnUniq.lean`

<a id="def-hrealm-isrealformm"></a>
**`HREALM.IsRealFormm`** (line 50). A real form `R` of the solutions of level `m`: `R e` is a set of functions near the regular point `e`.

```lean
def HREALM.IsRealFormm : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) ↦
  (∀ (e : ↑(CLCHART.Reg cs)),
      ∃ (q : (B → ℂ) → B → ℂ),
        ORTHM.IsFramem cs χ m q e ∧
          ∀ᶠ (e' : ↑(CLCHART.Reg cs)) in nhds e,
            ∀ (f : (B → ℂ) → ℂ),
              f ∈ R e' ↔ ∃ (c : B → ℝ), ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e'), f z = ∑ i : B, ↑(c i) * q z i) ∧
    ∀ (w : W) (e : ↑(CLCHART.Reg cs)) (f f' : (B → ℂ) → ℂ),
      f ∈ R (w • e) →
        (∀ᶠ (e' : CLCHART.VC cs) in nhds ↑e, f' (CLFOLDOPP.vc cs e') = f (CLFOLDOPP.vc cs (w • e'))) → f' ∈ R e
```

Uses: [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`CLCHART.Reg`](#def-clchart-reg), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`ORTHM.IsFramem`](#def-orthm-isframem), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc), [`CLCHART.instMulActionElemVCReg`](#def-clchart-instmulactionelemvcreg).

### File `Library/MilnorTools/WedgeFromShelling.lean`

<a id="def-hxp3t95hw-coord"></a>
**`HXP3T95HW.Coord`** (line 235). The realization in coordinates: points with non-negative coordinates, supported in a face, with sum 1.

```lean
def HXP3T95HW.Coord : {A : Type} → Finset (Finset A) → Set (A → ℝ) :=
fun {A : Type} (Δ : Finset (Finset A)) ↦
  {t : A → ℝ | (∀ (a : A), 0 ≤ t a) ∧ ∃ s ∈ Δ, (∀ a ∉ s, t a = 0) ∧ ∑ a ∈ s, t a = 1}
```

<a id="def-hxp3t95ht-r"></a>
**`HXP3T95HT.R`** (line 249). The realization in coordinates.

```lean
@[reducible] def HXP3T95HT.R : {V : Type} → Finset (Finset V) → Type :=
fun {V : Type} (K : Finset (Finset V)) ↦ ↑(HXP3T95HW.Coord K)
```

Uses: [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord).

### File `Library/MirrorEverySpace/Definitions.lean`

<a id="def-pt4-syd-ismirror"></a>
**`PT4.Syd.IsMirror`** (line 47). The orthogonal reflection in a hyperplane through 0.

```lean
def PT4.Syd.IsMirror : {d : ℕ} → (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) → Prop :=
fun {d : ℕ} (r : PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) ↦ ∃ (v : PT4.Abs.Ed d), v ≠ 0 ∧ r = (ℝ ∙ v)ᗮ.reflection
```

Uses: [`PT4.Abs.Ed`](#def-pt4-abs-ed).

### File `Library/NamelessSpaces/NamelessIntro.lean`

<a id="def-pl-n1-clsact"></a>
**`PL.N1.clsAct`** (line 34). The action of Aut(P) on the classes: (σ w)_(σ a) = w_a.

```lean
@[instance_reducible] def PL.N1.clsAct : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → MulAction (↥(PT4.Grp.combAut v)) (PT4.G.Cls v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { smul := fun (σ : ↥(PT4.Grp.combAut v)) ↦ Quotient.map' (PT4.Cor.rn σ) (PL.N1.clsAct._proof_2 v σ),
    mul_smul := PL.N1.clsAct._proof_3 v, one_smul := PL.N1.clsAct._proof_4 v }
```

Uses: [`PT4.Cor.rn`](#def-pt4-cor-rn), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid), [`PT4.G.Cls`](#def-pt4-g-cls).

### File `Library/NamelessSpacesExact/BoundedModel.lean`

<a id="def-pt4-cor-rn"></a>
**`PT4.Cor.rn`** (line 137). The realization `w` with its vertices renamed by the combinatorial automorphism `σ`: vertex `σ a` of the new one is vertex `a` of `w`.

```lean
def PT4.Cor.rn : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → ↥(PT4.Grp.combAut v) → PT4.G.Real v → PT4.G.Real v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (σ : ↥(PT4.Grp.combAut v)) (w : PT4.G.Real v) ↦
  (PT4.Cor.rn._proof_1 σ w).choose
```

Uses: [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/ParkingComplex/Step1/Basic.lean`

<a id="def-f1-iscomplex"></a>
**`F1.IsComplex`** (line 21). `Δ` is a finite abstract simplicial complex on `V`: it contains the empty face and every subset of a face is a face.

```lean
def F1.IsComplex.{u_1} : {V : Type u_1} → Finset (Finset V) → Prop :=
fun {V : Type u_1} (Δ : Finset (Finset V)) ↦ ∅ ∈ Δ ∧ ∀ s ∈ Δ, ∀ t ⊆ s, t ∈ Δ
```

### File `Library/ParkingComplex/Step74/Basic.lean`

<a id="def-f74-coneof"></a>
**`F74.coneOf`** (line 21). The closed cone over the rays `ρ a`, `a ∈ c`: all nonnegative combinations.

```lean
def F74.coneOf.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] → [_root_.Module ℝ U] → {ι : Type u_2} → (ι → U) → Finset ι → Set U :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} (ρ : ι → U) (c : Finset ι) ↦
  {x : U | ∃ (l : ι → ℝ), (∀ a ∈ c, 0 ≤ l a) ∧ x = ∑ a ∈ c, l a • ρ a}
```

<a id="def-f74-iscompletefan"></a>
**`F74.IsCompleteFan`** (line 25). The cones that the vectors `ρ_a`, `a ∈ c`, span for the sets `c` of the complex `Φ` form a complete simplicial fan in the subspace `E`: the vectors of each set are in `E` and linearly independent, two cones meet in the cone of the common labels, and the cones cover `E`.

```lean
def F74.IsCompleteFan.{u_1, u_2} : {U : Type u_1} →
  [inst : AddCommGroup U] →
    [inst_1 : _root_.Module ℝ U] →
      {ι : Type u_2} → [LinearOrder ι] → Submodule ℝ U → (ι → U) → Finset (Finset ι) → Prop :=
fun {U : Type u_1} [AddCommGroup U] [_root_.Module ℝ U] {ι : Type u_2} [LinearOrder ι] (E : Submodule ℝ U) (ρ : ι → U)
    (Φ : Finset (Finset ι)) ↦
  F1.IsComplex Φ ∧
    (∀ c ∈ Φ, ∀ a ∈ c, ρ a ∈ E) ∧
      (∀ c ∈ Φ, LinearIndependent ℝ fun (a : ↥c) ↦ ρ ↑a) ∧
        (∀ c ∈ Φ, ∀ c' ∈ Φ, F74.coneOf ρ c ∩ F74.coneOf ρ c' = F74.coneOf ρ (c ∩ c')) ∧
          ∀ x ∈ E, ∃ c ∈ Φ, x ∈ F74.coneOf ρ c
```

Uses: [`F74.coneOf`](#def-f74-coneof), [`F1.IsComplex`](#def-f1-iscomplex).

### File `Library/Polytopes/EveryRegularMapIsAFacetMap.lean`

<a id="def-pt4-mp-regmap"></a>
**`PT4.Mp.RegMap`** (line 51). p is regular over ℚ: each coordinate of p x is ONE quotient of two polynomials over ℚ in the coordinates of x, and the denominator has no zero on S.

```lean
def PT4.Mp.RegMap : {m n : Type} → {S : Set (m → ℝ)} → {T : Set (n → ℝ)} → (↑S → ↑T) → Prop :=
fun {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} (p : ↑S → ↑T) ↦
  ∀ (k : n), PT4.G.Reg Subtype.val fun (x : { x : m → ℝ // x ∈ S }) ↦ ↑(p x) k
```

Uses: [`PT4.G.Reg`](#def-pt4-g-reg).

<a id="def-pt4-mp-isres"></a>
**`PT4.Mp.IsRes`** (line 57). ρ is the restriction map to the marked face e of the type of q: in EVERY realization w of v the list e is a face that is projectively a realization G of q, and ρ carries the class of w to the class of each such G.

```lean
def PT4.Mp.IsRes : {I V : Type} →
  {r d : ℕ} → (q : I → Fin r → ℝ) → (v : V → Fin d → ℝ) → (I → V) → (PT4.G.Cls v → PT4.G.Cls q) → Prop :=
fun {I V : Type} {r d : ℕ} (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : PT4.G.Cls v → PT4.G.Cls q) ↦
  ∀ (w : PT4.G.Real v),
    (∃ (G : PT4.G.Real q), PT4.G.FaceAs (↑G) (↑w) e) ∧
      ∀ (G : PT4.G.Real q), PT4.G.FaceAs (↑G) (↑w) e → ρ (PT4.G.cl w) = PT4.G.cl G
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.FaceAs`](#def-pt4-g-faceas), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.G.cl`](#def-pt4-g-cl), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/RestrictNoNames/Free.lean`

<a id="def-pt4-g-insttopologicalspacecls0"></a>
**`PT4.G.instTopologicalSpaceCls0`** (line 34). An instance: `TopologicalSpace (PT4.G.Cls0 v)`.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceCls0 : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Cls0 v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceCls0._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceCls0._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceCls0._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceCls0._proof_5 v }
```

Uses: [`PT4.G.Cls0`](#def-pt4-g-cls0).

<a id="def-pt4-g-cl0"></a>
**`PT4.G.cl0`** (line 36). The class without names.

```lean
def PT4.G.cl0 : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → PT4.G.Cls0 v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) ↦ ⟦w⟧
```

Uses: [`PT4.G.Cls0`](#def-pt4-g-cls0), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid0`](#def-pt4-g-setoid0).

### File `Library/Restriction/Defs.lean`

<a id="def-pt4-g-real"></a>
**`PT4.G.Real`** (line 83). The realizations, with the names V, of the type of v.

```lean
def PT4.G.Real : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { w : V → Fin d → ℝ // PU6.IsPolytope w ∧ PU6.IsCombIso v w (Equiv.refl V) }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-insttopologicalspacereal"></a>
**`PT4.G.instTopologicalSpaceReal`** (line 86). An instance: `TopologicalSpace (PT4.G.Real v)`.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceReal : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceReal._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceReal._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceReal._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceReal._proof_5 v }
```

Uses: [`PT4.G.Real`](#def-pt4-g-real).

<a id="def-pt4-g-setoid"></a>
**`PT4.G.setoid`** (line 125). Projectively equivalent with names.

```lean
def PT4.G.setoid : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Setoid (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { r := fun (w w' : PT4.G.Real v) ↦ PU6.IsProjIso (↑w) (↑w') (Equiv.refl V), iseqv := PT4.G.setoid._proof_1 v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsProjIso`](#def-pu6-isprojiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-cls"></a>
**`PT4.G.Cls`** (line 130). M(v): the space of the projective classes with names, with the quotient topology.

```lean
def PT4.G.Cls : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quotient (PT4.G.setoid v)
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid).

<a id="def-pt4-g-insttopologicalspacecls"></a>
**`PT4.G.instTopologicalSpaceCls`** (line 133). An instance: `TopologicalSpace (PT4.G.Cls v)`.

```lean
@[instance_reducible] def PT4.G.instTopologicalSpaceCls : {V : Type} →
  {d : ℕ} → (v : V → Fin d → ℝ) → TopologicalSpace (PT4.G.Cls v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { IsOpen := PT4.G.instTopologicalSpaceCls._aux_1 v, isOpen_univ := PT4.G.instTopologicalSpaceCls._proof_3 v,
    isOpen_inter := PT4.G.instTopologicalSpaceCls._proof_4 v,
    isOpen_sUnion := PT4.G.instTopologicalSpaceCls._proof_5 v }
```

Uses: [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pt4-g-cl"></a>
**`PT4.G.cl`** (line 135). The class of a realization.

```lean
def PT4.G.cl : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → PT4.G.Cls v :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) ↦ ⟦w⟧
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid`](#def-pt4-g-setoid), [`PT4.G.Cls`](#def-pt4-g-cls).

<a id="def-pt4-g-setoid0"></a>
**`PT4.G.setoid0`** (line 138). Projectively equivalent by any bijection of the vertices.

```lean
def PT4.G.setoid0 : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Setoid (PT4.G.Real v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  { r := fun (w w' : PT4.G.Real v) ↦ PU6.ProjEquiv ↑w ↑w', iseqv := PT4.G.setoid0._proof_1 v }
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.ProjEquiv`](#def-pu6-projequiv), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-cls0"></a>
**`PT4.G.Cls0`** (line 143). M'(v): the classes with the names forgotten.

```lean
def PT4.G.Cls0 : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ Quotient (PT4.G.setoid0 v)
```

Uses: [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.setoid0`](#def-pt4-g-setoid0).

<a id="def-pt4-g-faceas"></a>
**`PT4.G.FaceAs`** (line 184). The points w (e i) are the vertices of one face of w, and a projective map carries G to this face, vertex by vertex.

```lean
def PT4.G.FaceAs : {I V : Type} → {r d : ℕ} → (I → Fin r → ℝ) → (V → Fin d → ℝ) → (I → V) → Prop :=
fun {I V : Type} {r d : ℕ} (G : I → Fin r → ℝ) (w : V → Fin d → ℝ) (e : I → V) ↦
  Function.Injective e ∧
    PU6.IsFace w (Set.range e) ∧
      ∃ (φ : ℝ × (Fin r → ℝ) →ₗ[ℝ] ℝ × (Fin d → ℝ)) (c : I → ℝ),
        Function.Injective ⇑φ ∧ ∀ (i : I), 0 < c i ∧ φ (1, G i) = c i • (1, w (e i))
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pt4-g-reg"></a>
**`PT4.G.Reg`** (line 249). f is one quotient of two polynomials over ℚ in the coordinates co, and the denominator has no zero.

```lean
def PT4.G.Reg : {X ν : Type} → (X → ν → ℝ) → (X → ℝ) → Prop :=
fun {X ν : Type} (co : X → ν → ℝ) (f : X → ℝ) ↦
  ∃ (p : MvPolynomial ν ℚ) (q : MvPolynomial ν ℚ),
    ∀ (x : X), (MvPolynomial.aeval (co x)) q ≠ 0 ∧ f x = (MvPolynomial.aeval (co x)) p / (MvPolynomial.aeval (co x)) q
```

<a id="def-pt4-g-coord"></a>
**`PT4.G.coord`** (line 252). The coordinates of a realization in one list.

```lean
def PT4.G.coord : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → PT4.G.Real v → V × Fin d → ℝ :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : PT4.G.Real v) (p : V × Fin d) ↦ ↑w p.1 p.2
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-g-biregular"></a>
**`PT4.G.Biregular`** (line 271). The bijection is regular over ℚ in both directions: the point Θ(class of w) is regular in the coordinates of w, and there is a section y ↦ W y (a realization in the class of y) whose coordinates are regular on S.

```lean
def PT4.G.Biregular : {V ν : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → {S : Set (ν → ℝ)} → PT4.G.Cls v ≃ ↑S → Prop :=
fun {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} (Θ : PT4.G.Cls v ≃ ↑S) ↦
  (∀ (n : ν), PT4.G.Reg PT4.G.coord fun (w : PT4.G.Real v) ↦ ↑(Θ (PT4.G.cl w)) n) ∧
    ∃ (W : ↑S → PT4.G.Real v),
      (∀ (y : ↑S), PT4.G.cl (W y) = Θ.symm y) ∧
        ∀ (x : V) (i : Fin d), PT4.G.Reg Subtype.val fun (y : { x : ν → ℝ // x ∈ S }) ↦ ↑(W y) x i
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4.G.Real`](#def-pt4-g-real), [`PT4.G.Cls`](#def-pt4-g-cls), [`PT4.G.cl`](#def-pt4-g-cl), [`PT4.G.Reg`](#def-pt4-g-reg), [`PT4.G.coord`](#def-pt4-g-coord), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/ThirdParty/Extra/AlgebraicTopology/Sphere/BouquetCohomology.lean`

<a id="def-topcat-spherebasepoint"></a>
**`TopCat.sphereBasepoint`** (line 93). The canonical basepoint `e_0 = (1, 0, …, 0)` on `TopCat.sphere.{w} d` (`d : ℕ`).

```lean
def TopCat.sphereBasepoint.{w} : (d : ℕ) → ↑(TopCat.sphere d) :=
fun (d : ℕ) ↦ { down := ⟨EuclideanSpace.single 0 1, TopCat.sphereBasepoint._proof_2✝ d⟩ }
```

<a id="def-topcat-spherewedge"></a>
**`TopCat.sphereWedge`** (line 228). The wedge sum `⋁_{i : J} S^{dim i}` of spheres `TopCat.sphere (dim i)` glued along `TopCat.sphereBasepoint (dim i)`, as an object of `TopCat.{w}`.

```lean
def TopCat.sphereWedge.{w} : {J : Type w} → (J → ℕ) → TopCat :=
fun {J : Type w} (dim : J → ℕ) ↦ ↧(TauCeti.WedgeSum fun (i : J) ↦ TopCat.sphereBasepoint (dim i))
```

Uses: [`TopCat.sphereBasepoint`](#def-topcat-spherebasepoint), [`TauCeti.WedgeSum.instTopologicalSpace`](#def-tauceti-wedgesum-insttopologicalspace), [`TauCeti.WedgeSum`](#def-tauceti-wedgesum).

### File `Library/ThirdParty/Topology/WedgeSum.lean`

<a id="def-tauceti-wedgesum"></a>
**`TauCeti.WedgeSum`** (line 32). The **wedge sum** of the pointed spaces `(X i, x i)`: their disjoint union with all the base points identified to one wedge point.

```lean
def TauCeti.WedgeSum.{u, v} : {ι : Type u} → {X : ι → Type v} → ((i : ι) → X i) → Type (max u v) :=
fun {ι : Type u} {X : ι → Type v} (x : (i : ι) → X i) ↦ Quotient (Setoid.ker (TauCeti.wedgeNormalize✝ x))
```

<a id="def-tauceti-wedgesum-insttopologicalspace"></a>
**`TauCeti.WedgeSum.instTopologicalSpace`** (line 46). An instance: `TopologicalSpace (TauCeti.WedgeSum x)`.

```lean
@[instance_reducible] def TauCeti.WedgeSum.instTopologicalSpace.{u, v} : {ι : Type u} →
  {X : ι → Type v} → [(i : ι) → TopologicalSpace (X i)] → {x : (i : ι) → X i} → TopologicalSpace (TauCeti.WedgeSum x) :=
fun {ι : Type u} {X : ι → Type v} [(i : ι) → TopologicalSpace (X i)] {x : (i : ι) → X i} ↦
  { IsOpen := TauCeti.WedgeSum.instTopologicalSpace._aux_1✝,
    isOpen_univ := TauCeti.WedgeSum.instTopologicalSpace._proof_3✝,
    isOpen_inter := TauCeti.WedgeSum.instTopologicalSpace._proof_4✝,
    isOpen_sUnion := TauCeti.WedgeSum.instTopologicalSpace._proof_5✝ }
```

Uses: [`TauCeti.WedgeSum`](#def-tauceti-wedgesum).

### File `MilnorFibres/ShortProofs/Criterion.lean`

<a id="def-milnorfibres-criterion-cpfcore"></a>
**`MilnorFibres.Criterion.CpfCore`** (line 118). `|Δ|` with the action `a` is `G`-homeomorphic to a closed `G`-stable subset of `Y` that is a strong deformation retract of `Y` through `G`-maps.

```lean
def MilnorFibres.Criterion.CpfCore : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) →
              (m : ℕ) →
                (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) →
                  (∀ (g : MILROT.GG cs (m * χ.order + 2)),
                      ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m) →
                    (Y : Type) → [TopologicalSpace Y] → [MulAction (MILROT.GG cs (m * χ.order + 2)) Y] → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m))
    (h : ∀ (g : MILROT.GG cs (m * χ.order + 2)), ∀ t ∈ MILROT.Kx χ m, Finset.image (SMul.smul g) t ∈ MILROT.Kx χ m)
    (Y : Type) [TopologicalSpace Y] [MulAction (MILROT.GG cs (m * χ.order + 2)) Y] ↦
  MilnorFibres.StrongRetraction.Core (MILROT.GG cs (m * χ.order + 2))
```

Uses: [`MilnorFibres.StrongRetraction.Core`](#def-milnorfibres-strongretraction-core), [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord), [`MILROT.instFintypeVT`](#def-milrot-instfintypevt), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](#def-hxp3t95ht-r), [`MILROT.VT`](#def-milrot-vt), [`N3REC.ractR`](#def-n3rec-ractr), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.Kx`](#def-milrot-kx), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/CriterionPrinted.lean`

<a id="def-milnorfibres-criterionprinted-parts"></a>
**`MilnorFibres.CriterionPrinted.Parts`** (line 44). The four parts of Theorem 4.1 for the period cone of the homeomorphism `Ψ`.

```lean
def MilnorFibres.CriterionPrinted.Parts : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  ((∃ (P : MvPolynomial B ℂ),
        MILROT.IsGood cs (m * χ.order + 2) P ∧ ∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P).re) ∧
      ∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P),
        (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P).re) →
          ∃ (K : SubMulAction (MILROT.GG cs (m * χ.order + 2)) (B → ℂ)),
            ↑K = SETCMP.KC cs χ st m Ψ.symm ∧
              ∃ (f : C(↥K, ↥hP.Lev)),
                (∀ (x : ↥K), ↑(f x) = (MvPolynomial.eval ↑x) P ^ (-(1 / ↑(m * χ.order + 2))) • ↑x) ∧
                  MILROT.IsGHE (MILROT.GG cs (m * χ.order + 2)) f) ∧
    (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
        ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
          MILROT.CpfEquiv χ m a h.inv ↥hQ.Lev) ∧
      (∀ (P : MvPolynomial B ℂ) (hP : MILROT.IsGood cs (m * χ.order + 2) P),
          (∀ z ∈ SETCMP.KC cs χ st m Ψ.symm, 0 < ((MvPolynomial.eval z) P).re) →
            have A :=
              {y : ↥hP.Lev |
                ∃ x ∈ SETCMP.KC cs χ st m Ψ.symm, ↑y = (MvPolynomial.eval x) P ^ (-(1 / ↑(m * χ.order + 2))) • x};
            IsClosed A ∧
              ∃ (σ : C(↥hP.Lev, ↥hP.Lev)),
                (∀ (y : ↥hP.Lev), σ y ∈ A) ∧ MilnorFibres.StrongRetraction.IsSDR (MILROT.GG cs (m * χ.order + 2)) A σ) ∧
        ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs (m * χ.order + 2) Q) (s : Bool),
          ∃ (a : MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m)) (h : MILROT.IsRot χ m s a),
            MilnorFibres.Criterion.CpfCore χ m a h.inv ↥hQ.Lev
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`MILROT.IsRot`](#def-milrot-isrot), [`MILROT.CpfEquiv`](#def-milrot-cpfequiv), [`MILROT.GG`](#def-milrot-gg), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`MILROT.IsGood`](#def-milrot-isgood), [`SETCMP.KC`](#def-setcmp-kc), [`MILROT.IsGHE`](#def-milrot-isghe), [`MilnorFibres.Criterion.CpfCore`](#def-milnorfibres-criterion-cpfcore), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`MilnorFibres.StrongRetraction.IsSDR`](#def-milnorfibres-strongretraction-issdr), [`MILROT.VT`](#def-milrot-vt), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/EvenLevelsTheorem.lean`

<a id="def-milnorfibres-evenlevels-realat"></a>
**`MilnorFibres.EvenLevels.RealAt`** (line 55). `q(z)` is in `V`.

```lean
@[reducible] def MilnorFibres.EvenLevels.RealAt : {B : Type} → (B → MvPolynomial B ℂ) → (B → ℂ) → Prop :=
fun {B : Type} (q : B → MvPolynomial B ℂ) (z : B → ℂ) ↦ ∀ (i : B), ((MvPolynomial.eval z) (q i)).im = 0
```

<a id="def-milnorfibres-evenlevels-properties"></a>
**`MilnorFibres.EvenLevels.Properties`** (line 57). The properties of Theorem 1.2 for one polynomial map `q`.

```lean
def MilnorFibres.EvenLevels.Properties : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → (B → MvPolynomial B ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (q : B → MvPolynomial B ℂ) ↦
  (∀ (i : B), (q i).IsHomogeneous ((m * χ.order + 2) / 2)) ∧
    (∀ (w : W) (z : B → ℂ),
        (fun (i : B) ↦ (MvPolynomial.eval ((LINEZ.gC cs w) z)) (q i)) =
          (LINEZ.gC cs w) fun (i : B) ↦ (MvPolynomial.eval z) (q i)) ∧
      (∀ (v : B → ℝ) (i : B), ((MvPolynomial.eval fun (j : B) ↦ ↑(v j)) (q i)).im = 0) ∧
        (∀ (z : B → ℂ), (∀ (i : B), (MvPolynomial.eval z) (q i) = 0) ↔ z = 0) ∧
          ∃ (hP : MILROT.IsGood cs (m * χ.order + 2) (EVMIL.sqQ M q)) (AC :
            MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ)),
            PLDIH.IsCj cs (m * χ.order + 2) AC ∧
              ∃ (AY : MulAction (PLDIH.DG cs (m * χ.order + 2)) ↥hP.Lev),
                (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev), ↑(SMul.smul g x) = SMul.smul g ↑x) ∧
                  (∀ (g : PLDIH.DG cs (m * χ.order + 2)) (x : ↥hP.Lev),
                      MilnorFibres.EvenLevels.RealAt q ↑x → MilnorFibres.EvenLevels.RealAt q ↑(SMul.smul g x)) ∧
                    (∃ (H : C(↑unitInterval × ↥hP.Lev, ↥hP.Lev)),
                        (∀ (x : ↥hP.Lev), H (0, x) = x) ∧
                          (∀ (x : ↥hP.Lev), MilnorFibres.EvenLevels.RealAt q ↑(H (1, x))) ∧
                            (∀ (t : ↑unitInterval) (x : ↥hP.Lev), MilnorFibres.EvenLevels.RealAt q ↑x → H (t, x) = x) ∧
                              ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : ↑unitInterval) (x : ↥hP.Lev),
                                H (t, SMul.smul g x) = SMul.smul g (H (t, x))) ∧
                      (∀ (s : Bool),
                          ∃ (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m)), PLDIH.IsDih χ m s a) ∧
                        ∀ (s : Bool) (a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m))
                          (h : PLDIH.IsDih χ m s a),
                          (∃ (e :
                              HXP3T95HT.R (MILROT.Kx χ m) ≃ₜ { x : ↥hP.Lev // MilnorFibres.EvenLevels.RealAt q ↑x }),
                              ∀ (g : PLDIH.DG cs (m * χ.order + 2)) (t : HXP3T95HT.R (MILROT.Kx χ m)),
                                ↑(e (g • t)) = SMul.smul g ↑(e t)) ∧
                            N3REC.GEquiv (PLDIH.DG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) ↥hP.Lev
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](#def-milrot-isgood-lev), [`N3REC.GEquiv`](#def-n3rec-gequiv), [`LINEZ.EndV`](#def-linez-endv), [`HXP3T95HW.Coord`](#def-hxp3t95hw-coord), [`MilnorFibres.EvenLevels.RealAt`](#def-milnorfibres-evenlevels-realat), [`EVMIL.sqQ`](#def-evmil-sqq), [`PLDIH.IsCj`](#def-pldih-iscj), [`MILROT.instFintypeVT`](#def-milrot-instfintypevt), [`MILROT.GG`](#def-milrot-gg), [`LINEZ.gC`](#def-linez-gc), [`PLDIH.IsDih`](#def-pldih-isdih), [`F16.Bicolouring`](#def-f16-bicolouring), [`MILROT.IsGood`](#def-milrot-isgood), [`MILROT.instDecidableEqVT`](#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](#def-hxp3t95ht-r), [`MILROT.VT`](#def-milrot-vt), [`N3REC.ractR`](#def-n3rec-ractr), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MILROT.Kx`](#def-milrot-kx), [`PLDIH.DG`](#def-pldih-dg), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/Fan.lean`

<a id="def-milnorfibres-fan-isaut"></a>
**`MilnorFibres.Fan.IsAut`** (line 184). `T` is an automorphism of the complex `K`.

```lean
def MilnorFibres.Fan.IsAut : {A : Type} → [DecidableEq A] → Finset (Finset A) → (A → A) → Prop :=
fun {A : Type} [DecidableEq A] (K : Finset (Finset A)) (T : A → A) ↦
  Set.BijOn T {v : A | {v} ∈ K} {v : A | {v} ∈ K} ∧
    ∀ (s : Finset A), (∀ v ∈ s, {v} ∈ K) → (s ∈ K ↔ Finset.image T s ∈ K)
```

<a id="def-milnorfibres-fan-cjl"></a>
**`MilnorFibres.Fan.cjL`** (line 222). Complex conjugation as a linear map.

```lean
def MilnorFibres.Fan.cjL : (B : Type) → (B →₀ ℝ) × (B →₀ ℝ) →ₗ[ℝ] (B →₀ ℝ) × (B →₀ ℝ) :=
fun (B : Type) ↦ LinearMap.id.prodMap (-LinearMap.id)
```

<a id="def-milnorfibres-fan-rho"></a>
**`MilnorFibres.Fan.rho`** (line 228). The vector `ρ₁(v)` (`b = false`) or `ρ₂(v)` (`b = true`) of an element of the two copies.

```lean
def MilnorFibres.Fan.rho : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → FUSSRED.Cop Bool (FUSS.FussVtx B) → (B →₀ ℝ) × (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : FUSSRED.Cop Bool (FUSS.FussVtx B)) ↦
  FUSSRAY.ray χ m a.cp a.vx
```

Uses: [`FUSSRED.Cop`](#def-fussred-cop), [`F16.Bicolouring`](#def-f16-bicolouring), [`FUSS.FussVtx`](#def-fuss-fussvtx), [`FUSSRAY.ray`](#def-fussray-ray).

<a id="def-milnorfibres-fan-ang"></a>
**`MilnorFibres.Fan.ang`** (line 230). The angle `π/D`, `ζ = exp(iπ/D)`, `D = mh + 2`.

```lean
def MilnorFibres.Fan.ang : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Real.pi / (↑m * ↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](#def-f16-bicolouring), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/FixedCounts.lean`

<a id="def-milnorfibres-periodicpoints-data"></a>
**`MilnorFibres.PeriodicPoints.Data`** (line 128). The numbers of the statement: `κ = kh + 1`, `r ≥ 1`, and a map with polynomial components that commutes with `W` and is homogeneous of degree `κ`.

```lean
structure MilnorFibres.PeriodicPoints.Data {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]
  (cs : CoxeterSystem M W) (κ : ℕ) (q : B → MvPolynomial B ℂ) : Prop
number of parameters: 8
fields:
  MilnorFibres.PeriodicPoints.Data.two : 2 ≤ κ
  MilnorFibres.PeriodicPoints.Data.hom : ∀ (i : B), (q i).IsHomogeneous κ
  MilnorFibres.PeriodicPoints.Data.equ : ∀ (w : W) (z : B → ℂ),
      MilnorFibres.PeriodicPoints.pmap q ((LINEZ.gC cs w) z) = (LINEZ.gC cs w) (MilnorFibres.PeriodicPoints.pmap q z)
  MilnorFibres.PeriodicPoints.Data.zero : ∀ (z : B → ℂ), MilnorFibres.PeriodicPoints.pmap q z = 0 → z = 0
constructor:
  MilnorFibres.PeriodicPoints.Data.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {κ : ℕ} {q : B → MvPolynomial B ℂ} (two : 2 ≤ κ) (hom : ∀ (i : B), (q i).IsHomogeneous κ)
    (equ :
      ∀ (w : W) (z : B → ℂ),
        MilnorFibres.PeriodicPoints.pmap q ((LINEZ.gC cs w) z) = (LINEZ.gC cs w) (MilnorFibres.PeriodicPoints.pmap q z))
    (zero : ∀ (z : B → ℂ), MilnorFibres.PeriodicPoints.pmap q z = 0 → z = 0) : MilnorFibres.PeriodicPoints.Data cs κ q
```

Uses: [`LINEZ.EndV`](#def-linez-endv), [`LINEZ.gC`](#def-linez-gc), [`MilnorFibres.PeriodicPoints.pmap`](#def-milnorfibres-periodicpoints-pmap).

<a id="def-milnorfibres-periodicpoints-a"></a>
**`MilnorFibres.PeriodicPoints.A`** (line 148). `W × μ_N` with `N = κ^r - 1`.

```lean
@[reducible] def MilnorFibres.PeriodicPoints.A : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℕ → ℕ → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (κ r : ℕ) ↦ MILROT.GG cs (κ ^ r - 1)
```

Uses: [`MILROT.GG`](#def-milrot-gg).

<a id="def-milnorfibres-periodicpoints-pw"></a>
**`MilnorFibres.PeriodicPoints.pw`** (line 153). The power map `ζ ↦ ζ^(κ^a)` on the second factor.

```lean
def MilnorFibres.PeriodicPoints.pw : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] →
      {cs : CoxeterSystem M W} →
        {κ r : ℕ} → ℕ → MilnorFibres.PeriodicPoints.A cs κ r → MilnorFibres.PeriodicPoints.A cs κ r :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {κ r : ℕ} (a : ℕ)
    (g : MilnorFibres.PeriodicPoints.A cs κ r) ↦
  (g.1, g.2 ^ κ ^ a)
```

Uses: [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

<a id="def-milnorfibres-periodicpoints-act"></a>
**`MilnorFibres.PeriodicPoints.act`** (line 180). The generator `t` of the cyclic group `C_r` acts on `W × μ_N` by `t (w, ζ) t⁻¹ = (w, ζ^κ)`.

```lean
def MilnorFibres.PeriodicPoints.act : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (κ r : ℕ) →
                [NeZero r] →
                  [hκ : Fact (2 ≤ κ)] → Multiplicative (ZMod r) →* MulAut (MilnorFibres.PeriodicPoints.A cs κ r) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (κ r : ℕ) [NeZero r] [Fact (2 ≤ κ)] ↦
  {
    toFun := fun (t : Multiplicative (ZMod r)) ↦
      { toFun := MilnorFibres.PeriodicPoints.pw (Multiplicative.toAdd t).val,
        invFun := MilnorFibres.PeriodicPoints.pw (Multiplicative.toAdd t⁻¹).val,
        left_inv := MilnorFibres.PeriodicPoints.act._proof_2 cs κ r t,
        right_inv := MilnorFibres.PeriodicPoints.act._proof_3 cs κ r t,
        map_mul' := MilnorFibres.PeriodicPoints.act._proof_4 cs κ r t },
    map_one' := MilnorFibres.PeriodicPoints.act._proof_8 cs κ r,
    map_mul' := MilnorFibres.PeriodicPoints.act._proof_12 cs κ r }
```

Uses: [`MilnorFibres.PeriodicPoints.pw`](#def-milnorfibres-periodicpoints-pw), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

<a id="def-milnorfibres-periodicpoints-big"></a>
**`MilnorFibres.PeriodicPoints.Big`** (line 196). The larger group `(W × μ_N) ⋊ C_r`.

```lean
@[reducible] def MilnorFibres.PeriodicPoints.Big : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → CoxeterSystem M W → (κ r : ℕ) → [NeZero r] → [hκ : Fact (2 ≤ κ)] → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (κ r : ℕ) [NeZero r] [Fact (2 ≤ κ)] ↦
  MilnorFibres.PeriodicPoints.A cs κ r ⋊[MilnorFibres.PeriodicPoints.act cs κ r] Multiplicative (ZMod r)
```

Uses: [`MilnorFibres.PeriodicPoints.act`](#def-milnorfibres-periodicpoints-act), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

<a id="def-milnorfibres-periodicpoints-el"></a>
**`MilnorFibres.PeriodicPoints.el`** (line 201). The element `(w, ζ)` of `W × μ_N` in the larger group.

```lean
def MilnorFibres.PeriodicPoints.el : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {κ r : ℕ} →
                [inst_4 : NeZero r] →
                  [hκ : Fact (2 ≤ κ)] → W → ↥(rootsOfUnity (κ ^ r - 1) ℂ) → MilnorFibres.PeriodicPoints.Big cs κ r :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {κ r : ℕ} [NeZero r] [Fact (2 ≤ κ)] (w : W) (ζ : ↥(rootsOfUnity (κ ^ r - 1) ℂ)) ↦
  SemidirectProduct.inl (w, ζ)
```

Uses: [`MilnorFibres.PeriodicPoints.act`](#def-milnorfibres-periodicpoints-act), [`MilnorFibres.PeriodicPoints.Big`](#def-milnorfibres-periodicpoints-big), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

<a id="def-milnorfibres-periodicpoints-gen"></a>
**`MilnorFibres.PeriodicPoints.gen`** (line 204). The generator `t` of `C_r`.

```lean
def MilnorFibres.PeriodicPoints.gen : {r : ℕ} → Multiplicative (ZMod r) :=
fun {r : ℕ} ↦ Multiplicative.ofAdd 1
```

<a id="def-milnorfibres-periodicpoints-tt"></a>
**`MilnorFibres.PeriodicPoints.tt`** (line 208). The generator `t` in the larger group.

```lean
def MilnorFibres.PeriodicPoints.tt : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              (κ r : ℕ) → [inst_4 : NeZero r] → [hκ : Fact (2 ≤ κ)] → MilnorFibres.PeriodicPoints.Big cs κ r :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (κ r : ℕ) [NeZero r] [Fact (2 ≤ κ)] ↦
  SemidirectProduct.inr MilnorFibres.PeriodicPoints.gen
```

Uses: [`MilnorFibres.PeriodicPoints.act`](#def-milnorfibres-periodicpoints-act), [`MilnorFibres.PeriodicPoints.gen`](#def-milnorfibres-periodicpoints-gen), [`MilnorFibres.PeriodicPoints.Big`](#def-milnorfibres-periodicpoints-big), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

<a id="def-milnorfibres-periodicpoints-fixed"></a>
**`MilnorFibres.PeriodicPoints.Fixed`** (line 233). The set of the solutions of `q^r(z) = z`.

```lean
def MilnorFibres.PeriodicPoints.Fixed : {B : Type} → (B → MvPolynomial B ℂ) → ℕ → Type :=
fun {B : Type} (q : B → MvPolynomial B ℂ) (r : ℕ) ↦ { z : B → ℂ // (MilnorFibres.PeriodicPoints.pmap q)^[r] z = z }
```

Uses: [`MilnorFibres.PeriodicPoints.pmap`](#def-milnorfibres-periodicpoints-pmap).

<a id="def-milnorfibres-periodicpoints-bigact"></a>
**`MilnorFibres.PeriodicPoints.bigAct`** (line 240). The action of the larger group: `(g, t^a) z = g q^a(z)`.

```lean
@[instance_reducible] def MilnorFibres.PeriodicPoints.bigAct : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {κ r : ℕ} →
                [inst_4 : NeZero r] →
                  [hκ : Fact (2 ≤ κ)] →
                    {q : B → MvPolynomial B ℂ} →
                      MilnorFibres.PeriodicPoints.Data cs κ q →
                        MulAction (MilnorFibres.PeriodicPoints.Big cs κ r) (MilnorFibres.PeriodicPoints.Fixed q r) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {κ r : ℕ} [NeZero r] [Fact (2 ≤ κ)] {q : B → MvPolynomial B ℂ} (H : MilnorFibres.PeriodicPoints.Data cs κ q) ↦
  {
    smul := fun (l : MilnorFibres.PeriodicPoints.Big cs κ r) (x : MilnorFibres.PeriodicPoints.Fixed q r) ↦
      ⟨l.left • (MilnorFibres.PeriodicPoints.pmap q)^[(Multiplicative.toAdd l.right).val] ↑x,
        MilnorFibres.PeriodicPoints.bigAct._proof_1 H l x⟩,
    mul_smul := MilnorFibres.PeriodicPoints.bigAct._proof_2 H,
    one_smul := MilnorFibres.PeriodicPoints.bigAct._proof_3 H }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MilnorFibres.PeriodicPoints.act`](#def-milnorfibres-periodicpoints-act), [`MilnorFibres.PeriodicPoints.Fixed`](#def-milnorfibres-periodicpoints-fixed), [`MilnorFibres.PeriodicPoints.pmap`](#def-milnorfibres-periodicpoints-pmap), [`MilnorFibres.PeriodicPoints.Big`](#def-milnorfibres-periodicpoints-big), [`MilnorFibres.PeriodicPoints.Data`](#def-milnorfibres-periodicpoints-data), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

<a id="def-milnorfibres-periodicpoints-fixe"></a>
**`MilnorFibres.PeriodicPoints.fixE`** (line 264). The fixed space `E` in `V_C` of `B_0 = L ∩ A`.

```lean
def MilnorFibres.PeriodicPoints.fixE : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {κ r : ℕ} →
                [inst_4 : NeZero r] →
                  [hκ : Fact (2 ≤ κ)] → Subgroup (MilnorFibres.PeriodicPoints.Big cs κ r) → Submodule ℂ (B → ℂ) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] {M : CoxeterMatrix B} [inst_2 : Group W]
    [inst_3 : Finite W] {cs : CoxeterSystem M W} {κ r : ℕ} [inst_4 : NeZero r] [hκ : Fact (2 ≤ κ)]
    (L : Subgroup (MilnorFibres.PeriodicPoints.Big cs κ r)) ↦
  { carrier := {v : B → ℂ | ∀ (g : MilnorFibres.PeriodicPoints.A cs κ r), SemidirectProduct.inl g ∈ L → g • v = v},
    add_mem' := @MilnorFibres.PeriodicPoints.fixE._proof_1 B W inst inst_1 M inst_2 inst_3 cs κ r inst_4 hκ L,
    zero_mem' := MilnorFibres.PeriodicPoints.fixE._proof_2 L, smul_mem' := MilnorFibres.PeriodicPoints.fixE._proof_3 L }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](#def-milrot-instdistribmulactionggforallcomplex), [`MilnorFibres.PeriodicPoints.act`](#def-milnorfibres-periodicpoints-act), [`MilnorFibres.PeriodicPoints.Big`](#def-milnorfibres-periodicpoints-big), [`MILROT.instGroupGG`](#def-milrot-instgroupgg), [`MilnorFibres.PeriodicPoints.A`](#def-milnorfibres-periodicpoints-a).

### File `MilnorFibres/ShortProofs/PeriodStages.lean`

<a id="def-milnorfibres-periodstages-isperiodmap"></a>
**`MilnorFibres.PeriodStages.IsPeriodMap`** (line 69). **`Ψ` is a period map with the real form `R`**: the clauses (1), (2), (3) of Theorem 3.5, word for word those of `PeriodExistence.period_map`.

```lean
def MilnorFibres.PeriodStages.IsPeriodMap : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            (cs : CoxeterSystem M W) →
              F16.Bicolouring cs →
                (B → B) → ℕ → (↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ))
    (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  Z3Flat.IsRl cs χ m R ∧
    EXTENDM.IsHolForm cs χ st m Ψ.symm ∧
      Z3Per.IsPR cs χ st m R Ψ.symm ∧
        (Ψ ((CLCHART.toVC cs) 0) = (CLCHART.toVC cs) 0 ∧
            ⇑Ψ '' Z3Per.Ch cs = Z3Per.Ch cs ∧
              (∀ (w : W) (z : CLCHART.VC cs), Ψ (w • z) = w • Ψ z) ∧
                (∀ (z : CLCHART.VC cs), Ψ (CLHALF.cj cs z) = CLHALF.cj cs (Ψ z)) ∧
                  (∀ (z : CLCHART.VC cs),
                      Ψ (CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) z) =
                        CLHALF.zc cs (Real.pi / (↑m * ↑χ.order + 2)) (Ψ z)) ∧
                    ∀ (r : ℝ), 0 < r → ∀ (z : CLCHART.VC cs), Ψ (r ^ ((↑m * ↑χ.order + 2) / 2) • z) = r • Ψ z) ∧
          (∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              ↑A ∈ VIII11M.Fcs χ st m →
                (∀ z ∈ Z3Per.C1o cs χ m A, Ψ z ∈ CLCHART.Reg cs) ∧
                  ∃ (a : B ≃ ↥A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ),
                    IsOpen O ∧
                      (∀ z ∈ Z3Per.C1o cs χ m A, CLFOLDOPP.vc cs (Ψ z) ∈ O) ∧
                        (∀ z ∈ O, ∃ (e : ↑(CLCHART.Reg cs)), CLFOLDOPP.vc cs ↑e = z) ∧
                          (∀ (e : ↑(CLCHART.Reg cs)),
                              CLFOLDOPP.vc cs ↑e ∈ O →
                                ORTHM.IsFramem cs χ m u e ∧
                                  (∀ (i : B), (fun (z : B → ℂ) ↦ u z i) ∈ R e) ∧
                                    ∀ f ∈ R e,
                                      ∃ (c : B → ℝ),
                                        ∀ᶠ (z : B → ℂ) in nhds (CLFOLDOPP.vc cs ↑e), f z = ∑ i : B, ↑(c i) * u z i) ∧
                            ∀ (ψ : Set ((ℤ × B) × (B →₀ ℝ)) → ℝ),
                              (∀ a ∈ A, 0 < ψ a) →
                                ∀ (i : B),
                                  u (CLFOLDOPP.vc cs (Ψ ((CLCHART.toVC cs) (∑ a ∈ A, ψ a • VIII11M.rv χ m false a))))
                                      i =
                                    ↑(ψ ↑(a i))) ∧
            ∀ (e : ↑(CLCHART.Reg cs)), (∀ f ∈ R e, (f (CLFOLDOPP.vc cs ↑e)).im = 0) → ↑e ∈ ⇑Ψ '' SETCMP.Cone1 cs χ st m
```

Uses: [`CLHALF.zc`](#def-clhalf-zc), [`Z3Per.Ch`](#def-z3per-ch), [`CLCHART.instAddCommGroupVC`](#def-clchart-instaddcommgroupvc), [`SETCMP.Cone1`](#def-setcmp-cone1), [`VIII11M.rv`](#def-viii11m-rv), [`CLCHART.toVC`](#def-clchart-tovc), [`CLFOLDOPP.vc`](#def-clfoldopp-vc), [`Z3Flat.IsRl`](#def-z3flat-isrl), [`Z3Per.C1o`](#def-z3per-c1o), [`VIII11M.Fcs`](#def-viii11m-fcs), [`CLHALF.cj`](#def-clhalf-cj), [`CLCHART.Reg`](#def-clchart-reg), [`EXTENDM.IsHolForm`](#def-extendm-isholform), [`F16.Bicolouring`](#def-f16-bicolouring), [`CLCHART.VC`](#def-clchart-vc), [`ORTHM.IsFramem`](#def-orthm-isframem), [`Z3Per.IsPR`](#def-z3per-ispr), [`CLCHART.instTopologicalSpaceVC`](#def-clchart-insttopologicalspacevc), [`CLCHART.instModuleRealVC`](#def-clchart-instmodulerealvc), [`CLCHART.instMulActionVC`](#def-clchart-instmulactionvc), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/PeriodicPoints.lean`

<a id="def-milnorfibres-periodicpoints-iter"></a>
**`MilnorFibres.PeriodicPoints.iter`** (line 57). The polynomials of the `r`-fold composition of `f`.

```lean
def MilnorFibres.PeriodicPoints.iter : {ι : Type} → (ι → MvPolynomial ι ℂ) → ℕ → ι → MvPolynomial ι ℂ :=
fun {ι : Type} (f : ι → MvPolynomial ι ℂ) (x : ℕ) ↦
  Nat.brecOn (motive := fun (x : ℕ) ↦ ι → MvPolynomial ι ℂ) x (MilnorFibres.PeriodicPoints.iter._f f)
```

<a id="def-milnorfibres-periodicpoints-pmap"></a>
**`MilnorFibres.PeriodicPoints.pmap`** (line 62). The map of `ι → ℂ` with the components `f`.

```lean
def MilnorFibres.PeriodicPoints.pmap : {ι : Type} → (ι → MvPolynomial ι ℂ) → (ι → ℂ) → ι → ℂ :=
fun {ι : Type} (f : ι → MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) ↦ (MvPolynomial.eval x) (f i)
```

### File `MilnorFibres/ShortProofs/PeriodicPointsSigns.lean`

<a id="def-milnorfibres-periodicpoints-isprintedmap"></a>
**`MilnorFibres.PeriodicPoints.IsPrintedMap`** (line 62). A map `q` as in the first sentence of Proposition 6.1, level `m = 2k`: a polynomial map, homogeneous of degree `kappa = kh + 1`, that commutes with `W`, is real on `V`, and whose components span the flat functions of level `2k` near each regular point. No clause fixes the sign of `q`.

```lean
structure MilnorFibres.PeriodicPoints.IsPrintedMap {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (k : ℕ) (q : B → MvPolynomial B ℂ) : Prop
number of parameters: 10
fields:
  MilnorFibres.PeriodicPoints.IsPrintedMap.hom : ∀ (i : B), (q i).IsHomogeneous (k * χ.order + 1)
  MilnorFibres.PeriodicPoints.IsPrintedMap.equi : ∀ (g : W) (z : B → ℂ),
      MilnorFibres.PeriodicPoints.pmap q (EVEN.wC cs g z) = EVEN.wC cs g (MilnorFibres.PeriodicPoints.pmap q z)
  MilnorFibres.PeriodicPoints.IsPrintedMap.real : ∀ (z : B → ℂ),
      (MilnorFibres.PeriodicPoints.pmap q fun (i : B) ↦ (starRingEnd ℂ) (z i)) = fun (i : B) ↦
        (starRingEnd ℂ) (MilnorFibres.PeriodicPoints.pmap q z i)
  MilnorFibres.PeriodicPoints.IsPrintedMap.flat : ∀ z₀ ∈ EVEN.Rg cs,
      ∀ (f : (B → ℂ) → ℂ),
        SOLM.IsSolm cs χ (k + k) f z₀ ↔
          ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, f z = ∑ i : B, c i * MilnorFibres.PeriodicPoints.pmap q z i
constructor:
  MilnorFibres.PeriodicPoints.IsPrintedMap.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {k : ℕ} {q : B → MvPolynomial B ℂ}
    (hom : ∀ (i : B), (q i).IsHomogeneous (k * χ.order + 1))
    (equi :
      ∀ (g : W) (z : B → ℂ),
        MilnorFibres.PeriodicPoints.pmap q (EVEN.wC cs g z) = EVEN.wC cs g (MilnorFibres.PeriodicPoints.pmap q z))
    (real :
      ∀ (z : B → ℂ),
        (MilnorFibres.PeriodicPoints.pmap q fun (i : B) ↦ (starRingEnd ℂ) (z i)) = fun (i : B) ↦
          (starRingEnd ℂ) (MilnorFibres.PeriodicPoints.pmap q z i))
    (flat :
      ∀ z₀ ∈ EVEN.Rg cs,
        ∀ (f : (B → ℂ) → ℂ),
          SOLM.IsSolm cs χ (k + k) f z₀ ↔
            ∃ (c : B → ℂ), ∀ᶠ (z : B → ℂ) in nhds z₀, f z = ∑ i : B, c i * MilnorFibres.PeriodicPoints.pmap q z i) :
    MilnorFibres.PeriodicPoints.IsPrintedMap cs χ k q
```

Uses: [`EVEN.Rg`](#def-even-rg), [`SOLM.IsSolm`](#def-solm-issolm), [`EVEN.wC`](#def-even-wc), [`F16.Bicolouring`](#def-f16-bicolouring), [`MilnorFibres.PeriodicPoints.pmap`](#def-milnorfibres-periodicpoints-pmap), [`F16.Bicolouring.order`](#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/SmallDimensions.lean`

<a id="def-conn-small-q"></a>
**`CONN.Small.Q`** (line 51). The subgroups with the property `p`.

```lean
@[reducible] def CONN.Small.Q : {I : Type} → {r : ℕ} → {q : I → Fin r → ℝ} → (CONN.Sb q → Prop) → Type :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (p : CONN.Sb q → Prop) ↦ { K : CONN.Sb q // p K }
```

Uses: [`CONN.Sb`](#def-conn-sb).

<a id="def-conn-small-nod"></a>
**`CONN.Small.Nod`** (line 55). A polytope for `K` of dimension `r + δ K`: its space is M(q)^K and its group is N(K).

```lean
structure CONN.Small.Nod {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (N : ℕ) (δ : CONN.Sb q → ℕ) (K : CONN.Sb q) : Type 1
number of parameters: 6
fields:
  CONN.Small.Nod.V : Type
  CONN.Small.Nod.fin : Fintype self.V
  CONN.Small.Nod.v : self.V → Fin (r + δ K) → ℝ
  CONN.Small.Nod.s : ↥(CONN.Nm K) ≃* ↥(PT4.Grp.combAut self.v)
  CONN.Small.Nod.res : PT4.G.Cls self.v → PT4.G.Cls q
  CONN.Small.Nod.big : N < Fintype.card self.V
  CONN.Small.Nod.poly : PU6.IsPolytope self.v
  CONN.Small.Nod.ce : Topology.IsClosedEmbedding self.res
  CONN.Small.Nod.rng : Set.range self.res = {c : PT4.G.Cls q | ∀ h ∈ ↑K, h • c = c}
  CONN.Small.Nod.eqv : ∀ (g : ↥(CONN.Nm K)) (c : PT4.G.Cls self.v), self.res (self.s g • c) = ↑g • self.res c
  CONN.Small.Nod.reg : CONN.RegRes self.res
constructor:
  CONN.Small.Nod.mk {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ} {δ : CONN.Sb q → ℕ} {K : CONN.Sb q} (V : Type)
    (fin : Fintype V) (v : V → Fin (r + δ K) → ℝ) (s : ↥(CONN.Nm K) ≃* ↥(PT4.Grp.combAut v))
    (res : PT4.G.Cls v → PT4.G.Cls q) (big : N < Fintype.card V) (poly : PU6.IsPolytope v)
    (ce : Topology.IsClosedEmbedding res) (rng : Set.range res = {c : PT4.G.Cls q | ∀ h ∈ ↑K, h • c = c})
    (eqv : ∀ (g : ↥(CONN.Nm K)) (c : PT4.G.Cls v), res (s g • c) = ↑g • res c) (reg : CONN.RegRes res) :
    CONN.Small.Nod N δ K
```

Uses: [`CONN.Nm`](#def-conn-nm), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`PT4.G.instTopologicalSpaceCls`](#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls`](#def-pt4-g-cls), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.RegRes`](#def-conn-regres), [`CONN.Sb`](#def-conn-sb), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-conn-small-fcs"></a>
**`CONN.Small.Fcs`** (line 70). The marked faces of the polytope `y` of `K`: of the type `q` for each automorphism of `q`, and of the types of the polytopes `x` of the subgroups `H` with `p` for the automorphisms `g` with `gHg⁻¹ < K`.

```lean
structure CONN.Small.Fcs {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (N : ℕ) (δ : CONN.Sb q → ℕ) {p : CONN.Sb q → Prop}
  (K : CONN.Small.Q p) (x : (H : CONN.Small.Q p) → Nat.card ↥↑↑H < Nat.card ↥↑↑K → CONN.Small.Nod N δ ↑H)
  (y : CONN.Small.Nod N δ ↑K) : Type
number of parameters: 9
fields:
  CONN.Small.Fcs.e0 : ↥(PT4.Grp.combAut q) → I → y.V
  CONN.Small.Fcs.e : (H : CONN.Small.Q p) → (a : CONN.Arr ↑H ↑K) → (x H ⋯).V → y.V
  CONN.Small.Fcs.ρ : (H : CONN.Small.Q p) → (a : CONN.Arr ↑H ↑K) → PT4.G.Cls y.v → PT4.G.Cls (x H ⋯).v
  CONN.Small.Fcs.r0 : ∀ (g : ↥(PT4.Grp.combAut q)),
      PT4.Mp.IsRes q y.v (self.e0 g) fun (c : PT4.G.Cls y.v) ↦ g⁻¹ • y.res c
  CONN.Small.Fcs.r1 : ∀ (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K), PT4.Mp.IsRes (x H ⋯).v y.v (self.e H a) (self.ρ H a)
  CONN.Small.Fcs.c1 : ∀ (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K) (c : PT4.G.Cls y.v),
      (x H ⋯).res (self.ρ H a c) = (↑a)⁻¹ • y.res c
  CONN.Small.Fcs.d0 : ∀ (g g' : ↥(PT4.Grp.combAut q)),
      g ≠ g' → Disjoint (Set.range (self.e0 g)) (Set.range (self.e0 g'))
  CONN.Small.Fcs.d1 : ∀ (g : ↥(PT4.Grp.combAut q)) (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K),
      Disjoint (Set.range (self.e0 g)) (Set.range (self.e H a))
  CONN.Small.Fcs.d2 : ∀ (i j : (H : CONN.Small.Q p) × CONN.Arr ↑H ↑K),
      i ≠ j → Disjoint (Set.range (self.e i.fst i.snd)) (Set.range (self.e j.fst j.snd))
  CONN.Small.Fcs.m0 : ∀ (n : ↥(CONN.Nm ↑K)) (g : ↥(PT4.Grp.combAut q)) (i : I),
      self.e0 (↑n * g) i = ↑(y.s n) (self.e0 g i)
  CONN.Small.Fcs.m1 : ∀ (n : ↥(CONN.Nm ↑K)) (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K) (i : (x H ⋯).V),
      self.e H (n • a) i = ↑(y.s n) (self.e H a i)
constructor:
  CONN.Small.Fcs.mk {I : Type} {r : ℕ} {q : I → Fin r → ℝ} {N : ℕ} {δ : CONN.Sb q → ℕ} {p : CONN.Sb q → Prop}
    {K : CONN.Small.Q p} {x : (H : CONN.Small.Q p) → Nat.card ↥↑↑H < Nat.card ↥↑↑K → CONN.Small.Nod N δ ↑H}
    {y : CONN.Small.Nod N δ ↑K} (e0 : ↥(PT4.Grp.combAut q) → I → y.V)
    (e : (H : CONN.Small.Q p) → (a : CONN.Arr ↑H ↑K) → (x H ⋯).V → y.V)
    (ρ : (H : CONN.Small.Q p) → (a : CONN.Arr ↑H ↑K) → PT4.G.Cls y.v → PT4.G.Cls (x H ⋯).v)
    (r0 : ∀ (g : ↥(PT4.Grp.combAut q)), PT4.Mp.IsRes q y.v (e0 g) fun (c : PT4.G.Cls y.v) ↦ g⁻¹ • y.res c)
    (r1 : ∀ (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K), PT4.Mp.IsRes (x H ⋯).v y.v (e H a) (ρ H a))
    (c1 : ∀ (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K) (c : PT4.G.Cls y.v), (x H ⋯).res (ρ H a c) = (↑a)⁻¹ • y.res c)
    (d0 : ∀ (g g' : ↥(PT4.Grp.combAut q)), g ≠ g' → Disjoint (Set.range (e0 g)) (Set.range (e0 g')))
    (d1 :
      ∀ (g : ↥(PT4.Grp.combAut q)) (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K),
        Disjoint (Set.range (e0 g)) (Set.range (e H a)))
    (d2 :
      ∀ (i j : (H : CONN.Small.Q p) × CONN.Arr ↑H ↑K),
        i ≠ j → Disjoint (Set.range (e i.fst i.snd)) (Set.range (e j.fst j.snd)))
    (m0 : ∀ (n : ↥(CONN.Nm ↑K)) (g : ↥(PT4.Grp.combAut q)) (i : I), e0 (↑n * g) i = ↑(y.s n) (e0 g i))
    (m1 :
      ∀ (n : ↥(CONN.Nm ↑K)) (H : CONN.Small.Q p) (a : CONN.Arr ↑H ↑K) (i : (x H ⋯).V),
        e H (n • a) i = ↑(y.s n) (e H a i)) :
    CONN.Small.Fcs N δ K x y
```

Uses: [`CONN.Nm`](#def-conn-nm), [`PT4.Grp.combAut`](#def-pt4-grp-combaut), [`CONN.Small.Nod`](#def-conn-small-nod), [`PT4.Mp.IsRes`](#def-pt4-mp-isres), [`CONN.arrA`](#def-conn-arra), [`CONN.Small.Q`](#def-conn-small-q), [`PT4.G.Cls`](#def-pt4-g-cls), [`CONN.Arr`](#def-conn-arr), [`PL.N1.clsAct`](#def-pl-n1-clsact), [`CONN.Sb`](#def-conn-sb).

<a id="def-conn-small-len"></a>
**`CONN.Small.len`** (line 181). `ℓ(H)`: the largest length `n` of a strict chain `1 = H_0 < H_1 < ... < H_n = H` of subgroups.

```lean
def CONN.Small.len : {G : Type} → [inst : Group G] → Subgroup G → ℕ :=
fun {G : Type} [Group G] (H : Subgroup G) ↦
  sSup {n : ℕ | ∃ (c : Fin (n + 1) → Subgroup G), StrictMono c ∧ c 0 = ⊥ ∧ c (Fin.last n) = H}
```

### File `MilnorFibres/ShortProofs/StrongRetraction.lean`

<a id="def-milnorfibres-strongretraction-issdr"></a>
**`MilnorFibres.StrongRetraction.IsSDR`** (line 47). A strong deformation retraction through `G`-maps from `Y` onto the points of `A` with the end map `σ`.

```lean
def MilnorFibres.StrongRetraction.IsSDR : (G : Type) →
  [inst : Group G] → {Y : Type} → [inst_1 : TopologicalSpace Y] → [MulAction G Y] → Set Y → C(Y, Y) → Prop :=
fun (G : Type) [Group G] {Y : Type} [TopologicalSpace Y] [MulAction G Y] (A : Set Y) (σ : C(Y, Y)) ↦
  ∃ (H : C(↑unitInterval × Y, Y)),
    (∀ (y : Y), H (0, y) = y) ∧
      (∀ (y : Y), H (1, y) = σ y) ∧
        (∀ (t : ↑unitInterval), ∀ y ∈ A, H (t, y) = y) ∧
          ∀ (g : G) (t : ↑unitInterval) (y : Y), H (t, g • y) = g • H (t, y)
```

<a id="def-milnorfibres-strongretraction-core"></a>
**`MilnorFibres.StrongRetraction.Core`** (line 176). `j` embeds `A` as a closed `G`-stable subset of `Y` that is a strong deformation retract through `G`-maps.

```lean
def MilnorFibres.StrongRetraction.Core : (G : Type) →
  [inst : Group G] →
    {A Y : Type} → [TopologicalSpace A] → [TopologicalSpace Y] → [MulAction G A] → [MulAction G Y] → Prop :=
fun (G : Type) [Group G] {A Y : Type} [TopologicalSpace A] [TopologicalSpace Y] [MulAction G A] [MulAction G Y] ↦
  ∃ (j : C(A, Y)),
    Topology.IsClosedEmbedding ⇑j ∧
      (∀ (g : G) (a : A), j (g • a) = g • j a) ∧
        ∃ (σ : C(Y, Y)), (∀ (y : Y), σ y ∈ Set.range ⇑j) ∧ MilnorFibres.StrongRetraction.IsSDR G (Set.range ⇑j) σ
```

Uses: [`MilnorFibres.StrongRetraction.IsSDR`](#def-milnorfibres-strongretraction-issdr).

## 4. Commit, toolchain and versions

| What | Value |
|---|---|
| Release tag | `milnor-fibres-v1.14` |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc1` |
| Mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |

All packages, from `lake-manifest.json`:

| Package | Commit |
|---|---|
| mathlib | `957aaac3eedba59f06dde6e25469a7a0c556097c` |
| plausible | `c2d7840c65673533e15b499f25beecdc6227f7d8` |
| LeanSearchClient | `9d39f9bb0c30aa2f6200808805ff16e6ce950890` |
| importGraph | `19a8e822bfeace1ae4e090045aad81e0c930e6cf` |
| proofwidgets | `eef6bb95363c38103535ac2df08b6bb141f0a764` |
| aesop | `29c64c56cc38211d39b306db2df11701e3d3de11` |
| Qq | `6d26f8bb4b2bb78f929ad160feac508866821316` |
| batteries | `8e746d768c73b716c7d4bc07bd8e73f2a75bdb60` |
| Cli | `34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49` |

**The commit of this release.** A file cannot contain the hash of its own commit. So the hash is not here, and you check it in two steps.

1. Ask git for the commit of the tag. If the paper or an archive record of the release prints a hash, compare the two:

```bash
git rev-parse 'milnor-fibres-v1.14^{commit}'
```

2. Compare the files with this guide. This guide lies outside the three folders of Lean files, so it can hold their hashes. The command must print exactly the eleven lines below:

```bash
for f in check.sh replay-three.sh lakefile.toml lake-manifest.json lean-toolchain Library MilnorFibres AuditExtra Challenge.lean Solution.lean comparator.json; do echo "$(git rev-parse "milnor-fibres-v1.14:$f")  $f"; done
```

```text
f8323898fbdb6fd99635ccfa17ce828c4e8185d0  check.sh
62eef5f413536088b6d7c2566e9a60b63d409a43  replay-three.sh
1562cdb815d044f830cadbc01dd0396f97876188  lakefile.toml
da0698d092ddb2acf46b3fb10f36f3e121713bf4  lake-manifest.json
2afd38716ad6182657562d3dac3c98461c1385f2  lean-toolchain
ccad4947a8d58b0a34bc82bb55b438c0b4df038e  Library
439b22531b390baf1ef56b3c43992bd1d10e7e4d  MilnorFibres
70b598be3971fe6f9e63c7e072e566ee94b8146c  AuditExtra
1999b3b8b322b7418f5e76a0c8daebbc3d4e87d4  Challenge.lean
da86d9fcff7748f6a89b6210b3975cf0191fcec6  Solution.lean
98c0c24185da41f26ff1b115adf99a039f9bbe9d  comparator.json
```

These hashes do not cover this guide and its other parts, `README.md`, `CITATION.cff`, `formalization.yaml` and the licences; only the commit hash covers them.

If step 2 agrees, the Lean files, the settings and the two scripts are the ones that this guide describes, whatever the commit is. Run it before you build. If only step 1 fails, the tag was moved
or a different revision was cited; `git log --oneline milnor-fibres-v1.14` and the changes of this file show what is new. A later revision gets a new tag (`-v1.15`, `-v2`); a published tag is not moved.

What is new in this release is in the first paragraph of "Status of this release".

What was new in `milnor-fibres-v1.11`, `milnor-fibres-v1.10`, `milnor-fibres-v1.9`, `milnor-fibres-v1.8` and `milnor-fibres-v1.5` is there too and in `README.md` (the section "History of the releases").

## 5. How to repeat the check

You need Linux, `git`, `curl` and `bash` (macOS was not tested). The first two lines install [elan](https://github.com/leanprover/elan), which installs the Lean version that `lean-toolchain` names.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y   # installs elan without a question
. "$HOME/.elan/env"                                                # puts lake and lean on the PATH
git clone https://github.com/latitude441/milnor-fibres-lean
cd milnor-fibres-lean
git checkout milnor-fibres-v1.14
# now compare the hashes of Section 4
lake exe cache get                          # compiled Mathlib
bash check.sh MilnorFibres
```

The last line must be `CHECK PASS: MilnorFibres`. The script builds the paper and its library, lists the axioms of the 393 Lean names in `CLAIMS.tsv`, and compares the list with `MilnorFibres/AXIOMS.txt`.

The build compiles all 2,693 Lean files of `Library/`, `MilnorFibres/` and `AuditExtra/`. On 1 January 2027 all Lean files of this release (with `Challenge.lean` and `Solution.lean`) were built from an empty build folder in 55 minutes, on a shared Linux machine with `LEAN_NUM_THREADS=28`; only the compiled Mathlib was there before. Memory and disk were measured on 28 December 2026 for the release `milnor-fibres-v1.1`, which had fewer files, from an empty home folder and an empty build folder, on a shared Linux machine with 32 processors and `LEAN_NUM_THREADS=16`: elan and the toolchain 18 seconds, the compiled Mathlib 69 seconds, the build 45 minutes. The largest single Lean process had 8.9 GB of resident memory (`MilnorFibres/ShortProofs/RankTwoComplex.lean`), and all Lean processes together at most 60 GB (shared pages are counted once for each process). Disk: 26.0 GB in all: toolchain 3.0 GB, Mathlib and its packages 7.2 GB, download cache 0.5 GB, build folder 15.3 GB.

To use less memory, limit the number of Lean processes: `LEAN_NUM_THREADS=4 bash check.sh MilnorFibres`. Without this, `lake` starts one process for each processor. Only the setting of 16 was measured.

`leanchecker`, which runs the kernel again on compiled files, was run on 31 December 2026 on all 2,632 modules of `milnor-fibres-v1.8`, with one call for each module. It passes on all of them. On this release it was run on the 34 modules that were new or changed in `milnor-fibres-v1.11`, and it passes on them; it was not run again on the others.

Do not give `leanchecker` a name that stands for many modules, such as `Library`. `leanchecker NAME` checks `NAME` and all modules `NAME.*` in one process, and in Lean 4.36.0-rc1 it can then stop with a segmentation fault (exit code 139). The cause is a fault in Lean, not in the files that it checks. When the check of the first module ends, `leanchecker` releases the compiled files of this module, but a list of module names in Lean (`oleanRootCacheRef`, which the function `findOLean` uses) still points into them, and the next import reads the released memory. `LEAN_NUM_THREADS=1 leanchecker Lean.Data.Json` shows the same crash without any file of this repository. Before `milnor-fibres-v1.8` was complete, eight files of `Library/` had a folder of the same name beside them, for example `JordanCurve.lean` and `JordanCurve/`, and `leanchecker` crashed on these eight. So the 16 files in such folders are now in folders with the ending `Parts`, for example `JordanCurveParts/`, and no module of this release has submodules.

While step 1 runs, `check.sh` prints nothing more. In a second terminal, `tail -f .lake/build-MilnorFibres.log` shows the progress. The count starts near 18,200, because it includes the files of Mathlib, and its second number grows during the build (at the end 23,547). Warnings are expected (on deprecated names and on style); errors are not.

**In a container.** The check needs no sandbox and no special rights: it is `lake build` and a list of axioms. The optional comparison (`lake comparator`) needs the program `bwrap` and user namespaces; most containers do not allow them, and the last part of this section says what to do. If elan warns that `$HOME` differs from the home folder of the user, this is harmless.

**Look at one theorem yourself.** This prints the statement and the axioms from the compiled files:

```bash
cat > .lake/look.lean <<'EOF'
import MilnorFibres.ShortProofs.MainTheorem
#check @MilnorFibres.MainTheorem.main
#print MILROT.IsGood
#print axioms MilnorFibres.MainTheorem.main
EOF
lake env lean .lake/look.lean
```

For another theorem, import the module of its file: `Library/MilnorSteps/OddLevels.lean` is `Library.MilnorSteps.OddLevels`. The statements in this guide were printed with the option `pp.funBinderTypes`, which shows the types of bound variables; so the layout can differ.

**Run the kernel again on the compiled files:**

```bash
find Library MilnorFibres AuditExtra Challenge.lean Solution.lean -name '*.lean' | sed 's/\.lean$//' | tr / . | sort > .lake/modules.txt
lake build Challenge Solution
wc -l < .lake/modules.txt                   # the number of modules: 2695
xargs -P 4 -I{} sh -c 'lake env leanchecker {} > /dev/null 2>&1 || echo FAIL {}' < .lake/modules.txt
echo "leanchecker: end"                     # no line FAIL is expected
bash replay-three.sh                        # not needed: checks ordinary copies of eight files, eight lines PASS, then "PASS: 8 of 8"
```

On our machine the run on all modules took 26 minutes with 36 processes. This is the same kernel, not an independent one. It finds a file in which something other than the kernel put a theorem.

**Compare Theorems 1.1 and 1.2 with their separate statements.** `check.sh` does not need this step. The short way in this release is `lake comparator --config comparator.json`: it compares `Challenge.lean` with `Solution.lean`, and the option `--paranoid` runs the other kernels too. "Status of this release" has the results. The longer way below was made for the earlier releases and was not run again on this one. `AuditExtra/Challenge.lean` states the two theorems from Mathlib alone. The program `lake comparator` of the Lean toolchain checks that the theorems of `AuditExtra/Solution.lean` have exactly these statements, that they use only the three standard axioms, and that the kernel accepts the whole proof again from an export. The first file below states the three theorems again, without a proof. The `sorry` in it is the place of the proof that the solution must give. Build first with `check.sh`.

```bash
mkdir -p .lake/compare
cat > .lake/compare/VerifyChallenge.lean <<'EOF'
import AuditExtra.Challenge
theorem MilnorFibres.AuditSolution.theorem_1_1 : MilnorFibres.Challenge.Theorem_1_1 := sorry
theorem MilnorFibres.AuditSolution.theorem_1_1_colouring : MilnorFibres.Challenge.Theorem_1_1_colouring := sorry
theorem MilnorFibres.AuditSolution.theorem_1_2 : MilnorFibres.Challenge.Theorem_1_2 := sorry
EOF
cat > .lake/compare/comparator.json <<'EOF'
{"challenge_module": "VerifyChallenge", "solution_module": "AuditExtra.Solution",
 "theorem_names": ["MilnorFibres.AuditSolution.theorem_1_1", "MilnorFibres.AuditSolution.theorem_1_1_colouring", "MilnorFibres.AuditSolution.theorem_1_2"],
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"]}
EOF
KERNEL="Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam"
THEOREMS="$(sed -n 's/^theorem \([^ ]*\) .*/\1/p' .lake/compare/VerifyChallenge.lean | tr '\n' ' ')"
BIN="$(dirname "$(elan which lean)")"
lake env lean -o .lake/compare/VerifyChallenge.olean .lake/compare/VerifyChallenge.lean
export LEAN_PATH="$(lake env printenv LEAN_PATH):$PWD/.lake/compare"
"$BIN/leanexport" VerifyChallenge -- $KERNEL $THEOREMS > .lake/compare/VerifyChallenge.ndjson
"$BIN/leanexport" AuditExtra.Solution -- $KERNEL $THEOREMS > .lake/compare/Solution.ndjson
unset LEAN_PATH
lake comparator --config .lake/compare/comparator.json --challenge-from-export .lake/compare/VerifyChallenge.ndjson --solution-from-export .lake/compare/Solution.ndjson
```

We ran this on 29 December 2026 on the files of the release `milnor-fibres-v1.2`, with the further option `--paranoid`, which runs the other checkers of this Lean version too. The 1,594 files of this repository that `AuditExtra/Solution.lean` needs did not change after that up to `milnor-fibres-v1.5`. The run ended with `Your solution is okay!`, and each of the six kernels accepted the solution: the paranoid and the default kernel of Lean, `lean4lean`, `nanoda`, `con-leche` and `con-ron`. As a test we gave `theorem_1_1_colouring` the statement of Theorem 1.1 in the first file; the program refused it ("Challenge and solution theorem statement do not match"). The exported files need 2.3 GB of disk. With `--paranoid` the comparison took 67 minutes on a machine that also did other work. It does not cover the theorems that are not in `AuditExtra/Solution.lean`.

**The statements that `milnor-fibres-v1.3` added or changed.** On 29 December 2026 we compared, on the files of that release, two more lists of statements in the same way. The first list is `Faces_of_graphs` and `Homology_of_curve` of `AuditExtra/ChallengeFaces.lean`; to repeat it, use the commands above with `import AuditExtra.ChallengeFaces`, the theorems `MilnorFibres.AuditSolution.faces_of_graphs` and `MilnorFibres.AuditSolution.homology_of_curve`, and `AuditExtra.SolutionFaces` as the solution module. The second list has `genus_twentyone`, `closed_surface`, `one_polytope` and `face_disc` as they are written in `milnor-fibres-v1.2`, without the hypothesis that is now proved and with nothing else changed; it uses the definitions of this repository. Both runs ended with `Your solution is okay!`, and the kernel accepted the two solutions. As a test we put a wrong statement in each list: the genus 20 in the place of 21, and the statement on faces in the place of the one on homology. The program refused both.

**The sandbox, and containers.** In this Lean version `lake comparator` runs on Linux only and needs the program `bwrap` (package `bubblewrap`). In most containers `bwrap` cannot start: "No permissions to create new namespace", and then the last line is `Lean default kernel rejected the solution`, although no kernel has looked at the proof. Then use a real or virtual machine that allows unprivileged user namespaces, or add the option `--inadvisably-no-sandbox`. For the comparison of Theorems 1.1 and 1.2 we could only do the second. Lean then prints that the run is not trustworthy, because the sandbox protects the verdict against hostile files. The two comparisons for `milnor-fibres-v1.3` ran with the sandbox, in a container where plain `bwrap` does not start. There a small wrapper opens a new mount and process namespace with its own `/proc` first, and then it calls `bwrap` with the options that Lean gives; only `--proc /proc` is replaced by a read-only view of that `/proc`.

## 6. What this does not show

**No program checks the meaning.** Lean shows that the statements above follow from the definitions above. Whether they say what the paper says is a question for a reader. `CORRESPONDENCE.md` is our answer; it is not a proof.

**Who read the statements.** The reader verdicts in `CORRESPONDENCE.md` (SAME, STRONGER, WEAKER, DIFFERENT) are those of AI systems that compared the Lean statement with the printed text without the proof. For Theorems 1.1 and 1.2 the folder `AuditExtra/readers/` has the reports of two AI readers from different families. Each judged twelve items, without the proofs and without a hint which items were altered: the two statements, four rewordings and six altered statements. Both accepted the statements and the rewordings and refused the six altered ones. One more AI reader judged thirteen theorems in the same way, each as it is, altered and reworded: the ten that `milnor-fibres-v1.2` added in `TwoTermAllLevels`, `LinkedLifts` and `SymmetriesAllLevels`, and `schoenflies_faces`, `curve_homology` and the present form of `face_disc`, which `milnor-fibres-v1.3` added. It accepted the 13 statements and the 13 rewordings and refused the 13 altered ones. This is one reader, and it judged only the part of the printed text that a line of ours names; `AuditExtra/readers/README.md` has the details and the limits. One more AI reader read the two theorems that `milnor-fibres-v1.5` added, `periodic_points_printed` and `subgroup_counts_printed`: first the Lean statements and their definitions, without the proofs, and then the printed text. It found the first stronger than the print and the second the same. It had the real names of the definitions and no altered statements, and it compared the definition of `Park_c` with the standard one from memory, because the paper only cites it. On 31 December 2026 one more AI reader wrote down in words what the three statements of the top file `Challenge.lean` say, without the paper and the proofs, and another AI agent compared this with the printed theorems and found them the same. That was the file of `milnor-fibres-v1.8`; since then only its comments and the form of the statements changed (they were written as names of definitions), and `setting_exists` was added, which that reader did not see. On 1 January 2027 another AI reader wrote down in words what the four statements of the present `Challenge.lean` say, without its comments, the paper and the proofs, and another AI agent compared this with the paper. Theorems 1.1 and 1.2 say the same as the print. `theorem_1_1_colouring` says, as the print does, that a two-colouring exists, and it leaves out the printed reason that the diagram is a tree. `setting_exists` has no numbered statement in the paper; it says that the data that Section 2.1 takes as given exist. No separate reader has read `AuditExtra/ChallengeFaces.lean`. On 1 January 2027 an AI reader put the four changed theorems for Remark 9.1 and Proposition 9.2 and `WLevel.planeBouquet` into words, without the paper, the real names, the comments and the proofs, and another AI agent compared this with the paper. Proposition 9.2 is proved as printed, with no cited theorem. In Remark 9.1 the number of the spheres, both products and the number of the `(m-1)`-clusters are proved as printed, with no cited theorem. `README.md` has the limits. `cycles` was read in the same way; it says the same as its sentence in Remark 6.9. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements, and nobody outside has repeated the check as far as we know. Compare the statements yourself. The last section of `CORRESPONDENCE.md` lists each theorem with the verdict WEAKER or DIFFERENT and names the theorem that has the missing part.

**Published theorems that are assumed.** None. Earlier releases assumed some, for Examples 1.3 and 10.4, the text of Section 7.2, Remarks 6.9 and 9.1 and Proposition 9.2 (2). The theorems of Le that Remark 6.9 quotes are for all post-critically finite maps; they are not proved here, and `cycles` proves the sentence of the remark for the map that `q` induces. This is about the theorems of `CLAIMS.tsv`. Some support files in `Library/` have theorems with a published theorem as a named hypothesis; no theorem of `CLAIMS.tsv` has one.

**Weaker theorems in the list.** No row of `CLAIMS.tsv` has the status "proved in part". But a single theorem of a row can say less than the print. For example `PLUF.odd_level` (Theorems 1.1 and 7.1) is for odd `m ≥ 3` and the action by `R` only; the full statements are `MilnorFibres.MainTheorem.main` and `MilnorFibres.OddUniform.uniform`. The last section of `CORRESPONDENCE.md` lists all such theorems.

**Smaller scope.** The readers of the theorems that `milnor-fibres-v1.1` added used the words FAITHFUL and FAITHFUL ON A SMALLER SCOPE. `CORRESPONDENCE.md` prints the scope for each.

**Results of other papers.** `Library/` also has theorems that belong to other papers of the author, because the proofs here use them. They are results of those papers; `README.md` names the papers.

**Text without a Lean statement.** Credits to other papers, open questions and the steps inside a printed proof have no entry, except those in the second part of this guide. In Remark 6.9 the claims on the maps of Buff, Epstein and Koch have no Lean theorem, and the theorem of Terao that Remark 6.10 quotes has no Lean statement; `CORRESPONDENCE.md` says under these two remarks what is there and what is not.

**What the check of the proofs trusts.** The kernel of Lean, the three standard axioms, the definitions of Mathlib, and the compiled Mathlib files that `lake exe cache get` downloads. To remove the last point, build Mathlib yourself (`lake build` without the cache step; this takes hours).
