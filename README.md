# Lean proofs for "Cluster parking complexes and Milnor fibres of reflection groups"

Lean 4 proofs of the theorems of the paper *Cluster parking complexes and Milnor fibres of reflection groups* by W. J. Cahill. The files that belong to the statements of the paper are in `MilnorFibres/`. They use `Library/`, which has the other 2,273 Lean files.

**Paper.** W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, December 2026, DOI [10.5281/zenodo.25704630](https://doi.org/10.5281/zenodo.25704630). **Release:** `milnor-fibres-v1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## What is proved, and what is not

Every numbered theorem and corollary of the paper has a Lean theorem without a cited hypothesis, and so has every numbered lemma and proposition with the exception of Proposition 9.2 (2). For Lemma 4.4 the second sentence has a theorem for `m ≥ 2` only. `CLAIMS.tsv` has 134 rows: the numbered statements, and claims in the text without a number. 117 rows have the status `proved`, 4 are definitions, 7 are proved in part, and 6 are proved relative to a cited hypothesis.

- **Published theorems that are assumed.** Seven published theorems are named hypotheses of some Lean statements in these six entries: Example 1.3 and Example 10.4 (the genus of a smooth plane curve), Remark 6.9 (three theorems of Le; one of them is from a preprint that is not refereed), the text of Section 7.2 (the faces of a graph in the sphere), Remark 9.1 and Proposition 9.2 (2) (theorems of Milnor and of Milnor and Orlik on the number of spheres). They are never axioms. The first part of `CORRESPONDENCE.md` has the references.
- **Differences from the print.** A single Lean theorem can state less or more than the printed text; then the entry of `CORRESPONDENCE.md` says so and names the theorem that has the rest. Its last section lists all theorems that state less.
- **Level one.** Some auxiliary texts are printed for every `m ≥ 1`, and their Lean theorems are for `m ≥ 2` only, or cover only a part of the case `m = 1`: the second sentence of Lemma 4.4, the relations of Section 4.1, the text of Section A.6, and the facts (F1), (F2) and (F3) of Appendix A. The sentence after Theorem 8.1 has a theorem of its own for odd `m ≥ 3` only. These are the rows with the status `proved in part`. The theorems and corollaries have all printed levels.
- **The fan.** The paper cites Theorem 2.1 and the statement on the maximal cones in (F1) from another paper of the author, *Cluster parking functions and the doubled cluster fan*. Here Theorem 2.1 is proved for every `m ≥ 1` (`MilnorFibres.LevelOneFan.fan_level`). It is not a hypothesis. For (F1) see `PLZ5.linked_fan` (`m ≥ 2`) and `MilnorFibres.RotationArcs.xi_fan` (`m ≥ 1`, the fan only).
- **Two proofs.** Theorems 1.1 and 7.1 have two proofs. One does not use the classification of the finite irreducible Coxeter groups, and one does for odd `m`.
- **Not covered.** The open questions of Section 11, the credits to other papers and some connecting sentences have no Lean statement. The statements of fact inside the open questions do have Lean statements: the six rows Section 11 (1), (5), (7), (8), (9) and (11) of `CLAIMS.tsv`.

There is no separate short file with the main statements, and no independent comparison program was run on this repository. `VERIFY.md` prints the main statements and all definitions behind them, as Lean prints them.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author.

## Verification guide

`VERIFY.md` has, for each of the 19 numbered theorems and corollaries: the printed statement, the Lean names, the exact Lean statements, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` and `VERIFY-OTHER-2.md` have the other 115 entries, and `VERIFY-DEFINITIONS.md` and `VERIFY-DEFINITIONS-2.md` the definitions that only those entries use.

## Check

You need Linux or macOS, `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/milnor-fibres-lean
cd milnor-fibres-lean
git checkout milnor-fibres-v1
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh MilnorFibres
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MilnorFibres`. It does three things:

1. It builds `MilnorFibres/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each of the 361 Lean names in `CLAIMS.tsv`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles all 2,461 Lean files of `Library/` and `MilnorFibres/`. From an empty build folder this took 68 minutes of wall time and 457 minutes of processor time on a busy shared Linux machine with 16 processors; the build folder has 5.4GB. Mathlib and its packages need 7.4 GB of disk and the Lean toolchain 3.1 GB. In this measurement the compiled Mathlib was a copy of the same commit. After it, only comments in the Lean files and text in `CLAIMS.tsv` outside the columns `lean` and `second_proof` changed, but for one new row whose Lean name was in the table before. `leanchecker` passed on 2,458 of the 2,461 modules. On three copied third-party files written in the `module` style (`Library/ThirdParty/AlgebraicTopology/Cohomology/UniversalCoefficient.lean`, `Library/ThirdParty/Analysis/Normed/Module/Ball.lean`, `Library/ThirdParty/CategoryTheory/ObjectProperty.lean`) it stops with a segmentation fault, also when one file is run alone. Ordinary copies of these three files, with only the `module` header words removed, pass; `replay-three.sh` makes the copies and runs the check.

## Files

In `MilnorFibres/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the statements of the paper: printed number, label, kind, Lean names, status, assumptions, and a second proof, if there is one |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement in words, the differences, and the verdicts of the readers |
| `Statements.lean` | the file that imports the statements of the paper and lists them |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `ShortProofs/` | 187 files with statements of the paper and proofs that follow the printed ones; the comments have the proofs in words |

The names of the folders and files in `Library/`, and the prefixes of the Lean names, for example `MILROT`, `PLUF` or `K1`, are only names. The names with the prefix `LV1.` in `CLAIMS.tsv` are generated by the command `port_level` (`MilnorFibres/ShortProofs/LevelPort.lean`), so they have no `theorem` line in a file; the exceptions are `LV1.RetractLevelOne.retract_families` and `LV1.MilnorFibres.BaseLoops.qc_path_new`, which are written out. The comments of most files outside the folders `ThirdParty` have the proof in words ("Hand proof") and a statement of each main theorem in words ("Fidelity").

**Results of other papers.** The proofs here use theorems of other papers of the author, so `Library/` has their proofs also. They are results of these papers:

- *The Strong Parking Conjecture for reflection groups*, DOI [10.5281/zenodo.25704555](https://doi.org/10.5281/zenodo.25704555): the theorem that Remark 6.4 quotes.
- *Cluster parking functions and the doubled cluster fan*, a preprint: Theorem 2.1 and the maximal cones in (F1).
- The papers on realization spaces of polytopes that Section 10 cites: the constructions of polytopes there.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved in part` (a part of the printed text, or the case `m = 1`, has no theorem in the column `lean`; the column `assumptions` says which part), `proved relative to a cited hypothesis` (all of the printed text has Lean theorems, and one or more of them have a published theorem as a named hypothesis), `definition` (a definition of the paper and its Lean form). The column `assumptions` names each such hypothesis. The column `challenge` is not used: it is `-` in every row.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `milnor-fibres-v1`. `git rev-parse 'milnor-fibres-v1^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, 2026, https://doi.org/10.5281/zenodo.25704630. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).

484 files are, or have parts that are, changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source.

- 435 of the 449 files of `Library/ThirdParty/` and the 2 files of `Library/MilnorBase/ThirdParty/`, and parts of 31 other files of `Library/`, come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- 14 files of `Library/ThirdParty/` and a part of `Library/MilnorBase/Noncrossing/InvariantTheory.lean` come from the PaperLib library (https://github.com/google-deepmind/formal-papers).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).
