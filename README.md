# Lean proofs for "Cluster parking complexes and Milnor fibres of reflection groups"

Lean 4 proofs of the theorems of the paper *Cluster parking complexes and Milnor fibres of reflection groups* by W. J. Cahill. The files that belong to the statements of the paper are in `MilnorFibres/`. They use `Library/`, which has 2,408 more Lean files. `AuditExtra/` has eight files: Theorems 1.1 and 1.2 and two theorems on faces and on homology stated again from Mathlib alone, their proofs, and tests of the definitions.

**Paper.** W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, December 2026, DOI [10.5281/zenodo.25704630](https://doi.org/10.5281/zenodo.25704630). This DOI is reserved and answers "not found" until the paper is published. **Release:** `milnor-fibres-v1.5`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## What is proved, and what is not

Every numbered theorem and corollary of the paper has a Lean theorem without a cited hypothesis, and so has every numbered lemma and proposition with the exception of Proposition 9.2 (2). `CLAIMS.tsv` has 135 rows: the numbered statements, and claims in the text without a number. 128 rows have the status `proved`, 4 are definitions, and 3 are proved relative to a cited hypothesis.

- **Published theorems that are assumed.** Five published theorems are named hypotheses of some Lean statements in these three entries: Remark 6.9 (three theorems of Le; one of them is from a preprint that is not refereed), Remark 9.1 and Proposition 9.2 (2) (theorems of Milnor and of Milnor and Orlik on the number of spheres). They are never axioms. The first part of `CORRESPONDENCE.md` has the references.
- **Differences from the print.** A single Lean theorem can state less or more than the printed text; then the entry of `CORRESPONDENCE.md` says so and names the theorem that has the rest. Its last section lists all theorems that state less.
- **A theorem that says less.** `PLUF.odd_level`, one of the theorems in the rows of Theorems 1.1 and 7.1, is for odd `m ≥ 3` and the action by `R` only. The other theorems of these rows have the full statements.
- **New in this release.** `milnor-fibres-v1.5`: it adds two Lean files, `PeriodicPointsSigns.lean` and `PeriodicCountsSigns.lean`. The earlier theorems `periodic_points` and `subgroup_counts` for Theorems 6.8 and 6.11 have a hypothesis that fixes the sign of the map `q`, and the print does not fix it. The new theorems `periodic_points_printed` and `subgroup_counts_printed` are for each map `q` of Proposition 6.1, with either sign. No earlier Lean statement or proof changed; the first comments of `PeriodicPoints.lean` and `FixedCounts.lean` now say that these theorems are for one sign. The verdict SAME on the two earlier theorems is corrected in the same way. One AI reader read the two new statements before the printed text, without the proofs: the first says more than the print, with no clause weaker, and the second says the same.
- **New in `milnor-fibres-v1.4`.** It corrected text pages only: the quotations of Example 10.4 and of Section A.6, two references in other quotations, two notes in `CORRESPONDENCE.md` that still called the genus formula a hypothesis, and a dated note at two reader verdicts on Example 10.4. All Lean files, the settings and the check script were those of `milnor-fibres-v1.3`, byte for byte.
- **New in `milnor-fibres-v1.3`.** It proves two theorems that some statements had as hypotheses before. `MilnorFibres.PlaneGraph.schoenflies_faces`: each face of a connected finite graph in the sphere is an open disc with a closed walk as boundary; Section 7.2 uses it. `MilnorFibres.PlaneCurveHomology.curve_homology`: the first homology of the curve `P(x_0, x_1) = x_2^d` is free of the rank `(d-1)(d-2)`; Examples 1.3 and 10.4 use it for the genus 21. So the statements `face_disc`, `genus_twentyone`, `closed_surface` and `one_polytope` lost their cited hypothesis, and nothing else in them changed. `AuditExtra/` has the two new theorems from Mathlib alone. One AI reader compared `schoenflies_faces`, `curve_homology` and the present form of `face_disc` with the printed text, among altered statements, and accepted them; no separate reader has read the versions from Mathlib alone. The earlier release `milnor-fibres-v1.2` added `TwoTermAllLevels`, `LinkedLifts`, `SymmetriesAllLevels` and the folder `AuditExtra/`; the same reader has now read and accepted its ten theorems. `AuditExtra/readers/README.md` has the limits of this reading.
- **The fan.** The paper cites Theorem 2.1 and the statement on the maximal cones in (F1) from another paper of the author, *Cluster parking functions and the doubled cluster fan*. Here Theorem 2.1 is proved for every `m ≥ 1` (`MilnorFibres.LevelOneFan.fan_level`). It is not a hypothesis. For (F1) see `MilnorFibres.LinkedFanAllLevels.linked_fan_all` (every `m ≥ 1`).
- **Two proofs.** Theorems 1.1 and 7.1 have two proofs. One does not use the classification of the finite irreducible Coxeter groups, and one does for odd `m`.
- **Not covered.** The open questions of Section 11, the credits to other papers and some connecting sentences have no Lean statement. The statements of fact inside the open questions do have Lean statements: the six rows Section 11 (1), (5), (7), (8), (9) and (11) of `CLAIMS.tsv`.

`AuditExtra/Challenge.lean` states Theorems 1.1 and 1.2 from Mathlib alone. It was written from the printed text before the theorems of this repository were read. `AuditExtra/Solution.lean` proves these statements, and a comparison program (`lake comparator`) confirmed that they are the same; Section 5 of `VERIFY.md` has the commands and what was run. Two AI readers from different families compared these statements with the printed ones, without the proofs; `AuditExtra/readers/` has their reports. `VERIFY.md` prints the main statements and all definitions of `Library/` and `MilnorFibres/` behind them, as Lean prints them.

AI systems wrote the Lean statements, the Lean proofs and the proofs in words, under the direction of the author.

## Verification guide

`VERIFY.md` has, for each of the 19 numbered theorems and corollaries: the printed statement, the Lean names, the exact Lean statements, the definitions, the axioms, the hypotheses, the versions, and the commands to repeat the check. Start there. `VERIFY-OTHER.md` and `VERIFY-OTHER-2.md` have the other 116 entries, and `VERIFY-DEFINITIONS.md` and `VERIFY-DEFINITIONS-2.md` the definitions that only those entries use.

## Check

You need Linux, `git`, `curl` and `bash`. [elan](https://github.com/leanprover/elan) installs the Lean version that `lean-toolchain` names; the first two lines below install elan. This was run on Ubuntu 22.04; macOS was not tested. Have 30 GB of free disk and read the figures on memory below before you start.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y   # installs elan without a question
. "$HOME/.elan/env"                                                # puts lake and lean on the PATH
git clone https://github.com/latitude441/milnor-fibres-lean
cd milnor-fibres-lean
git checkout milnor-fibres-v1.5
# now compare the hashes: Section 4 of VERIFY.md has the command and the seven lines
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh MilnorFibres
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MilnorFibres`. It does three things:

1. It builds `MilnorFibres/`, `AuditExtra/` and the files of `Library/` that they import.
2. It asks Lean for the axioms of each of the 393 Lean names in `CLAIMS.tsv`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles all 2,624 Lean files of `Library/`, `MilnorFibres/` and `AuditExtra/`. Measured on 28 December 2026 for the release `milnor-fibres-v1.1`, which had 157 files fewer, from an empty home folder and an empty build folder, on a shared Linux machine with 32 processors and `LEAN_NUM_THREADS=16`: elan and the toolchain 18 seconds, the compiled Mathlib 69 seconds, the build 45 minutes. The largest single Lean process had 8.9 GB of resident memory (`MilnorFibres/ShortProofs/RankTwoComplex.lean`), and all Lean processes together at most 60 GB (shared pages are counted once for each process). Disk: 26.0 GB in all: toolchain 3.0 GB, Mathlib and its packages 7.2 GB, download cache 0.5 GB, build folder 15.3 GB.

To use less memory, limit the number of Lean processes: `LEAN_NUM_THREADS=4 bash check.sh MilnorFibres`. Without this, `lake` starts one process for each processor. Only the setting of 16 was measured.

`leanchecker`, which runs the kernel again on compiled files, passed on 29 December 2026 on 153 of the 154 Lean files that `milnor-fibres-v1.3` added or changed or that import a changed file; the other one is `Library/ThirdParty/JordanCurve.lean`. On the same day it passed on the modules of `milnor-fibres-v1.2` that declare something and are not among the three files named next; those that `milnor-fibres-v1.3` did not change were not run again. On 31 December 2026 it passed on the two Lean files that `milnor-fibres-v1.5` adds, on `PeriodicPoints.lean` and `FixedCounts.lean`, whose comments it changes, and on the two files that import one of these (`IterateComplex.lean` and `Statements.lean`); the other files did not change and were not run again. On four copied third-party files it stops with a segmentation fault, also when one file is run alone: `Library/ThirdParty/AlgebraicTopology/Cohomology/UniversalCoefficient.lean`, `Library/ThirdParty/Analysis/Normed/Module/Ball.lean`, `Library/ThirdParty/CategoryTheory/ObjectProperty.lean`, which are written in the `module` style, and `Library/ThirdParty/JordanCurve.lean`, which is not. Copies of these four files under other module names, with only the `module` header words removed, pass; `replay-three.sh` makes the copies and runs the check.

While step 1 runs, `check.sh` prints nothing more. In a second terminal, `tail -f .lake/build-MilnorFibres.log` shows the progress. The count starts near 18,200, because it includes the files of Mathlib, and its second number grows during the build (at the end 23,409). Warnings on deprecated names are expected; errors are not.

**In a container.** The check needs no sandbox and no special rights: it is `lake build` and a list of axioms. The optional comparison (`lake comparator`) needs the program `bwrap` and user namespaces; most containers do not allow them, and Section 5 of `VERIFY.md` says what to do. If elan warns that `$HOME` differs from the home folder of the user, this is harmless.

Section 5 of `VERIFY.md` has the commands to look at one theorem and to run `leanchecker`.

## Files

In `MilnorFibres/`:

| File | Content |
|---|---|
| `CLAIMS.tsv` | the statements of the paper: printed number, label, kind, Lean names, status, assumptions, and a second proof, if there is one |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement in words, the differences, and the verdicts of the readers |
| `Statements.lean` | the file that imports the statements of the paper and lists them |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `ShortProofs/` | 207 files with statements of the paper and proofs that follow the printed ones; the comments have the proofs in words |

In `AuditExtra/`:

| File | Content |
|---|---|
| `Challenge.lean` | the statements of Theorems 1.1 and 1.2 and all definitions that they need, from Mathlib alone; no proof |
| `Solution.lean` | the proofs of these statements from the theorems of `MilnorFibres/` |
| `ChallengeFaces.lean` | two theorems stated from Mathlib alone: the faces of a connected finite graph in the sphere (Section 7.2), and the first homology of the curve `P(x_0, x_1) = x_2^d` (Example 1.3); written after the theorems; no proof |
| `SolutionFaces.lean` | their proofs from the theorems of `MilnorFibres/` |
| `Sanity.lean`, `Sanity2.lean` | small examples that test the definitions |
| `Witness.lean`, `AllGroups.lean` | the hypotheses can hold, and each group of the paper is covered |
| `readers/` | the reports of two AI readers on Theorems 1.1 and 1.2, and of one AI reader on thirteen other theorems |

The names of the folders and files in `Library/`, and the prefixes of the Lean names, for example `MILROT`, `PLUF` or `K1`, are only names. The names with the prefix `LV1.` in `CLAIMS.tsv` are generated by the command `port_level` (`MilnorFibres/ShortProofs/LevelPort.lean`), so they have no `theorem` line in a file; the exceptions are `LV1.RetractLevelOne.retract_families` and `LV1.MilnorFibres.BaseLoops.qc_path_new`, which are written out. The comments of most files outside the folders `ThirdParty` have the proof in words ("Hand proof") and a statement of each main theorem in words ("Fidelity").

**Results of other papers.** The proofs here use theorems of other papers of the author, so `Library/` has their proofs also. They are results of these papers:

- *The Strong Parking Conjecture for reflection groups*, DOI [10.5281/zenodo.25704555](https://doi.org/10.5281/zenodo.25704555) (reserved until its publication): the theorem that Remark 6.4 quotes.
- *Cluster parking functions and the doubled cluster fan*, a preprint, DOI [10.5281/zenodo.25729591](https://doi.org/10.5281/zenodo.25729591) (reserved until its publication): Theorem 2.1 and the maximal cones in (F1).
- The papers on realization spaces of polytopes that Section 10 cites: the constructions of polytopes there.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (all of the printed text has Lean theorems, and one or more of them have a published theorem as a named hypothesis), `definition` (a definition of the paper and its Lean form). The column `assumptions` names each such hypothesis. The column `challenge` names the theorems of `AuditExtra/Solution.lean` and `AuditExtra/SolutionFaces.lean` that prove a statement of `AuditExtra/Challenge.lean` or `AuditExtra/ChallengeFaces.lean`; it is `-` in the other rows.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `milnor-fibres-v1.5`. `git rev-parse 'milnor-fibres-v1.5^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, 2026, https://doi.org/10.5281/zenodo.25704630. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).

619 files are, or have parts that are, changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source. One file, `Library/MilnorBase/Noncrossing/InvariantTheory.lean`, is in two of the groups below.

- 436 of the 584 files of `Library/ThirdParty/` and the 2 files of `Library/MilnorBase/ThirdParty/`, and parts of 31 other files of `Library/`, come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- 134 files of `Library/ThirdParty/` (the folders `Schoenflies/` and `JordanCurve/`) come from https://github.com/plby/lean-proofs (128 of them by Álvaro Begué; the 6 files on the Jordan curve theorem go back to rkirov/jordan_pick): the theorem of Jordan and Schoenflies.
- 14 files of `Library/ThirdParty/` and a part of `Library/MilnorBase/Noncrossing/InvariantTheory.lean` come from the PaperLib library (https://github.com/google-deepmind/formal-papers).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).
