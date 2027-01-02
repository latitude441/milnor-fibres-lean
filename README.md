# Lean proofs for "Cluster parking complexes and Milnor fibres of reflection groups"

Lean 4 proofs of the theorems of the paper *Cluster parking complexes and Milnor fibres of reflection groups* by W. J. Cahill. The files that belong to the statements of the paper are in `MilnorFibres/`. They use `Library/`, which has 2,477 more Lean files. `AuditExtra/` has eight files: Theorems 1.1 and 1.2 and two theorems on faces and on homology stated again from Mathlib alone, their proofs, and tests of the definitions.

**Paper.** W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, January 2027. It had no public identifier when this page was written. **Release:** `milnor-fibres-v1.14`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**What was known.** Without the symmetries the two spaces of Theorem 1.1 were known to be homotopy equivalent: each of them is homotopy equivalent to a wedge of `(mh+1)^n` spheres of dimension `n-1`, where `n` is the rank of `W`, by Douvropoulos and Josuat-Vergès (*Cluster parking functions*, arXiv:2402.03052) for the complex and by Milnor (*Singular points of complex hypersurfaces*, 1968) for the fibre. The equivalences here respect the symmetries; the author knows of no earlier proof of this, and cannot exclude one. The model for the retraction in Theorem 1.2 is a theorem of Orlik on Shephard groups (*Milnor fiber complexes for Shephard groups*, Adv. Math. 83 (1990), 135-154).

**This release.** No theorem in `CLAIMS.tsv` has a published theorem as a hypothesis. The section "Statements for the Palomar registry" says what the comparison covers, and the last section, "History of the releases", says what changed from one release to the next. The licence of the text is in `MilnorFibres/LICENSE-TEXT.md`. The pages `VERIFY*.md` quote the statements, definitions and axiom lists as Lean printed them for `milnor-fibres-v1.5`; the section "Status of this release" of `VERIFY.md` says how they were compared with the present files and which checks were run. Section 4 of `VERIFY.md` has the hashes of the files of this release. `milnor-fibres-v1.8`, which these pages name, was not published.

## Statements for the Palomar registry

`Challenge.lean` states Theorems 1.1 and 1.2 of the paper from Mathlib alone, and the standard fact that the data of these theorems exist for every group of the paper, with `sorry` in the place of each proof. There the groups of the paper are the finite Coxeter systems with a connected diagram; that these are all finite irreducible real reflection groups is classical and is not compared. One printed clause is not in `Challenge.lean`: the remark in brackets in Theorem 1.1 that the diagram is a tree. `MilnorFibres.AuditSolution.printed_1_1` in `AuditExtra/Solution.lean` proves it. `Solution.lean` proves the same statements from the theorems of this repository. `comparator.json` names them, and `lake comparator --config comparator.json` compares the two files and lets the kernels check the proofs.

**The definition of the complex.** The complex `CPF^(m)(W)` is defined in `Challenge.lean` by places `(t, i)` and the orbits of a shift, as in Section 2.2 of the paper. Douvropoulos and Josuat-Vergès define it by coloured almost positive roots and cosets of parabolic subgroups. Section 2.2 of the paper shows that the two definitions give the same complex. In Lean, `FUSSPL.unitProof_FUSSPL` (`Library/MilnorTools/ColOmOther.lean`) relates the places to the coloured roots with a vector; that theorem is proved here and is not compared, and the step to the cosets is in the paper. `R` and `S_1` are the symmetries of the paper. For `m = 1` and a suitable choice of the colours they are the automorphisms that Josuat-Vergès constructed; for rank at least three and `m ≥ 2` the paper does not compare them with his.

"Compared" says whether the statement is one of those in `comparator.json`. The other statements have Lean theorems too, and the comparison does not cover them. `MilnorFibres/CLAIMS.tsv` lists all 135 statements with all their Lean names.

| Printed statement | Lean name | Compared |
|---|---|---|
| Theorem 1.1 | `Palomar.theorem_1_1`, `Palomar.theorem_1_1_colouring` (from `MilnorFibres.AuditSolution.theorem_1_1` and `MilnorFibres.AuditSolution.theorem_1_1_colouring`) | yes, without the remark that the diagram is a tree |
| Theorem 1.2 | `Palomar.theorem_1_2` (from `MilnorFibres.AuditSolution.theorem_1_2`) | yes |
| (not numbered) the data of Theorems 1.1 and 1.2 exist for every group of the paper | `Palomar.setting_exists` (from `AuditExtra.AllGroups.setting_exists`) | yes |
| Theorem 2.1 | `MilnorFibres.LevelOneFan.fan_level` and 2 more | no |
| Theorem 2.2 | `MilnorFibres.Fan.fixcomplex` and 1 more | no |
| Theorem 3.5 | `K1.Z3Per.thm_period` and 3 more | no |
| Theorem 4.1 | `MilnorFibres.CriterionPrinted.criterion_printed` and 3 more | no |
| Theorem 5.1 | `MilnorFibres.Existence.exists_good` | no |
| Theorem 5.2 | `MilnorFibres.Existence.singular_polynomials` | no |
| Theorem 6.2 | `Z2EVEN.even` and 2 more | no |
| Theorem 6.8 | `MilnorFibres.PeriodicPoints.periodic_points_printed` and 1 more | no |
| Theorem 6.11 | `MilnorFibres.PeriodicPoints.subgroup_counts_printed` and 1 more | no |
| Theorem 6.13 | `ITRETRACT.iterates` | no |
| Theorem 7.1 | `PLZ1M.main_thm` and 2 more | no |
| Theorem 8.1 | `K1.LevelOneForms.form_ex` and 2 more | no |
| Corollary 8.2 | `PLF5.unit_sdrodd` and 1 more | no |
| Theorem 9.5 | `K1.LevelOneForms.level_one_types` | no |
| Theorem 10.1 | `CONN.main` and 1 more | no |
| Theorem 10.2 | `CONN.subgroup_diagram` and 3 more | no |
| Corollary 10.3 | `CONN.parabolic` and 1 more | no |

## What is proved, and what is not

Every numbered theorem, corollary, lemma and proposition of the paper has a Lean theorem without a cited hypothesis. `CLAIMS.tsv` has 135 rows: the numbered statements, and claims in the text without a number. 131 rows have the status `proved`, and 4 are definitions.

- **Published theorems that are assumed.** None. The theorems of Le that Remark 6.9 quotes are for all post-critically finite maps, and they are not proved here; `cycles` proves the sentence of the remark on the eigenvalues for the map that `q` induces. Some support files in `Library/` have theorems with a published theorem as a named hypothesis, for example the theorem of Jacobinski in `Library/MilnorTools/GoodForm.lean` and Theorem 9.4 of Bridgeland and Ruddat in `Library/MilnorTools/AddIso.lean`. No theorem of `CLAIMS.tsv` is one of them, and none has such a hypothesis.
- **Differences from the print.** A single Lean theorem can state less or more than the printed text; then the entry of `CORRESPONDENCE.md` says so and names the theorem that has the rest. Its last section lists all theorems that state less.
- **A theorem that says less.** `PLUF.odd_level`, one of the theorems in the rows of Theorems 1.1 and 7.1, is for odd `m ≥ 3` and the action by `R` only. The other theorems of these rows have the full statements.
- **Remarks 6.9 and 9.1.** The printed formula `dq^r_p(p) = κ^r p` is not in `cycles`; `iterate_euler` has it. Three clauses of the first paragraph of Remark 9.1 are not in `spheres_are_clusters`; `CORRESPONDENCE.md` names the theorems that have them. `number_of_spheres` has the symmetry of the degrees as a hypothesis; `degrees_symmetric` proves it for each irreducible finite Coxeter group. `WLevel.planeBouquet` says: the theorem of Milnor on the wedge of spheres is proved for weighted homogeneous polynomials in two variables.
- **The fan.** The paper cites Theorem 2.1 and the statement on the maximal cones in (F1) from another paper of the author, *Cluster parking functions and the doubled cluster fan*. Here Theorem 2.1 is proved for every `m ≥ 1` (`MilnorFibres.LevelOneFan.fan_level`). It is not a hypothesis. For (F1) see `MilnorFibres.LinkedFanAllLevels.linked_fan_all` (every `m ≥ 1`).
- **Two proofs.** Theorems 1.1 and 7.1 have two proofs. One does not use the classification of the finite irreducible Coxeter groups, and one does for odd `m`. The compared theorem uses `MilnorFibres.MainTheorem.main`, whose proof for odd `m` goes by the types of `W`.
- **Not covered.** The open questions of Section 11, the credits to other papers and some connecting sentences have no Lean statement. The sentence of the introduction that the Milnor number of the form on the quotient is the number of the `(m-1)`-clusters has no entry either. In Remark 6.9 the claims on the maps of Buff, Epstein and Koch have no Lean theorem (the degree `kN+1`, the divisibility, and the conclusion that they are `q` for type `A` and `m = 2k` up to a constant factor); Lean has only the uniqueness of `q` that the remark uses. The theorem of Terao that Remark 6.10 quotes has no Lean statement. The statements of fact inside the open questions do have Lean statements: the six rows Section 11 (1), (5), (7), (8), (9) and (11) of `CLAIMS.tsv`.

`AuditExtra/Challenge.lean` states Theorems 1.1 and 1.2 from Mathlib alone. It was written from the printed text before the theorems of this repository were read. `AuditExtra/Solution.lean` proves these statements, and a comparison program (`lake comparator`) confirmed that they are the same; Section 5 of `VERIFY.md` has the commands and what was run. Two AI readers from different families compared these statements with the printed ones, without the proofs; `AuditExtra/readers/` has their reports. On 31 December 2026 one more AI reader wrote down in words what the three statements of the top file `Challenge.lean` say, without the paper and the proofs, and another AI agent compared this with the printed theorems and found them the same. That was the file of `milnor-fibres-v1.8`; since then only its comments and the form of the statements changed (they were written as names of definitions), and `setting_exists` was added, which that reader did not see. On 1 January 2027 another AI reader wrote down in words what the four statements of the present `Challenge.lean` say, without its comments, the paper and the proofs, and another AI agent compared this with the paper. Theorems 1.1 and 1.2 say the same as the print. `theorem_1_1_colouring` says, as the print does, that a two-colouring exists, and it leaves out the printed reason that the diagram is a tree. `setting_exists` has no numbered statement in the paper; it says that the data that Section 2.1 takes as given exist. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements. `VERIFY.md` prints the main statements and all definitions of `Library/` and `MilnorFibres/` behind them, as Lean prints them.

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
git checkout milnor-fibres-v1.14
# now compare the hashes: Section 4 of VERIFY.md has the command and the eleven lines
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh MilnorFibres
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: MilnorFibres`. It does three things:

1. It builds `MilnorFibres/`, `AuditExtra/` and the files of `Library/` that they import.
2. It asks Lean for the axioms of each of the 393 Lean names in `CLAIMS.tsv`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles all 2,693 Lean files of `Library/`, `MilnorFibres/` and `AuditExtra/`. On 1 January 2027 all Lean files of this release (with `Challenge.lean` and `Solution.lean`) were built from an empty build folder in 55 minutes, on a shared Linux machine with `LEAN_NUM_THREADS=28`; only the compiled Mathlib was there before. Memory and disk were measured on 28 December 2026 for the release `milnor-fibres-v1.1`, which had fewer files, from an empty home folder and an empty build folder, on a shared Linux machine with 32 processors and `LEAN_NUM_THREADS=16`: elan and the toolchain 18 seconds, the compiled Mathlib 69 seconds, the build 45 minutes. The largest single Lean process had 8.9 GB of resident memory (`MilnorFibres/ShortProofs/RankTwoComplex.lean`), and all Lean processes together at most 60 GB (shared pages are counted once for each process). Disk: 26.0 GB in all: toolchain 3.0 GB, Mathlib and its packages 7.2 GB, download cache 0.5 GB, build folder 15.3 GB.

To use less memory, limit the number of Lean processes: `LEAN_NUM_THREADS=4 bash check.sh MilnorFibres`. Without this, `lake` starts one process for each processor. Only the setting of 16 was measured.

`leanchecker`, which runs the kernel again on compiled files, was run on 31 December 2026 on all 2,632 modules of `milnor-fibres-v1.8`, with one call for each module. It passes on all of them. On this release it was run on the 34 modules that were new or changed in `milnor-fibres-v1.11`, and it passes on them; it was not run again on the others.

Do not give `leanchecker` a name that stands for many modules, such as `Library`. `leanchecker NAME` checks `NAME` and all modules `NAME.*` in one process, and in Lean 4.36.0-rc1 it can then stop with a segmentation fault (exit code 139). The cause is a fault in Lean, not in the files that it checks. When the check of the first module ends, `leanchecker` releases the compiled files of this module, but a list of module names in Lean (`oleanRootCacheRef`, which the function `findOLean` uses) still points into them, and the next import reads the released memory. `LEAN_NUM_THREADS=1 leanchecker Lean.Data.Json` shows the same crash without any file of this repository. Before `milnor-fibres-v1.8` was complete, eight files of `Library/` had a folder of the same name beside them, for example `JordanCurve.lean` and `JordanCurve/`, and `leanchecker` crashed on these eight. So the 16 files in such folders are now in folders with the ending `Parts`, for example `JordanCurveParts/`, and no module of this release has submodules.

While step 1 runs, `check.sh` prints nothing more. In a second terminal, `tail -f .lake/build-MilnorFibres.log` shows the progress. The count starts near 18,200, because it includes the files of Mathlib, and its second number grows during the build (at the end 23,547). Warnings are expected (on deprecated names and on style); errors are not.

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
| `LICENSE-TEXT.md` | the licence of the texts |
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

- *Parking functions and fixed points for real reflection groups*, January 2027: the theorem that Remark 6.4 quotes. Comments in some Lean files name this paper by earlier titles, *The Strong Parking Conjecture for reflection groups* and *The exact range of the Strong Parking Conjecture for real reflection groups*, and the numbers of its statements there can be those of an earlier text.
- *Cluster parking functions and the doubled cluster fan*, January 2027: Theorem 2.1 and the maximal cones in (F1).
- The papers on realization spaces of polytopes that Section 10 cites: the constructions of polytopes there.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `proved relative to a cited hypothesis` (all of the printed text has Lean theorems, and one or more of them have a published theorem as a named hypothesis; no row has this status now), `definition` (a definition of the paper and its Lean form). The column `assumptions` names each such hypothesis. The column `challenge` names the theorems of `AuditExtra/Solution.lean` and `AuditExtra/SolutionFaces.lean` that prove a statement of `AuditExtra/Challenge.lean` or `AuditExtra/ChallengeFaces.lean`; it is `-` in the other rows.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `milnor-fibres-v1.14`. `git rev-parse 'milnor-fibres-v1.14^{commit}'` prints its commit.

## Citation

W. J. Cahill, *Cluster parking complexes and Milnor fibres of reflection groups*, preprint, January 2027. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`MilnorFibres/LICENSE-TEXT.md`). The comments inside the `.lean` files are under the Apache License 2.0 too, as the code is.

661 files are, or have parts that are, changed copies of the work of others, under the Apache License 2.0. A comment in each of these files names the source. One file, `Library/MilnorBase/Noncrossing/InvariantTheoryParts/Part1.lean`, is in two of the groups below.

- 465 of the 620 files of `Library/ThirdParty/` and the 2 files of `Library/MilnorBase/ThirdParty/`, and parts of 32 other files of `Library/`, come from the Tau Ceti project (https://github.com/TauCetiProject/TauCeti).
- 134 files of `Library/ThirdParty/` (the folders `Schoenflies/` and `JordanCurveParts/`, and the file `JordanCurve.lean`) come from https://github.com/plby/lean-proofs (128 of them by Álvaro Begué; the 6 files on the Jordan curve theorem go back to rkirov/jordan_pick): the theorem of Jordan and Schoenflies.
- 21 files of `Library/ThirdParty/` and parts of `Library/MilnorBase/Noncrossing/InvariantTheory.lean`, `Library/MilnorBase/Noncrossing/InvariantTheoryParts/Part1.lean`, `Library/MilnorTools/HeqOfHomotopic.lean` and `Library/WeightedLevel/Recog.lean` come from the PaperLib library (https://github.com/google-deepmind/formal-papers).
- One proof in each of `Library/MilnorTools/EvalZeroOfHom.lean` and `Library/MilnorTools/UniqueClusterOfCardEq.lean` is a changed copy from Mathlib (https://github.com/leanprover-community/mathlib4).
- `Library/SemialgProj/Qea.lean` and `Library/SemialgProj/Qeb.lean` come from https://github.com/google-deepmind/formal-papers-2026 (authors: Yu Wang and contributors).

## History of the releases

This section is not needed to judge the claims.

- **From `milnor-fibres-v1.13` to `milnor-fibres-v1.14`** (1 January 2027). Only `README.md`, `VERIFY.md` with its other parts, `CITATION.cff` and `formalization.yaml` changed. The texts now say that the author compared the formal statements of the main theorems with the printed ones. All Lean files, the settings and the scripts are those of `milnor-fibres-v1.13`, byte for byte.
- **From `milnor-fibres-v1.12` to `milnor-fibres-v1.13`.** Only `README.md`, `VERIFY.md` with its other parts, `MilnorFibres/CORRESPONDENCE.md`, `MilnorFibres/CLAIMS.tsv`, `CITATION.cff` and `formalization.yaml` changed. `CORRESPONDENCE.md` said that all mathematical claims of Remark 6.9 have a Lean theorem; this is corrected, and the entries of Remarks 6.9 and 6.10 now say what is not in Lean. The pages now say how the definition of the complex in `Challenge.lean` is related to the published one, and which of the two proofs of Theorem 1.1 is compared. The sentences on what was known before, and the description in `formalization.yaml`, are more exact. All Lean files, the settings and the scripts are those of `milnor-fibres-v1.12`, byte for byte.
- **From `milnor-fibres-v1.11` to `milnor-fibres-v1.12`.** Only text pages, the licence of the text, `CITATION.cff` and `formalization.yaml` changed. The pages now give January 2027 as the date of the paper, and the present title of the paper on parking functions. The comments inside the `.lean` files are now under the Apache License 2.0, as the code is; before, the licence text put those that are not copied under CC BY 4.0. The pages now say what was known before, with the article of Orlik (1990) as a source, and that some support files in `Library/` have theorems with a published theorem as a named hypothesis; and this section is new. All Lean files, the settings and the scripts are those of `milnor-fibres-v1.11`, byte for byte.
- **From `milnor-fibres-v1.10` to `milnor-fibres-v1.11`.** In `milnor-fibres-v1.10` four published theorems were named hypotheses of five theorems. The theorem of Milnor (1968) on the wedge of spheres was a hypothesis of `PLZ4.prop_crg`, `PLZ4.prop_crg_irr`, `MilnorFibres.QuotientFibre.number_of_spheres` and `MilnorFibres.SpheresAndClusters.spheres_are_clusters` (Remark 9.1 and Proposition 9.2 (2)), and three theorems of Le were hypotheses of `MilnorFibres.QuotedCycles.cycles` (Remark 6.9). These five theorems, and three theorems of `Library/` that the first four use, lost these hypotheses; nothing else in the statements changed. No theorem in `CLAIMS.tsv` has a published theorem as a hypothesis now. An AI reader has read the new form of `cycles` from the Lean text alone, and it says the same as the sentence of Remark 6.9 on the eigenvalues; the next entry has the details. 25 Lean files are new (in `Library/WeightedLevel/`, `Library/PlaneBouquet/` and `Library/LeDirect/`), and nine changed; the other Lean files, among them `Challenge.lean` and `Solution.lean`, and the scripts and settings are those of `milnor-fibres-v1.10`. `milnor-fibres-v1.10` was the first release with a proof of the theorem of Milnor and Orlik (1970, Theorem 1) on the number of the spheres (`CRGFIB.milnorOrlik`), which was a hypothesis of the first four of these theorems before. `milnor-fibres-v1.9` and `milnor-fibres-v1.8` are `milnor-fibres-v1.5`, rewritten in the module system of Lean for the Palomar registry, with corrections after an audit.
- **The readings for `milnor-fibres-v1.11`.** The theorem of Milnor and the three theorems of Le are no longer hypotheses. On 1 January 2027 an AI reader put the four changed theorems for Remark 9.1 and Proposition 9.2 and `WLevel.planeBouquet` into words, without the paper, the real names, the comments and the proofs, and another AI agent compared this with the paper. Proposition 9.2 is proved as printed, with no cited theorem. In Remark 9.1 the number of the spheres, both products and the number of the `(m-1)`-clusters are proved as printed, with no cited theorem. In the proofs `WLevel.milnorBouquet` takes the place of the former hypothesis, with the same text. On the same day one more AI reader put `cycles`, `cycle_expansion`, `WLevel.milnorBouquet` and `CRGFIB.milnorOrlik` into words in the same way, and another AI agent compared this with the paper. `cycles` says the same as the sentence of Remark 6.9 on the eigenvalues along the cycles. `cycle_expansion`, from which `cycles` follows, says more than that sentence: one number `s > 1` gives the bound `s^r` for all cycles. `WLevel.milnorBouquet` and `CRGFIB.milnorOrlik` together say all that the printed proof of Proposition 9.2 (2) takes from the theorems of Milnor and of Milnor and Orlik. They are for the weighted homogeneous polynomials `g` in at least two variables whose only critical point is `0`, and the first one is for the set `g = 1`. No separate reader has compared them with the text of the published theorems.
- **New in `milnor-fibres-v1.10`.** The theorem of Milnor and Orlik on the number of the spheres is proved, and the four theorems that had it as a hypothesis lost it.
- **From `milnor-fibres-v1.5` to `milnor-fibres-v1.8` and `milnor-fibres-v1.9`.** Each Lean file has the `module` header; four files of more than 10,000 lines are split; some files have more import lines, a larger limit for the running time of a proof, or a proof step that does not look into a definition of Mathlib; 16 files of `Library/` are in other folders, and the import lines that name them changed (the section "Check" says why). The command `port_level` marks its code as code for the elaborator. `Challenge.lean`, `Solution.lean`, `comparator.json` and `formalization.yaml` are new. No printed statement and no proof in words changed.
- **New in `milnor-fibres-v1.5`.** It added two Lean files, `PeriodicPointsSigns.lean` and `PeriodicCountsSigns.lean`. The earlier theorems `periodic_points` and `subgroup_counts` for Theorems 6.8 and 6.11 have a hypothesis that fixes the sign of the map `q`, and the print does not fix it. The new theorems `periodic_points_printed` and `subgroup_counts_printed` are for each map `q` of Proposition 6.1, with either sign. No earlier Lean statement or proof changed; the first comments of `PeriodicPoints.lean` and `FixedCounts.lean` now say that these theorems are for one sign. The verdict SAME on the two earlier theorems is corrected in the same way. One AI reader read the two new statements before the printed text, without the proofs: the first says more than the print, with no clause weaker, and the second says the same.
- **New in `milnor-fibres-v1.4`.** It corrected text pages only: the quotations of Example 10.4 and of Section A.6, two references in other quotations, two notes in `CORRESPONDENCE.md` that still called the genus formula a hypothesis, and a dated note at two reader verdicts on Example 10.4. All Lean files, the settings and the check script were those of `milnor-fibres-v1.3`, byte for byte.
- **New in `milnor-fibres-v1.3`.** It proves two theorems that some statements had as hypotheses before. `MilnorFibres.PlaneGraph.schoenflies_faces`: each face of a connected finite graph in the sphere is an open disc with a closed walk as boundary; Section 7.2 uses it. `MilnorFibres.PlaneCurveHomology.curve_homology`: the first homology of the curve `P(x_0, x_1) = x_2^d` is free of the rank `(d-1)(d-2)`; Examples 1.3 and 10.4 use it for the genus 21. So the statements `face_disc`, `genus_twentyone`, `closed_surface` and `one_polytope` lost their cited hypothesis, and nothing else in them changed. `AuditExtra/` has the two new theorems from Mathlib alone. One AI reader compared `schoenflies_faces`, `curve_homology` and the present form of `face_disc` with the printed text, among altered statements, and accepted them; no separate reader has read the versions from Mathlib alone. The earlier release `milnor-fibres-v1.2` added `TwoTermAllLevels`, `LinkedLifts`, `SymmetriesAllLevels` and the folder `AuditExtra/`; the same reader has now read and accepted its ten theorems. `AuditExtra/readers/README.md` has the limits of this reading.
