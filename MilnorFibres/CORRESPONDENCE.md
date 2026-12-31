# Correspondence between the paper and the Lean statements

Paper: *Cluster parking complexes and Milnor fibres of reflection groups* by W. J. Cahill, December 2026, [doi:10.5281/zenodo.25704630](https://doi.org/10.5281/zenodo.25704630). The printed text in this file is quoted from the version of the paper that names the release `milnor-fibres-v1.4`; `[...]` marks an omission. The DOI of the paper is reserved: it answers "not found" until the paper is published. In the quotations the references have names and years in place of numbers. "The paper on the Strong Parking Conjecture" is W. J. Cahill, *The Strong Parking Conjecture for reflection groups*, [doi:10.5281/zenodo.25704555](https://doi.org/10.5281/zenodo.25704555). "The paper on the doubled cluster fan" is W. J. Cahill, *Cluster parking functions and the doubled cluster fan*, a preprint, [doi:10.5281/zenodo.25729591](https://doi.org/10.5281/zenodo.25729591) (reserved in the same way). The paper cites Theorem 2.1 and the statement on the maximal cones in (F1) from it and does not print their proofs; here Theorem 2.1 and (F1) are proved.

This list has all numbered statements of the paper: Sections 1 to 10 and Appendix A, the facts (F1) to (F4) of the appendix with the paragraph before them, and claims in the text of Sections 1 to 11 and of Appendix A. Section 11 has open questions; only its statements of facts are listed.
Remarks 6.9 and 6.10 compare the map $q$ with published theorems. The claims of the paper in them have Lean theorems. The theorems of Le that Remark 6.9 quotes are not proved here; they are named hypotheses of one theorem, `MilnorFibres.QuotedCycles.cycles`. The work of Ueda and the theorem of Terao that the remarks quote have no Lean statement here; the uniqueness theorem of Crass in Remark 6.9 is proved here.
A listed statement can have parts that no theorem covers. The entry names them: see the notes, and each reader verdict that says "WEAKER". "Proved relative to a cited hypothesis" says that all of the printed text has theorems, and that a part of it has a published theorem as a named hypothesis.
The module `ParabolicLength`, and `family_marked` in `ChainsInFamily` (Theorem 10.2 for a family of subgroups) prove statements that the paper does not print. So this list and `CLAIMS.tsv` do not have them.

For each listed statement: the printed text, the Lean names, and the notes on the Lean statement with every difference that a reading of the two texts found. `CLAIMS.tsv` is
the same list as a table. "Proved" means that the theorem compiles without `sorry` and uses the axioms `propext`, `Classical.choice` and `Quot.sound` only; see `AXIOMS.txt`.

Hypotheses: a published theorem that is not proved here is never an axiom; it is a named hypothesis of the theorem, and `CLAIMS.tsv` and the entry name it. There are five: `CRGFIB.MilnorBouquet` (Milnor 1968, Theorem 6.5 and Section 9) and `CRGFIB.MilnorOrlik` (Milnor and Orlik 1970, Theorem 1) in the number of the spheres
of 9.1 and 9.2 (2), where the paper cites the same theorems; and three theorems of Le on the eigenvalues along the cycles of post-critically finite maps in `cycles` of Remark 6.9, where the paper cites them: `MilnorFibres.QuotedCycles.LeOutside` and `MilnorFibres.QuotedCycles.LePlane` (Le 2022, Theorems 2 and 1) and `MilnorFibres.QuotedCycles.LeAll` (Le 2026, an unrefereed preprint, Main Theorem). No theorem or corollary of the paper uses these three. Two theorems that the paper cites are proved here: the genus of the smooth plane curve of degree 8 in 1.3 and 10.4 (`MilnorFibres.PlaneCurveHomology.curve_homology`, for the curves `P(x_0, x_1) = x_2^d` of each degree `d ≥ 2`, not for every smooth plane curve), and the faces of a connected finite graph in the sphere in Section 7.2 (`MilnorFibres.PlaneGraph.schoenflies_faces`). `MilnorFibres.PeriodMap.period_of` has two statements of the paper as hypotheses, Proposition A.16 and
Lemma A.17; the entry of Proposition A.13 says why. `MilnorFibres.LoopProjection.projW_new` has as hypotheses the data of Lemma A.6 on the star of a vertex
(`LABELS`, `FACETS`, `WALLS`), which `star_new` proves; `proj_full_new` has the same conclusion without them. `MilnorFibres.BaseLoops.loop_mono_new` is stated for a given period map.

Levels: the names that start with `LV1.`, `AllLevels.` and `RealForms.` are theorems for every `m ≥ 1`. `LV1.X` is the theorem `X` with `1 ≤ m` in the place of `2 ≤ m` (Corollary 8.2: every odd `m ≥ 1`). They are in `ShortProofs/`. Most of them are made by the command `port_level` of `ShortProofs/LevelPort.lean`: it takes the proof term of `X` with the weaker hypothesis, and the kernel checks it as any other proof. The names that end in `_all` in the files `LinkedFanAllLevels`, `FanFactsAllLevels`, `NearPosAllLevels`, `RotationAllLevels`, `OddFormulaAllLevels`, `TwoTermAllLevels` and `SymmetriesAllLevels`, and `linked_lifts` in `LinkedLifts`, are also for every level.

Level one: all texts of this list have theorems for every level of the print. The release `milnor-fibres-v1.1` added those for the second sentence of Lemma 4.4, for (4.1), (4.2) and the same relation for `C_1`, for the sentence after Theorem 8.1 at `m = 1`, and for the facts (F1), (F2) and (F3). The release `milnor-fibres-v1.2` added the last three: that `C_1` is stable under `μ_D` (Section 4.1), that "linked" does not depend on the lifts ((F1)), and the shears, rotations and translations of Section A.6.

Proofs: a name that starts with `MilnorFibres.` is in `ShortProofs/`, and its proof follows the printed one, with the differences that the entry names. The other names are in
`Library/`; their proofs need not follow the printed ones. Theorems 1.1 and 7.1 have two proofs. `MilnorFibres.OddUniform.uniform` (Theorem 1.1) and `MilnorFibres.OddUniform.odd_uniform` (Theorem 7.1) are the same for all `W`: for odd `m` they use `PLUF.odd_level`, the theorem for the action by `R`.
The proofs of `MilnorFibres.MainTheorem.main` (Theorem 1.1) and of `PLZ1M.main_thm` go by the types of `W` for odd `m`. For even `m` Theorem 1.2 (`MilnorFibres.EvenLevels.even_levels`) has a proof that is the same for all `W`. "The same for all `W`" means that the theorem does not use the classification of the finite irreducible Coxeter groups; this was tested on the compiled files.

The quotations in this list were compared with the text of the paper, sentence by sentence. The numbers in this list, in `CLAIMS.tsv` and in the comments of the Lean files are those of the paper.

Reader verdicts: the entries of Sections 1 to 11 and the theorems of Appendix A have a line for each Lean theorem that says what an independent reader found. The independent reader is a separate AI reader. The words are SAME, STRONGER, WEAKER and DIFFERENT. A verdict is on one theorem, so WEAKER can also mean that other theorems of the entry have the other parts; the line "Coverage" in an entry judges all its theorems together. Some entries have a second reading. The readers of the theorems that the release `milnor-fibres-v1.1` added used the words FAITHFUL and FAITHFUL ON A SMALLER SCOPE; the second says that the theorem agrees with a part of the printed text or under a named condition, and the entry says which. These readers had the quoted sentences and the Lean statements, and not the proofs or the whole paper. One more reader read the ten theorems that the release `milnor-fibres-v1.2` added in `TwoTermAllLevels`, `LinkedLifts` and `SymmetriesAllLevels`, and `curve_homology`, `schoenflies_faces` and the present form of `face_disc`, which the release `milnor-fibres-v1.3` added. It had each statement as it is, altered and reworded, and used the words MATCH and MISMATCH. MATCH says that the Lean statement says what the printed text says, or more, in the part that the line names; `AuditExtra/readers/README.md` has the result and its limits. One more reader read `periodic_points_printed` and `subgroup_counts_printed`, which the release `milnor-fibres-v1.5` added; the entries of Theorems 6.8 and 6.11 say how. For Theorems 1.1 and 1.2, which were stated again from Mathlib alone, two AI readers of different families judged a list in which half of the statements were altered; the folder `AuditExtra/readers/` has their reports. The last section of this file lists each theorem with the verdict WEAKER or DIFFERENT and names the theorem that has the missing part.

Notation of the printed text: `\VC` is $V_{\mathbb C}$, `\cM` is $\mathcal M$, `\Kper` is $\mathcal K$, `\Sig` is $\Sigma^{(m)}$, `\ip ab` is $\langle a,b\rangle$, `\bk xy` is $\langle x\,|\,y\rangle$,
`\CPF` is $\mathrm{CPF}$, `\Dih` is $\mathrm{Dih}_{2D}$, `\M` is $\mathbf M$, `\id` is the identity, `\ii` is $\mathrm i$, `\eps` is $\varepsilon$, `\cO` is $\mathcal O$, `\sh` is the shift, `\St` is the star, `\inter` is the interior, `\C`, `\R`, `\PP` are $\mathbb C$, $\mathbb R$, $\mathbb P$.

The notes on a theorem of `ShortProofs/` are also the last part of the first comment of its file. Some notes were corrected here later. There "this file" and "here" mean that file, and the step numbers are those of the proof in that comment.
"The library" in the notes is the folder `Library/` of this repository.


## Theorem 1.1

Printed text:

> Let $W$ be a finite irreducible real reflection group with a two-colouring of its diagram (one exists, as the diagram is a tree), let $m\ge2$ and $D=mh+2$.
> \begin{enumerate}
> \item There is a good form of degree $D$.
> \item Let $Q$ be a good form, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then $|\CPF^{(m)}(W)|$ and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.AuditSolution.printed_1_1`, `MilnorFibres.MainTheorem.main`, `PLUF.odd_level`, `MilnorFibres.OddUniform.uniform`.

Hypotheses: none; the proof of main goes by the types of W for odd m; PLUF.odd_level is the proof without the types for odd m >= 3 and the action by R.

The Lean statement, and every difference that a reading found:

`main`: `W` is given as a finite irreducible Coxeter group with its simple generators; `V_ℂ = B → ℂ` in the coordinates of the simple roots; `h = χ.order` is the order of the product of the two colour classes. `IsGood` is Definition 2.4, `hQ.Lev` is `{Q = 1}`. `VT χ m` is the set of the vertices of the complex: the coloured almost positive roots with a
point in each class. `IsRot χ m s a` says that the action `a` of `W × μ_D` on the vertices is the action of `W` on the points, that `e^{2πi/D}` acts as the library rotation (`s = true`) or as its inverse (`s = false`), and that faces go to faces. The library rotation is `R⁻¹` of the paper, and the statement has both signs. An action with `IsRot` exists for
both signs, and it is unique, so the statement is for each such action. `CpfEquiv` is an equivariant homotopy equivalence with the geometric realization. There is no hypothesis and no cited theorem. The proof for odd `m` is by types; in the exceptional types it does not follow the proof of the paper in each step. The statement has no difference from the paper.

`odd_level`: Part (2) for odd `m ≥ 3`, for each good form and the action by `R`, with a proof that is the same for all `W`: it follows Section 7 of the paper, and the classification of the finite irreducible Coxeter groups is not among the theorems that it uses. The case `R⁻¹` follows for the form `x ↦ conj f(conj x)`, as in the text. The proof of `main` uses the classification for odd `m`. See also the entry of Theorem 7.1.

`OddUniform.uniform`: the statement of `MainTheorem.main` word for word. Its proof does not go by the types of `W`: for odd `m` it uses `PLUF.odd_level`, for even `m` Theorem 6.2. The group of the action by `R⁻¹` is obtained from the action by `R`.

`printed_1_1` (`AuditExtra/Solution.lean`): the printed theorem, stated from Mathlib alone. The definitions are in `AuditExtra/Challenge.lean`: the group with its action on `V` and the two-colouring, the places, the shift, the labels, the clusters, the classes `[x; y]`, the facets, the rotation `R`, the realization, the good forms. The file was written from the printed text before the theorems of this repository were read. Part 1: the diagram is a tree. Part 2: a two-colouring exists. Part 3: the parts (1) and (2) of the theorem, with `e^(2πi/D)` acting as `R` or as `R⁻¹`. The parts 2 and 3 are `Theorem_1_1_colouring` and `Theorem_1_1` of `AuditExtra/Challenge.lean`, written out; `theorem_1_1_colouring` and `theorem_1_1` prove these two definitions. The proof goes from `main` through the identity of the two descriptions of the complex, by coloured roots and by places. No difference from the paper.

Reader verdicts:

- `MilnorFibres.MainTheorem.main`: SAME as the printed statement 1.1: Existence of a good form, and for each good form and both signs of the rotation a W x mu_D-homotopy equivalence, m >= 2; no hypothesis beyond the printed ones. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLUF.odd_level`: WEAKER than the printed statement 1.1: Missing: even m, the sign R^{-1}, the existence of a good form. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.OddUniform.uniform`: SAME as the printed statement 1.1: m >= 2, a good form exists, every good form, both signs of the rotation; no hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.AuditSolution.printed_1_1`: MATCH with the printed statement 1.1, from both readers of `AuditExtra/readers/`. They had the printed text, the Lean statement and all its definitions with neutral names, and not the proof.


## Text after Theorem 1.1

Printed text:

> An equivalence as in part (2) restricts to a homotopy equivalence between the fixed sets of each subgroup of $W\times\mu_D$, and these restrictions are compatible with the inclusions of the fixed sets. So one map from the complex to the Milnor fibre gives all these equivalences.

Status: proved. Lean: `MilnorFibres.FixedSetMaps.main_fixed`, `MilnorFibres.FixedSetMaps.fixed_sets`.

The Lean statement, and every difference that a reading found:

`fixed_sets` is the general statement: `Fx H A` is the set of the points of `A` fixed by all elements of `H`, `fxm f hf H` is the restriction of `f` to `Fx H A → Fx H B`, and `incl` is the inclusion of the fixed set of the larger group in that of the smaller group. `main_fixed` is the printed sentence: for each finite irreducible `W`, each two-colouring, `m ≥ 2`,
each good form `Q` and both signs of the rotation there is one continuous map `f` from the geometric realization of the complex to `{Q = 1}` that commutes with `W × μ_D`, such that for every subgroup `H` of `W × μ_D` its restriction to the fixed sets is (the map of) a homotopy equivalence, and the squares commute. Empty fixed sets are allowed. There is no hypothesis beyond those of Theorem 1.1 and no cited theorem.

Reader verdicts:

- `MilnorFibres.FixedSetMaps.main_fixed`: SAME, Section 1.1, after Theorem 1.1: One equivariant map |Delta| -> {Q=1}, for R and for its inverse, restricts to a homotopy equivalence on the fixed sets of each subgroup, compatible with the inclusions. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FixedSetMaps.fixed_sets`: STRONGER, Section 1.1, after Theorem 1.1 (the general statement): Any group and any two G-homotopy equivalent spaces. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 1.2

Printed text:

> Let $W$ be as in Theorem 1.1, and let $m\ge2$ be even. There is a $W$-equivariant polynomial map $q\colon\VC\to\VC$, homogeneous of degree $D/2$, real on $V$ and zero only at $0$, with the following properties.
> \begin{enumerate}
> \item The function $P(x)=\ip{q(x)}{q(x)}$ is a good form of degree $D$.
> \item The set $Z=\{x\in\VC:q(x)\in V,\ P(x)=1\}$ is a strong deformation retract of $\{P=1\}$ by a homotopy that commutes with $W\times\Dih$.
> \item $Z$ is $W\times\Dih$-homeomorphic to $|\CPF^{(m)}(W)|$, where $e^{2\pi\ii/D}$ acts as $R$ and complex conjugation as $S_1$.
> \end{enumerate}
> In particular $|\CPF^{(m)}(W)|$ and $\{P=1\}$ are $W\times\Dih$-homotopy equivalent.

Status: proved. Lean: `MilnorFibres.AuditSolution.theorem_1_2`, `MilnorFibres.EvenLevels.even_levels`, `PLDIH.dihev`.

The Lean statement, and every difference that a reading found:

`W` is given as a finite irreducible Coxeter group with its simple generators, `V_ℂ = B → ℂ` in the coordinates of the simple roots, and `h = χ.order` is the order of the product of the two colour classes. `Dih` of the paper is the group of order `2D` that `e^{2πi/D}` and the conjugation generate; it is `DihedralGroup D`, where
`r 1` acts as `e^{2πi/D}` and `sr 0` as the conjugation (`PLDIH.IsCj`). On the complex (`PLDIH.IsDih`) `r 1` acts as the library rotation (`s = true`) or as its inverse (`s = false`), and `sr 0` as `S_1`, the automorphism with `conj ρ_1(v) = ρ_1(S_1 v)`. The library rotation is the inverse of the `R` of the paper, so `s = false` is the
clause of the paper, and the statement has both signs. The bilinear form `⟨ , ⟩` is that for which the roots have length 1; in the paper they have length `√2`, so the two forms `P` differ by the factor 2, and this changes no property. "For each action" is used where the paper says "the action", as an action with `IsDih` or `IsCj` is unique.
`HXP3T95HT.R (MILROT.Kx χ m)` is the geometric realization; `N3REC.GEquiv` is equivariant homotopy equivalence. There is no hypothesis and no cited theorem. No other difference from the paper.

`PLDIH.dihev`: the same theorem for the group `W × Dih` with conjugation, for both signs of the rotation; the entry of Remark 6.7 explains it.

That the conjugation of the statement is the printed `S_1[(t,i);y] = [(-t,i);y]` is proved, for all groups and all `m ≥ 1`: it is a clause of `FUSSPL.unitProof_FUSSPL` (see the entry of Theorem 2.1), and `th_cj` in `AuditExtra/Solution.lean` carries it to the classes `[x; y]`.

`theorem_1_2` (`AuditExtra/Solution.lean`): the printed theorem, stated from Mathlib alone; it proves the definition `Theorem_1_2` of `AuditExtra/Challenge.lean`, which was written from the printed text as for Theorem 1.1. There the rotation is the printed `R`, the conjugation is the printed `S_1`, and the roots have the square length 2, as in the paper. No difference from the paper.

Reader verdicts:

- `MilnorFibres.EvenLevels.even_levels`: SAME as the printed statement 1.2: All printed properties of q, P and Z, with both group actions; roots have length 1, so q and P differ from the print by a positive scale only. The conjugation on the complex is given by a formula and not named S_1; that it is the printed S_1 is proved: see the note above. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLDIH.dihev`: STRONGER than the printed statement 1.2: All of 1.2, for both signs of the rotation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.AuditSolution.theorem_1_2`: MATCH with the printed statement 1.2, from both readers of `AuditExtra/readers/`. They had the printed text, the Lean statement and all its definitions with neutral names, and not the proof.


## Text after Theorem 1.2

Printed text:

> The same picture with $q=\id$ has degree $D=2$, so it belongs to the level $m=0$, where the complex is the Coxeter complex of $W$ [Douvropoulos and Josuat-Vergès 2025, Remark 3.2]. It is the classical one: the unit sphere $S(V)$, which the mirrors cut into the Coxeter complex of $W$, is a retract of the quadric.
>
> For a real group this degree is $2$, and the unit sphere of $V$ is such a retract of $\{\ip xx=1\}$, as above.

Status: proved. Lean: `MilnorFibres.RealQuadric.least_degree`, `MilnorFibres.RealQuadric.sphere_retract`, `MilnorFibres.SphereComplex.sphere_complex`, `MilnorFibres.CoxeterSphere.coxeter_sphere`.

The Lean statement, and every difference that a reading found:

`V_ℂ = B → ℂ` in the coordinates of the simple roots, and the roots have length `1` in Lean, so `⟨x, x⟩ = 2 bil M x x`; `Quad` is `{x : 2 bil M x x = 1}`. `V` is the set of the vectors with real coordinates (`cjv x = x`), and `RealSphere` is the set of these in `Quad`.
`least_degree`: (1) an invariant homogeneous polynomial of degree `1` is `0`; (2) there is an invariant homogeneous polynomial of degree `2` that is not `0`, and its values are `2 bil M x x`. Constants (degree `0`) are not counted, as is usual. `sphere_retract`: a continuous map `H` on `[0, 1] × Quad` to `Quad` with `H 1 = id`, `H 0` onto the real unit sphere, `H t x = x` for each `t` and each `x` of the sphere. So the retraction is strong; in the orientation of the time that is common, it is `t ↦ H (1 - t)`. It commutes with `W × μ_2`, where `μ_2 = {1, -1}` acts by scalars (`μ_d` for the degree `d = 2`), and with conjugation. In the general theorem the fibre retracts onto a copy of a simplicial complex; that the mirrors cut the sphere of `V` into the Coxeter complex is in `coxeter_sphere`. The theorem of Orlik is not used. `W` is finite; it need not be irreducible. `B` is not empty in (2).

`RealSphere M` is the unit sphere of `V` as a subset of `V_ℂ = B → ℂ`, the set of the `x` with real coordinates and `⟨x, x⟩ = 1` (module RealQuadric; its theorem `sphere_retract` is the retraction, which commutes with `W`, `-1` and the conjugation). `GG cs 2` is `W × {1, -1}`, acting on `V_ℂ`. The theorem gives a finite simplicial complex `L` (`F1.IsComplex`: a finite set of finite sets of vertices, with the empty set, closed under subsets) on a finite set of vertices with an action of the group that keeps `L`, vectors `ρ v`, different for different vertices, and a homeomorphism `e` from the realization `|L|` to the sphere that commutes with the group and is `Σ x_v ρ_v` divided by its length. The realization `HXP3T95HT.R L` is the set of the barycentric coordinates with support in a face. `W` is a finite irreducible Coxeter group, as in the paper.

`coxeter_sphere`: `RealSphere M` is `S(V)` as a subset of `V_ℂ = B → ℂ`: real coordinates and `⟨x, x⟩ = 1`. `Quad M` is the quadric `⟨x, x⟩ = 1` in `V_ℂ`. `GG cs 2` is `W × {1, -1}`. `reV` is the vector of the real parts; for a point of the sphere it is the point itself as a vector of `V`.
The theorem gives a finite simplicial complex `L` with a `W × {1, -1}`-equivariant homeomorphism `e` of its realization to `S(V)`, where `e(x)` is `∑ x_v ρ_v` divided by its length, such that: the vectors `ρ_v` are exactly the vectors `w ω_i`, `ω_i` the dual basis of the simple roots; a set of vertices is a face if and only if one `w` maps all its members into the closed chamber; and two points of `|L|` are in the same open simplex (the same coordinates are `0`) if and only if their images in `S(V)` have for each root `b` the same sign of `(b, ·)`, that is, they are on the same mirrors and on the same side of each other mirror. The last clause says that the open simplices are the pieces into which the mirrors cut the sphere; this complex of pieces is the Coxeter complex.
Last clause: a homotopy `H` of the quadric in itself along the printed paths (`H t (a + ib)` is a positive multiple of `a + itb`) with `H 1 = id`, `H 0` in the sphere, `H t` the identity on the sphere, which commutes with `W`, `-1` and the conjugation (the parameter of the print is `1 - t`). `W` finite irreducible. No cited theorem.

Reader verdicts:

- `MilnorFibres.RealQuadric.least_degree`: SAME, Section 1.1, the least degree of a real group: No invariant form of degree 1 except 0, and 2(z,z), the printed <z,z>, is an invariant form of degree 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RealQuadric.sphere_retract`: WEAKER, Section 1.1, the unit sphere is a retract of the quadric: Missing: the sphere is a simplicial complex with the action ('such a retract' refers to a retraction onto a simplicial complex); the equivariant strong deformation retraction of {<x,x>=1} onto the unit sphere is complete. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.SphereComplex.sphere_complex`: WEAKER, Section 1.1, paragraph after Theorem 1.2: "the unit sphere S(V), which the mirrors cut into the Coxeter complex of W, is a retract of the quadric": Some finite complex with an equivariant homeomorphism to S(V); missing: that it is the Coxeter complex cut out by the mirrors, and that the sphere is a retract of the quadric. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.CoxeterSphere.coxeter_sphere`: STRONGER, Section 1.1, the sentence after Theorem 1.2 (sphere, Coxeter complex, retract of the quadric): It gives the triangulation of S(V) by the Coxeter complex (cells = sign patterns of the roots) and the retraction along the positive multiples of a+i(1-t)b (Lean runs t backwards); it adds the compatibility with W, -1 and the conjugation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Text after Theorem 1.2: every good form

Printed text (the introduction):

> The complex is also a retract of the Milnor fibres of the other good forms. Let $Q$ be any good form, and let $m$ be even, or let $m\ge1$ be odd and $W$ of type $A_n$, $B_n$, $D_n$, $H_3$ or $I_2(k)$. Then the fibre $\{Q=1\}$ contains a closed $W\times\mu_D$-stable subset that is $W\times\mu_D$-homeomorphic to $|\CPF^{(m)}(W)|$ and is a strong deformation retract of the fibre by a homotopy that commutes with $W\times\mu_D$. For even $m$ this follows from Theorems 4.1(4) and 6.2, and for odd $m$ it is Corollary 8.2.

Printed text (the abstract):

> At even levels for all groups, and at odd levels for all but the five exceptional groups of rank at least four, each such fibre retracts equivariantly onto a copy of the complex.

Status: proved. Lean: `MilnorFibres.EvenEveryForm.even_every_form` for even `m` and all `W`; `LV1.RetractLevelOne.retract_families` for odd `m ≥ 1` and the listed types.

The Lean statement, and every difference that a reading found:

`even_every_form` (`ShortProofs/EvenEveryForm.lean`): `W` is any finite irreducible Coxeter group, `χ` any two-colouring, `m > 0` even, `D = m * χ.order + 2`. A good form of degree `D` exists. For each good form `Q` and each of the two signs there is exactly one action of `W × μ_D` on the vertices of the complex in which `exp(2πi/D)` acts as `R` or as `R⁻¹`. For it there are a closed `W × μ_D`-stable set `A` in `{Q = 1}`, an equivariant homeomorphism from the realization of the complex onto `A`, and a homotopy of `{Q = 1}` from the identity to a map into `A` that fixes `A` at all times and commutes with `W × μ_D`. No cited theorem. It says nothing on complex conjugation and nothing on odd levels.

`retract_families` is Corollary 8.2 for every odd `m ≥ 1`; see that entry. The five exceptional groups of rank at least four are `H_4`, `F_4`, `E_6`, `E_7`, `E_8`.

Reader verdicts:

- `MilnorFibres.EvenEveryForm.even_every_form`: FAITHFUL ON A SMALLER SCOPE: the even levels only, `m ≥ 2`; the half of the two sentences on odd levels is not in it. For even levels it agrees in full, and it adds the existence of a good form and that the action is unique. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.
- `LV1.RetractLevelOne.retract_families`: see the entry of Corollary 8.2.


## Example 1.3

Printed text:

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

Status: proved. Lean: `MilnorFibres.RankTwoComplex.complex_graph`, `MilnorFibres.RankTwoForm.form_and_types`, `MilnorFibres.RankTwoEuler.euler_48`, `MilnorFibres.RankTwoQuotient.quotient_picture`, `MilnorFibres.RankTwoGraph.graph`, `MilnorFibres.RankTwoDiscs.discs`, `MilnorFibres.RankTwoEven.even_picture`, `MilnorFibres.GenusOfSurface.genus_twentyone`, `MilnorFibres.ClosedSurface.closed_surface`, `MilnorFibres.ClosedSurface.smooth_curve`, `MilnorFibres.PlaceLink.place_link`, `MilnorFibres.PlaceLink.complex_counts`, `MilnorFibres.TypeATwo.isRefl_iff`, `MilnorFibres.PlaneCurveHomology.curve_homology`, `MilnorFibres.AuditSolution.homology_of_curve`.

Hypotheses: none

The Lean statement, and every difference that a reading found:

`complex_graph`: The file has the definition of the complex by places from Section 2.2 of the paper, for `S_3` and `m = 2`, and nothing else: `W` permutes the coordinates of `ℚ³`; the simple roots are `(1,-1,0)` and `(0,1,-1)`, with square 2; the dual basis is `(2,-1,-1)/3` and `(1,1,-2)/3`; `omega3` and `l` are 3 times these vectors, to have
integers, which changes no clause. `F_t`, `d_x`, `l_x`, the shift, the labels, the compatibility, the clusters (maximal sets of pairwise compatible labels), the classes `[x; y]` and the facets `[C, u]` for a window `[s, s + 7]` are those of the text, and the laws of the text for them are proved (`F_zero`, `F_succ`, `br_one`, `sh_vec`). The
colours are `I_0 = {0}`, `I_1 = {1}`; the other colouring is the same after an exchange of the two indices, by the symmetry of the diagram. The faces of the complex are the subsets of the facets; all facets have two elements, so the edges are the facets. No other difference from the paper.

`form_and_types`: (a) "The only critical point is `0`" is: the differential of the polynomial function is `0` at `x` if and only if `x = 0`. `lin a` is the linear form with the coefficients `a`, and two forms are proportional if and only if the determinant `det` of their coefficients is `0`. The invariance under `W` is a condition on both sides of the
equivalence, so it is not in the statement. (b) The library has no genus of a complex curve. So the statement has the facts from which the genus and the punctures follow: the curve `P = w⁸` in the projective plane is smooth (its partial derivatives have no common zero but `0`), it has 8 points with `w = 0`, the other points are those of the
fibre (`w = 1`), and the numbers `(8-1)(8-2)/2 = 21` and `49 = 2 · 21 + 8 - 1`, the number of the circles for a surface of genus 21 with 8 punctures. The formula `(d-1)(d-2)/2` for the genus of a smooth plane curve of degree `d` is proved for the rank of `H_1` in `PlaneCurveHomology.curve_homology`. (c) The complex is that of each Coxeter system of type
`A_2` (two generators, `m_ab = 3`) with each two-colouring; its Coxeter number `χ.order` is 3 (`a2_order`). `HXP3T95HT.R (MILROT.Kx χ 2)` is the geometric realization, `N3REC.Wdg 49 1` the wedge of 49 circles.

`euler_48`: the Euler characteristic `-48` of the fibre and of the complex, as the alternating sum of the ranks of the integral singular homology (`eulerChar`). The fibre is `{P = 1}` for each form `P` of degree 8 in two variables whose only critical point is `0`, so for each product of 8 pairwise nonproportional linear forms, by `form_and_types`; the invariance under `S_3` is not a hypothesis. For the fibre the ranks `1, 49, 0`
are stated too. The complex is that of each Coxeter system of type `A_2` with each two-colouring, for `m = 2`. That both spaces are homotopy equivalent to a wedge of 49 circles is not in this statement; it is in `form_and_types`. No cited hypothesis.

`quotient_picture`: The bilinear form on `V_ℂ` is `⟨z, w⟩ = (c/2)(z_1 w_2 + z_2 w_1)` with a positive number `c` that depends on the scale of the coordinates; the statement is for each `c > 0`. The sphere is the one-point compactification `OnePoint ℂ`. `Fib c` is the Milnor fibre, `orb c` the relation of the orbits of `μ_8`, with the quotient topology on
the set of the classes; `Zer` is the set of the 8 points, and they are the zeros of `P` on the projective line. The rest of the properties of Theorem 1.2 for this `q`, the retraction and the homeomorphism of `Z` with the complex, is in the file on the link with Theorem 1.2. No other difference from the paper.

`graph`: A graph with 3 vertices and 9 edges is stated as: there are 3 points with `t³ = 1`, and they are in the set; the 9 maps `gam e` are continuous and one-to-one on `[0, 1]`, their ends are vertices, and the points of the open arcs are not vertices; the open arcs are pairwise disjoint; the set is the union of the vertices and the open
arcs. The point `∞` is not on the graph, as the absolute values have there the ratio infinity. No other difference from the paper.

`discs`: "Divides the sphere into 8 discs": there are 8 open, pairwise disjoint sets, their union is the complement of the graph in the one-point compactification `OnePoint ℂ`, and each is homeomorphic to the open unit disc. As discs are connected, the 8 sets are the connected components of the complement. "One zero of `P` in each": each set has
exactly one element of `Zer`, the set of the 8 zeros. No other difference from the paper.

`even_picture`: The statement is for each Coxeter system of type `A_2` (generators `a`, `b`, `m_ab = 3`) and each two-colouring. `E` are the coordinates `(z_1, z_2)` on `V_ℂ = B → ℂ`; the two simple reflections have the printed form with `ξ = 1` and with a third root of unity `ξ`, and they generate `W`. `p` is the polynomial map in the coordinates of the simple
roots that is the printed `q` in the coordinates `(z_1, z_2)`. `Properties` is the complete list of Theorem 1.2, with the group `W × Dih` and both signs of the rotation. The positive multiple is 1 for roots of length 1; for roots of length `√2`, as in the paper, it is 2. `Fib 1` is `{P = 1}` in the coordinates `(z_1, z_2)`, `Zerᶜ` is the sphere without the 8 zeros,
`tm` is the ratio `t`, and `OnGraph` is the condition `|t⁴ + 2t| = |2t³ + 1|`; the numbers and the shape of the graph are in the other files on this example. In (c) the quotient is stated as a quotient map whose fibres are the orbits of the cyclic group of order 8. `DihedralGroup.r i` acts on the complex as the power `i` of the rotation. No other difference from the paper.

`genus_twentyone`: let `cs` be a Coxeter system of type `A_2` (two nodes, `m_ab = 3`), so `W = S_3`. A good form of degree 8 exists, and for EACH good form `Q` of degree 8 there is a topological embedding `j` of `{Q = 1}` in the complex
projective plane (Mathlib: `ℙ ℂ (Fin 3 → ℂ)` with the quotient topology), `j(z) = [z_a : z_b : 1]`, such that the closure of the image is the zero set of the form `P(x_0, x_1) - x_2^8`, which is homogeneous of degree 8 and has no singular
point; the closure is compact and connected and has the genus 21; and `{Q = 1}` is the closure without its points on the line `x_2 = 0`, which are 8 points. `P` is `Q` with the variables of the two nodes named `0` and `1`.
`HasGenus T g`: the first singular homology of `T` with integral coefficients (Mathlib) is free of the rank `2g`. For a closed connected orientable surface this is the genus (Hatcher, Algebraic Topology, Example 2.36: `H_1(M_g) = ℤ^(2g)`).
No cited theorem: `H_1` of the curve `P(x_0, x_1) = x_2^d`, for a form `P` of degree `d ≥ 2` whose only critical point is `0`, is free of the rank `(d-1)(d-2)` by `PlaneCurveHomology.curve_homology`. The paper cites the degree-genus formula: N. Hitchin, Algebraic Curves (Oxford, B3b course 2009), Theorem 23, the genus is `(d-1)(d-2)/2`.
`F` is smooth if its partial derivatives have no common zero but `0`; for a form of degree `d ≥ 1` this is the condition of the source, by the formula of Euler.
LIMITS. Lean does not state that the curve is a closed orientable surface, as a manifold statement; it states smooth, compact, connected and the rank of `H_1`. `M(P)` for the polytope `P` is stated as `{Q = 1}` in the module `ShapesOfSThree` (`MilnorFibres.TypeATwo.example_shapes`).
All steps of the proof are proved in Lean.

`ClosedSurface.closed_surface`, `ClosedSurface.smooth_curve`: `IsClosedRiemannSurface S A`: `S` is compact, Hausdorff, connected, with a countable basis; with the atlas `A` of charts to `ℂ` it is a complex manifold (Mathlib's `IsManifold` for the class of analytic maps), and each change of charts has a positive real determinant at each point where it is defined. As `ℂ = ℝ²`, this is a closed oriented
surface. `smooth_curve` is this statement for each smooth connected plane curve and has no cited hypothesis. `closed_surface` is the statement of the two examples: for each good form `Q` of level 2 of `𝔖₃`, the closure `S` of `{Q = 1}` is a closed oriented surface of genus 21, and `{Q = 1}` is `S` without 8 points.
The genus is read as `H_1(S; ℤ)` free of rank 42. It is proved in `GenusOfSurface` and `PlaneCurveHomology`. No cited theorem. That `M(P)` is homeomorphic to `{Q = 1}` is the theorem of `ShapeSurface`, not restated here.

`PlaceLink.place_link`: the complex of `complex_graph`, which is defined by places, is the complex `MILROT.Kx χ 2` of all other theorems of this folder: a bijection of the vertices takes the subsets of the facets to the faces, and it agrees with the actions of `W` and of the rotation. The rotation in Lean is the inverse of the printed `R`.
`PlaceLink.complex_counts`: `n = 2`, `h = 3`, `D = 8`; the complex `MILROT.Kx χ 2` is a graph with 24 vertices and 72 edges, `24 - 72 = -48`, and Theorem 1.2 holds for it.
`TypeATwo.isRefl_iff`: in the coordinates `T` (`z_2 = conj z_1` on `V`) the reflections of `W` are exactly the elements that act as `(z_1, z_2) ↦ (ξ z_2, ξ⁻¹ z_1)`, `ξ³ = 1`. That each of the three `ξ` occurs is the theorem `ex_rf` of the same module, which has no reader verdict. The coordinates of `even_picture` have the clause `z_2 = conj z_1` on `V`.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem. The genus 21 is proved here; the paper cites the formula for the genus. The sentence on the Euler characteristic and the wedge of 49 circles has two theorems: `euler_48` for the number $-48$ of both spaces, and `form_and_types` for the homotopy equivalence of both with the wedge.

`curve_homology` (`ShortProofs/PlaneCurveHomology.lean`): let `P` be a form of degree `d ≥ 2` in two variables whose only critical point is `0`. The first singular homology of the curve `P(x_0, x_1) = x_2^d` in the complex projective plane is free of the rank `(d-1)(d-2)`. The coefficients are in any principal ideal domain of characteristic `0`; the example uses `ℤ` and `d = 8`, where the rank is `42 = 2·21`. The paper cites the formula for the genus of every smooth plane curve; the theorem is on these curves only. `homology_of_curve` (`AuditExtra/SolutionFaces.lean`) is the same statement with definitions from Mathlib alone, in `AuditExtra/ChallengeFaces.lean`.

Reader verdicts:

- `MilnorFibres.RankTwoComplex.complex_graph`: SAME as its part of the printed statement 1.3: 24 vertices, 72 edges, 24 - 72 = -48, for the printed definition by places written out for S_3 and m = 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoForm.form_and_types`: WEAKER than the printed statement 1.3: Missing: that the Milnor fibre is a surface of genus 21 with 8 punctures. Given are the smooth curve of degree 8, the 8 zeros and the arithmetic 21 = 7*6/2. The rest of its part is there: D = 8, product of 8 non-proportional linear forms, both spaces a wedge of 49 circles. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoEuler.euler_48`: WEAKER than the printed sentence of 1.3 on the Euler characteristic and the wedge: the Euler characteristic is complete for both spaces, and for every form of degree 8 with an isolated critical point. Missing: "are homotopy equivalent to a wedge of 49 circles"; `MilnorFibres.RankTwoForm.form_and_types` has it. The Lean statement and its definitions were read alone, without the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoQuotient.quotient_picture`: SAME as its part of the printed statement 1.3: q, the formula of P, the quotient by mu_8 as the sphere without the 8 zeros, and Z given by equal absolute values and by the printed equation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoGraph.graph`: SAME as its part of the printed statement 1.3: the set is a graph with the 3 vertices t^3 = 1 and 9 edges. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoDiscs.discs`: SAME as its part of the printed statement 1.3: the complement of the graph in the sphere is 8 disjoint open discs with one zero of P in each. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoEven.even_picture`: SAME as its part of the printed statement 1.3: coordinates with the printed reflections, q with the properties of 1.2, the retraction of the punctured sphere lifted to the fibre, and the quotient of the complex by the rotation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GenusOfSurface.genus_twentyone`: WEAKER than the printed statement 10.4: Gives only the clause "genus 21 with 8 punctures", for {Q=1}, with genus read as H_1 free of rank 42; absent: the polytope P and M(P), Aut(P), the graph equivalence, the annulus M_0(P), and the whole second paragraph. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.ClosedSurface.closed_surface`: WEAKER than the printed statement 1.3: Missing: the 24 vertices and 72 edges, the Euler characteristic, the 49 circles, and the quotient by mu_8 with its graph. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.ClosedSurface.smooth_curve`: WEAKER than the printed statement 1.3: Only the complex structure of a smooth plane curve, with connectedness as a premise. Missing: genus, punctures, the Milnor fibre. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaceLink.place_link`: WEAKER than Example 1.3, because it has no printed clause of the example. As a link of the two definitions of the complex it is SAME: vertices, facets and the action of W agree. The rotation in Lean is the inverse of the printed R. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaceLink.complex_counts`: WEAKER than the whole of Example 1.3; the clauses that it names are there without loss. Missing: the product of 8 linear forms; the genus 21 and the 8 punctures; the wedge of 49 circles; the explicit q and P; the quotient graph with 3 vertices, 9 edges and 8 discs. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.TypeATwo.isRefl_iff`: WEAKER than the printed statement 1.3: Given: w is a reflection if and only if it acts as (z_1, z_2) -> (xi z_2, xi^-1 z_1) for some xi with xi^3 = 1. Missing: each of the three xi occurs, z_2 is the conjugate of z_1 on V, and the rest of the example. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `MilnorFibres.RankTwoGraph.graph`: SAME as its part of the printed statement 1.3: the graph with the 3 vertices t^3 = 1 and 9 disjoint open edges. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoEven.even_picture`: SAME as its part of the printed statement 1.3: the coordinates, q, P, the retraction, the quotient graph and the lift of the retraction. The two simple reflections have the printed form; the third follows by composition. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoComplex.complex_graph`: SAME as its part of the printed statement 1.3: 24 vertices, 72 edges and 24 - 72 = -48 for the printed definition by places. It has no link to the complex of the other theorems. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GenusOfSurface.genus_twentyone`: SAME as its part of the printed statement 1.3: the smooth closure of degree 8, 8 points at infinity, and H_1 free of rank 42. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.ClosedSurface.closed_surface`: WEAKER than its part of the printed statement 1.3. Missing: the complex structure is not tied to the embedding in the plane; `smooth_curve` with the connectedness from `genus_twentyone` gives this. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.RankTwoQuotient.quotient_picture`: SAME as its part of the printed statement 1.3: the quotient by mu_8 is the sphere without the 8 zeros, and the points of Z go onto the printed curve. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ClosedSurface.smooth_curve`: SAME as its part of the printed statement 1.3, the smooth curve, for each degree. The connectedness is a premise; `genus_twentyone` gives it for the curve of the example. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoForm.form_and_types`: SAME as its part of the printed statement 1.3: a good form is a product of 8 pairwise nonproportional linear forms, and the complex and the fibre are homotopy equivalent to a wedge of 49 circles. The number 21 is arithmetic only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankTwoDiscs.discs`: SAME as its part of the printed statement 1.3: the complement of the graph in the sphere is 8 disjoint open discs with one zero of P in each. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reading for the release `milnor-fibres-v1.3`, by a separate AI reader, among altered and reworded statements (`AuditExtra/readers/release-1.3`):

- `MilnorFibres.PlaneCurveHomology.curve_homology`: MATCH, Example 1.3: the first homology of the curve `P(x_0, x_1) = x_2^d` is free of the rank `(d-1)(d-2)`. The paper has the degree 8; the reader had the sentence written out for a general degree `d`, and with the step from the genus to the homology. The reader had the printed passage, the Lean statement and its definitions, and not the proof.

No separate reader has read `MilnorFibres.AuditSolution.homology_of_curve`.


## Theorem 2.1

Printed text:

> Let $m\ge1$. There is a complete simplicial fan in the real vector space $\VC$ whose rays are spanned by the pairwise different vectors $\rho_1(v)$ and $\rho_2(v)$, for the vertices $v$ of $\Delta$. For $\nu=1,2$ and a set $A$ of vertices, the vectors $\rho_\nu(v)$, $v\in A$, span a cone of the fan if and only if $A$ is a face of $\Delta$. The fan is stable under $W$, under $\zeta$ and under complex conjugation, and
> \[
> \zeta\rho_1(v)=\rho_2(v),\qquad\zeta\rho_2(v)=\rho_1(Rv),\qquad\overline{\rho_\nu(v)}=\rho_\nu(S_\nu v)
> \]
> for two automorphisms $S_1$ and $S_2=R^{-1}S_1$ of $\Delta$.

Status: proved. Lean: `MilnorFibres.LevelOneFan.fan_level` for every `m ≥ 1`; `MilnorFibres.Fan.fan` for `m ≥ 2`; `FUSSPL.unitProof_FUSSPL` for the description by places, `m ≥ 1`.

`fan_level` (`ShortProofs/LevelOneFan.lean`): the printed statement for every `m ≥ 1`. `ray χ m b v` is `ρ_1(v)` for `b = false` and `ρ_2(v)` for `b = true`; `fuR` is the inverse of the printed `R`; `S12 χ m false`, `S12 χ m true` are `S_1`, `S_2`, and the clause `S12 χ m true v = fuR χ m (S12 χ m false v)` is `S_2 = R⁻¹ S_1`. The vertices are the coloured almost positive roots with a point of the orbit; `unitProof_FUSSPL` gives the description by places for the same complex and every `m ≥ 1`.

- Reader: `MilnorFibres.LevelOneFan.fan_level` SAME as the printed statement 2.1 for every `m ≥ 1`, together with `FUSSPL.unitProof_FUSSPL` for the places. The Lean statement was read without its proof and compared with the printed text.

The Lean statement, and every difference that a reading found:

`fan`: `V_ℂ` is the real vector space `V × V`, `(a, b) = a + i b`; `rotL (ang)` is the multiplication by `ζ = exp(iπ/D)`; `cjL` is the conjugation. `Δ` is `cpfL cs χ m`; the first clauses say that its vertices, their identification and its faces are those of
the paper (`V x y = [x; y]`, places `IsPl`, shift `shk`, vectors `lv`, compatible sets `Cmp` in the window `[s, s + D - 1]`, for every `s`). `Φ` is a set of finite sets of indices `(ν, v)`; `coneOf` is the cone that they span; `IsCompleteFan` says that `Φ` is
closed under subsets, the rays of each cone are independent, cones meet in common faces and cover `V_ℂ`. Difference: roots have length `1` in Lean and length `√2` in the paper, so the `l_x` differ by one common positive factor, which changes no clause. The theorem
says also more: no two of the vectors span the same ray. `m ≥ 2` (the paper has `m ≥ 1`; `LevelOneFan.fan_level` is for `m ≥ 1`) and `W` finite irreducible.

`unitProof_FUSSPL`: The theorem has places `V x y` for the vertices `[x;y]` with the printed vectors `ρ_1` and `ρ_2`. One clause is `R^(D-m) S (V (t,i) y) = V (-t,i) y`, where `S` is the reflection automorphism of the library. So the map `R^(D-m) S`, which the theorems of this folder use for the complex conjugation on the complex, is the printed `S_1[(t,i);y] = [(-t,i);y]` of Section 2.2.

Reader verdicts:

- `MilnorFibres.Fan.fan`: SAME as the printed statement 2.1: Complete simplicial fan, different rays, cones of one copy = faces, the three stabilities, the three formulas and S_2 = R^-1 S_1; it also states the printed description of the complex by places. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `FUSSPL.unitProof_FUSSPL`: WEAKER than the printed statement 2.1: it is the description of the complex by places: the vertices [x;y], the shift, the rays rho_1 and rho_2, the facets, W, the rotation and S_1, for every m >= 1, where the library rotation is the inverse of the printed R; this part agrees with Section 2.2. Missing: the fan itself. `MilnorFibres.Fan.fan` has it. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.


## Section 2.2: the window

Printed text:

> The set of the $[C,u]$, $u\in W$, does not depend on the choice of $s\in\Z$, which we fix.

Status: proved. Lean: `MilnorFibres.FacetDescriptions.described`.

The Lean statement, and every difference that a reading found:

`Fcs χ st m` is the set of the facets, `Fct χ st m C y f A` the description: `C` is an `m`-cluster (all lifts), `A` is the set of the classes of `(b, y b)`, `y` changes by `(-1)^m` under the shift, and in the window from `s` the vectors are `f(s) l_b`. The theorem `described` says that a set is a facet if and only if it has a description.

Reader verdicts:

- `MilnorFibres.FacetDescriptions.described`: SAME, Section 2.2, the independence of the window s: This is the printed sentence "does not depend on the choice of s". The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 2.2: clusters and coordinates

Printed text:

> An *$m$-cluster* is a maximal set of pairwise compatible $m$-labels. It has $n$ elements (Lemma A.7).
>
> Each $z\in\VC$ has unique coordinates $\psi_v,\varphi_v\ge0$ with
> \[
> z=\sum_v\psi_v\rho_1(v)+\sum_v\varphi_v\rho_2(v)
> \]
> that are supported on one cone.

Status: proved. Lean: `MilnorFibres.SmallFacts.cluster_card`, `MilnorFibres.SmallFacts.coordinates`.

Differences and notes:

`cluster_card`: a label is given by its lift in the window `[s, s + D - 1]`, `D = mh + 2`, for each integer `s`; `Cmp χ m s C` says that the elements of `C` are pairwise compatible. A maximal such set has `n = Fintype.card B` elements. `m ≥ 1`.
`coordinates`: `rho χ m ⟨false, v⟩` is `ρ_1(v)` and `rho χ m ⟨true, v⟩` is `ρ_2(v)`; the coordinates `a ⟨false, v⟩ = ψ_v`, `a ⟨true, v⟩ = φ_v` of each `z` exist and are unique. `m ≥ 2`. `W` finite irreducible. No cited theorem.
The sentence of the paper on the pairs of facets `(A, B)`, which it cites, is not quoted here and has no theorem.

Reader verdicts:

- `MilnorFibres.SmallFacts.cluster_card`: SAME, Section 2.2, "It has n elements": Maximal compatible sets have |B| = n elements, m >= 1; m-labels are given by their lifts in one window of length D. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.SmallFacts.coordinates`: SAME, Section 2.2, the coordinates psi_v, phi_v: Existence and uniqueness of the nonnegative coordinates supported on one cone, m >= 2. The text on pairs of facets (A,B), which the paper cites, is not in the statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Theorem 2.2

Printed text:

> Let $m\ge1$, $H\le G$ and $s=\dim_\C E_H$. The fixed set $|\Delta|^H$ has dimension at most $s-1$, and it is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$. It is empty for $s=0$.

Status: proved. Lean: `MilnorFibres.Fan.fixcomplex` for `m ≥ 2`; `MilnorFibres.LevelOneFan.fixed_level_one` for `m = 1`.

`fixed_level_one` (`ShortProofs/LevelOneFan.lean`): there is an action of `W × μ_(h+2)` on the vertices for `m = 1` in which `e^(2πi/D)` acts as the printed `R`, and for every subgroup `H` the three parts of the statement hold: the dimension, the wedge of `(D-1)^s` spheres of dimension `s - 1`, and the empty set for `s = 0`.

- Reader: `MilnorFibres.LevelOneFan.fixed_level_one` SAME as the printed statement 2.2 at `m = 1`. The Lean statement was read without its proof and compared with the printed text.

The Lean statement, and every difference that a reading found:

`R (Kx χ m)` is `|Δ|` in barycentric coordinates; `vtA` is the action of `G` on the vertices, `(w, z)` as `R^k w` for `z = exp(2πik/D)`, because `ρ_1(g v) = g ρ_1(v)` and `ζ² ρ_1(v) = ρ_1(R v)`; `Fx H` is the fixed set; `fxS H` is `E_H`; `Wdg N k` is
the wedge of `N` spheres of dimension `k` (for `k = 0` it has `N + 1` points). "Dimension at most `s - 1`" is stated as: the fixed set, a compact polyhedron in the space of barycentric coordinates, is contained in a finite union of affine subspaces `A` with
`dim A + 1 ≤ s`. `m ≥ 2` (the paper has `m ≥ 1`; `LevelOneFan.fixed_level_one` is for `m = 1`), `W` finite irreducible, `H` any subgroup.

Reader verdicts:

- `MilnorFibres.Fan.fixcomplex`: SAME as the printed statement 2.2: Each subgroup H: finite union of affine pieces of dimension at most s - 1, wedge of (D-1)^s spheres of dimension s - 1, empty for s = 0; e^(2 pi i/D) acts as the printed R. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Example 2.3

Printed text:

> Let $n=1$. Then $h=2$, $D=2m+2$, there are $D$ vertices, and the facets are the single vertices. The vectors $\rho_1(v)$ are the $\zeta^{mt_0+2j}\omega_1$, $0\le j<D$, where $1\in I_{t_0}$. A good form is $cx^D$ with $c\ne0$, and $\{cx^D=1\}$ is one orbit of $\mu_D$. The element $-1\in W$ and the element $e^{\pi\ii}\in\mu_D$ act in the same way on both sides. So the two $G$-sets are isomorphic. For $\mu_D$ acting through $R^{-1}$ the inversion of $\mu_D$ gives an isomorphism.

Status: proved. Lean: `MilnorFibres.RankOne.rank_one`.

The Lean statement, and every difference that a reading found:

The file has the definition of the complex by places from Section 2.2 of the paper for `n = 1`, and nothing else: `W = {1, -1}` (`ℤˣ`), the simple root `α = √2`, the fundamental weight `ω₁ = 1/√2`, the Coxeter word `c` of the two-colouring with `1 ∈ I_(t₀)`, `t₀ ∈ {0, 1}`, the elements `F_t`, the places
`Place`, the coroots `d` and the weights `l`, the shift `[k]`, the labels, the compatibility `Compat` of two labels, the clusters as the maximal sets of pairwise compatible labels, the vertices as the classes of the pairs of a place and a vector of the orbit, and the facets as the lifts of a cluster to a window
`[s, s + D)` with an element of `W`. (a) holds for each window. The points of the geometric realization are the vertices, as all facets are single vertices; so an isomorphism of the sets of vertices is an isomorphism of the `G`-spaces. `R` is a permutation of finite order, and in (e) the two maps `e` are given on the elements
`(u, e^(2πik/D))` of `W × μ_D` with `k ≥ 0`: `e(R^k u v) = e^(±2πik/D) u e(v)`. The level is each `m ≥ 0`. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.RankOne.rank_one`: SAME as the printed statement 2.3: D vertices, single-vertex facets, the vectors rho_1, the good forms cx^D, one orbit, the element -1, and the isomorphisms of G-sets for R and for R^-1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Definition 2.4

Printed text:

> A \emph{good form} for $(W,m)$ is a homogeneous $W$-invariant polynomial $P$ on $\VC$ of degree $D$ whose only critical point is $0$. Its \emph{Milnor fibre} is $\{P=1\}\subset\VC$.

Status: definition. Lean: `MilnorFibres.Sectors.good_form`.

The Lean statement, and every difference that a reading found:

`V_ℂ` has the coordinates at the simple roots; `χ.order` is the Coxeter number `h`; `LINEZ.gC cs w` is the action of `w ∈ W`. `MILROT.IsGood` is the definition that all files use; its condition says that the partial derivatives vanish together only at `0`, and `good_form` says that this is the condition on the differential.
All statements are for each finite irreducible `W`, with no theorem of a paper as a hypothesis. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.Sectors.good_form`: SAME as the printed statement 2.4: The definition used is homogeneous of degree D, W-invariant, critical point exactly 0; it is stated for each finite Coxeter group. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 2.5

Printed text:

> Let $\Gamma$ be a finite group of linear maps of $\C^N$, let $P$ be a $\Gamma$-invariant polynomial whose only critical point is $0$, and let $E=(\C^N)^\Gamma$. Then the only critical point of $P|_E$ is $0$.

Status: proved. Lean: `MilnorFibres.GoodForms.restrict`.

The Lean statement, and every difference that a reading found:

`Γ` is a finite subgroup of the invertible linear maps of `ℂ^N` (not only unitary). "The only critical point is 0" is stated as: the derivative at `x` is `0` if and only if `x = 0`. No homogeneity is used. No difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.restrict`: SAME as the printed statement 2.5: Finite linear group, invariant polynomial, only critical point 0; same conclusion on the fixed space. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 2.6

Printed text:

> Let $\Gamma$ be a finite group of unitary maps of $\C^N$, and let $P$ and $Q$ be $\Gamma$-invariant homogeneous polynomials of degree $D\geq2$ whose only critical point is $0$. Then $P+z(Q-P)$ has this property for all but finitely many $z\in\C$, and $\{P=1\}$ and $\{Q=1\}$ are $\Gamma$-equivariantly diffeomorphic.

Status: proved. Lean: `MilnorFibres.Sectors.pencil`.

The Lean statement, and every difference that a reading found:

`Γ` is a finite group of linear isometries of `ℂ^N`. "Diffeomorphic": `φ` is a homeomorphism of `ℂ^N` with `φ(0) = 0`, real-analytic in both directions off `0`, that commutes with `Γ` and maps `{P = 1}` onto `{Q = 1}`. The two sets are closed submanifolds that do not contain `0`, so `φ` restricts to a diffeomorphism. The
statement has more than the paper: `φ` is a map of the whole space and `Q ∘ φ = P`.
All statements are for each finite irreducible `W`, with no theorem of a paper as a hypothesis. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.Sectors.pencil`: STRONGER than the printed statement 2.6: Finite exceptional set, and an equivariant homeomorphism of C^N, real-analytic both ways off 0, with Q(phi(x)) = P(x); this gives the printed diffeomorphism. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 2.7

Printed text:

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

Status: proved. Lean: `MilnorFibres.Gradients.good_diffeo`, `MilnorFibres.Gradients.fix_crit`, `MilnorFibres.Gradients.gradient_remark`, `MilnorFibres.GradientMap.gradient_map`.

The Lean statement, and every difference that a reading found:

`V2` is `ℂ²` as the functions on `Fin 2`, `E2` the same space with the Hermitian norm. `G` is the group of the maps `x ↦ z (e_i x_(σ i))_i` with `σ` a permutation of the two coordinates, `e_i = ±1`, `z¹⁰ = 1`, that is `W × μ_10` acting on `ℂ²`; `sp σ e` is the signed permutation. The Coxeter number of type
`B_2` is `4`, so `D = 2·4 + 2 = 10` and the degree of a system of `(W, 2)` is `2·4 + 1 = 9`; these two numbers stand in the statements. `IsSystem` is the definition of a system in the cited paper on the parking conjecture: equivariant, coordinates homogeneous polynomials of degree `9`, only zero `0`; it is reduced if all
fixed points are simple. "Diffeomorphic" is stated as: a homeomorphism of the whole space, real-analytic in both directions off `0`, commutes with `G` and maps one fibre onto the other; `0` is on no fibre, and the fibres are closed submanifolds, so the restriction is the diffeomorphism of the text. `dirs P` is the set of
the points of the projective line on which the homogeneous polynomial `P` is `0`. The cited formula in (f) (Abo, Seigal, Sturmfels) is proved. In (a) `W` is any finite Coxeter group with its geometric representation and `D ≥ 2`. No other difference from the paper.

`GradientMap.gradient_map`: for each finite Coxeter group `W` (also reducible), each degree `D ≥ 2` and each good form `P` there is a polynomial map `g` with `⟨g(x), v⟩ = dP_x(v)` for all `v`; it is the only map with this property, it is homogeneous of degree `D - 1`, `W`-equivariant and zero only at `0`, and its fixed points are the critical points of `P(x) - ½⟨x, x⟩`. The roots have length `1`, so `⟨ , ⟩` is half of the printed form; this changes no clause. No cited theorem.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem. The general gradient is in `gradient_map`, the diffeomorphism in `good_diffeo`, and the example of type $B_2$ in `gradient_remark`.

Reader verdicts:

- `MilnorFibres.Gradients.good_diffeo`: STRONGER than the printed statement 2.7: First sentence: the fibres of any two good forms are G-equivariantly diffeomorphic, by a map of the whole space; also for reducible W. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Gradients.fix_crit`: SAME as the printed statement 2.7: Fixed points of the gradient = critical points of P - <x,x>/2, in orthonormal coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Gradients.gradient_remark`: SAME as the printed statement 2.7: The B_2 example in full: 81 simple and 49 not all simple fixed points, the two polynomials, 10 and 6 lines, 8 points on each line, the differentials, and the diffeomorphism. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GradientMap.gradient_map`: WEAKER than the whole of Remark 2.7; the clauses that it names are there without loss. Missing: the equivariant diffeomorphism of the Milnor fibres, and the example of type B_2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `MilnorFibres.Gradients.good_diffeo`: STRONGER than the first sentence of the printed statement 2.7: an equivariant homeomorphism of the whole space, real-analytic in both directions off 0, for each degree >= 2 and also for reducible W. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Gradients.gradient_remark`: SAME as its part of the printed statement 2.7: all clauses of the example of type B_2. The general sentence on the gradient is not in it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Gradients.fix_crit`: SAME as its part of the printed statement 2.7: the fixed points of the gradient are the critical points of P(x) - <x,x>/2, in orthonormal coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.Gradients.good_diffeo`: STRONGER than its part of the printed statement 2.7: the first sentence, for each degree >= 2 and also for reducible W, by one map of the whole space. This is a later reading, against the present printed text; the proof was not read.
- `MilnorFibres.Gradients.fix_crit`: SAME as its part of the printed statement 2.7: its clause: the fixed points of the gradient are the critical points of P(x) - <x,x>/2. This is a later reading, against the present printed text; the proof was not read.
- `MilnorFibres.Gradients.gradient_remark`: SAME as its part of the printed statement 2.7: the example of type B_2, with the sentences on systems and on reducedness. This is a later reading, against the present printed text; the proof was not read.
- `MilnorFibres.GradientMap.gradient_map`: WEAKER than the printed statement 2.7: the general gradient only. Missing: the diffeomorphism, which `MilnorFibres.Gradients.good_diffeo` has, and the example, which `MilnorFibres.Gradients.gradient_remark` has. This is a later reading, against the present printed text; the proof was not read.


## Proposition 2.8

Printed text:

> Let $P$ be a homogeneous polynomial of degree $D\ge2$ on $\C^s$, $s\ge1$, whose only critical point is $0$. Then $\{P=1\}$ is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$. In particular, for a good form $P$ and $H\le G$ the fixed set $\{P=1\}^H$ is homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$ with $s=\dim_\C E_H$, and it is empty for $s=0$.

Status: proved. Lean: `MilnorFibres.GoodForms.wedge`, `MilnorFibres.GoodForms.wedge_fix`.

The Lean statement, and every difference that a reading found:

Critical points as in `restrict`. No cited theorem (Milnor, Pham) is a hypothesis. `wedge_fix` holds for each degree `D ≥ 2`. No difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.wedge`: SAME as the printed statement 2.8: First statement: wedge of (D-1)^s spheres of dimension s - 1, for s >= 1 and D >= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GoodForms.wedge_fix`: STRONGER than the printed statement 2.8: Second statement: the fixed sets of all subgroups H, empty for s = 0; also for reducible W and each degree D >= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 2.9

Printed text:

> Proposition 2.8 and Lemma 2.5 do not use that the group is real. Let $\Gamma\subset\GL_N(\C)$ be any finite group, $P$ a $\Gamma$-invariant form of degree $D\geq2$ whose only critical point is $0$, $w\in\Gamma$, $z^D=1$ and $d=\dim\ker(w-z)$. Then the set of the points $x$ with $P(x)=1$ and $wx=zx$ is homotopy equivalent to a wedge of $(D-1)^d$ spheres of dimension $d-1$ if $d>0$, and it is empty if $d=0$. Section 9 says more on complex reflection groups.

Status: proved. Lean: `MilnorFibres.GoodForms.complex_group`.

The Lean statement, and every difference that a reading found:

`Γ` is any finite subgroup of the invertible linear maps of `ℂ^N`. For `d = 0` the sphere of dimension `-1` is the empty set, so the set is empty. The first sentence of the remark (the two proofs do not use that the group is real) is what `restrict`, `wedge` and
this theorem show. The last sentence of the remark points to a later section and has no claim. No difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.complex_group`: SAME as the printed statement 2.9: Any finite subgroup of GL_N(C), w in it, z^D = 1; empty for d = 0. The last sentence of the remark has no claim. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.GoodForms.complex_group`: SAME as the printed statement 2.9: the wedge of (D-1)^d spheres of dimension d-1 for d > 0 and the empty set for d = 0, for any finite subgroup of GL_N(C). This is a later reading, against the present printed text; the proof was not read.


## Lemma 2.10

Printed text:

> Let $P$ be a good form and $U=\{x\in\VC:\Re P(x)>0\}$. The map $\lambda(x)=P(x)^{-1/D}x$, with the principal root, is a $G$-homotopy equivalence $U\to\{P=1\}$, inverse to the inclusion. The space $\{P=1\}$ has the $G$-homotopy type of a finite $G$-CW complex.

Status: proved. Lean: `MilnorFibres.GoodForms.halfspace`, `MilnorFibres.FiniteType.level_cw`.

The Lean statement, and every difference that a reading found:

`halfspace`: `i` is the inclusion and `l` is `λ`. The conclusion lists all parts of the sentence: both are `G`-maps, `l i` is the identity, `i l` is homotopic to the identity through `G`-maps (`GHo`). Any degree `D` that is not `0`. The second sentence of the
lemma (finite `G`-CW type) is not in this file.

`level_cw`: `X` is a Hausdorff space with a finite CW structure and a cellular action (`N3LAT.NCW`: `G` permutes the cells, and the characteristic map of `g e` is `g` after that of `e`; so an element that keeps a cell fixes it pointwise). The proof of the paper cites Illman's theorem on smooth compact
`G`-manifolds; here no theorem is cited. The theorem holds for every good form of every degree `D ≠ 0`. No difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.halfspace`: STRONGER than the printed statement 2.10: First statement: lambda is G-equivariant and inverse to the inclusion up to G-homotopy; also for reducible W and any D that is not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FiniteType.level_cw`: STRONGER than the printed statement 2.10: Second statement: G-homotopy type of a finite G-CW complex; also for reducible W and any D that is not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 3.1

Printed text:

> Let $Y$ be the smallest flat with $z\in Y_\C$, and let $W_Y$ be its pointwise stabiliser. Each flat function on a sector at $z$ extends continuously to the closure of the sector. Its values on $Y_\C$ near $z$ do not change if we continue it along a path near $z$ in $\Vreg$ to the same sector or to another one. The restrictions of the flat functions to $Y_\C$ are the functions $\ip x{w(x)}/\kappa$ for the solutions $w$ of the system
> $dw=m\sum_{b|_Y\neq0}d\log(b|_Y)\,\pi_b w$ with values in $Y_\C$. (The sum commutes with $W_Y$, so it maps $Y_\C$ into itself.) The flat functions that vanish on $Y_\C$ near $z$ form a space of dimension $\codim Y$.

Status: proved. Lean: `MilnorFibres.Sectors.sector`.

The Lean statement, and every difference that a reading found:

The statement is for `m ≥ 1`, as in the paper. `IsSector cs z S`: `S` is a component of the points `x` of a small ball around `z` with `Re(e b(x)) ≠ 0` for the roots `b` with `b(z) = 0`, where `|e| = 1`. `YC cs z` is `Y_ℂ`, the points on all mirrors that contain `z`. "Near `z`" is a ball; its radius `ρ` does not depend on
`f`. In the clause on paths `γ` is a path in the regular points of the ball, `G t` are the germs along it, and `f`, `f'` are flat on `S`, `S'` with the first and the last germ; then both have the same limit at each `y ∈ Y_ℂ` in the ball. `IsFlatY cs m z w N`: `w` has values in `Y_ℂ` and has on `N` the derivative of the system. The roots
have length `1`, so `π_b w = (b, w) b`; `bil` is half the form of the paper, which changes each `f` by one constant factor and not the set of the functions. `2/(m h + 2)` is `1/κ`. `Kz` is the space of the flat functions on `S` with limit `0` on `Y_ℂ` near `z`; the last clause is `dim Kz + dim Y = n`. That the sum maps `Y_ℂ` into itself is the
clause before the last three. The reason in the text (the sum commutes with `W_Y`) is not a part of the statement.
All statements are for each finite irreducible `W`, with no theorem of a paper as a hypothesis. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.Sectors.sector`: STRONGER than the printed statement 3.1: Extension to the closure, no change under continuation to any sector, the restricted system both ways with its stability, and dimension codim Y; for m >= 1 (print: m >= 2). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 3.1: the system and the flat functions

Printed text:

> It is integrable: for a flat $X$ of codimension two the sum of the $\pi_b$ over the roots $b$ that vanish on $X$ is a scalar on each irreducible component of $X^\perp$ and $0$ on $X$, so it commutes with each of these $\pi_b$.
>
> As $\sum_b\pi_b$ commutes with $W$ and has trace $nh/2$, it is $h/2$ times the identity. For a flat vector $w$ let $f(x)=\ip x{w(x)}/\kappa$. Then
> \[\tag{3.2}
> df=\ip w{dx},\qquad f(e^tx)=e^{\kappa t}f(x)\quad(t\in\C),
> \]
> where the second equation is meant along the path $e^{ut}x$, $0\le u\le1$. Indeed $d\ip xw=\ip w{dx}+m\sum_b db\,\ip bw/2=(1+mh/2)\ip w{dx}$. We call $f$ a *flat function of level $m$*. The flat functions form a local system $\cS=\cS^{(m)}(W)$ on $\Vreg$ of dimension $n$. For a product of irreducible groups we take the product of the systems. In rank one $w=x^m$ and $f=x^{m+1}/(m+1)$.

Status: proved. Lean: `MilnorFibres.Integrable.integrable`, `MilnorFibres.Integrable.scalar_on_component`, `MilnorFibres.Integrable.commutes`, `MilnorFibres.Integrable.sum_projections`, `MilnorFibres.Integrable.flat_function`, `MilnorFibres.Integrable.homogeneous`, `MilnorFibres.FlatVectors.flat_iff`, `MilnorFibres.FlatVectors.flat_solution`, `BOUNDM.of_flat`, `PLZ5.euler_at`, `PLZ5.sol_one`, `MilnorFibres.FlatScaling.scaling`, `MilnorFibres.FlatScaling.branch_ex`, `MilnorFibres.RankOneFlat.rank_one_flat`, `MilnorFibres.LocalSystem.local_system`.

The Lean statement, and every difference that a reading found:

`V_ℂ = B → ℂ` in the coordinates of the simple roots. The roots have length `1` in Lean, so `π_u(x) = (u, x) u` is `pr M u x • cv u` (the paper has length `√2` and `⟨b, w⟩ b/2`); `PR cs` is the finite set of the positive roots, one from each pair. `Omm cs m z ξ x` is `Ω_z(ξ) x = m ∑_u ((u, ξ)/(u, z)) (u, x) u`. `IsFlatm cs m w U` says `dw = Ω w` on `U`. `h = χ.order`.
`commutes`: clause 1 the commutation with each `π_b`, clause 2 the value `0` on `X`, for each set `X` of vectors of `V` (so for flats of each codimension; the text has codimension two). `scalar_on_component`: `A` is a real scalar on each subspace `U` of `V` that the reflections `s_b`, `b` in `S`, keep and that is irreducible for them; an irreducible component of `X^⊥` is such a subspace.
`sum_projections` is the statement on `h/2`. `integrable`: at each regular point `z`, (1) the derivative of `Ω` is symmetric and (2) the endomorphisms `Ω_z(ξ)`, `Ω_z(η)` commute, so the curvature is `0`; (3) for each `w₀` there is a solution near `z` with the value `w₀` at `z`. `flat_function`: on each open set without mirror points, for `w` with `dw = Ω w` and `f = ⟨x, w⟩/κ`, `df = ⟨w, dx⟩`; the form in Lean is half of `⟨ , ⟩`, on both sides, and `2/(mh+2) = 1/κ`. The converse direction of `BOUNDM.of_flat` (each flat function comes from such a `w`) is `grad_ex`, `to_flat` in the library.
`homogeneous`: `IsCont cs χ m γ G` says that `G u` are the germs of a flat function continued along `γ`; here `γ(u) = e^(ut) x`. The value of the continued function at the end is `e^(κt)` times that at the start. The two systems are for `m ≥ 1` in (3), for each `m` elsewhere. `W` is finite irreducible. No cited theorem.

`IsFlatm cs m w U` says `dw = Ω w` on `U`; `IsSolm cs χ m f z` says that `f` solves near `z` the system of second order with the equation of Euler, which is the form of "flat function of level `m`" in the other Lean theorems (`Integrable.homogeneous`, `PLZ5.sol_one`). The roots have length `1` in Lean, so `bil` is half of `⟨ , ⟩`, on both sides of each equation, and `2/(mh+2) = 1/κ`.
`flat_iff`: on an open set `U` without mirror points a function `f` is such a solution at each point of `U` if and only if `f = ⟨x, w⟩/κ` on `U` for a flat vector `w` on `U`. `flat_solution`: for each flat vector `w` on `U`, `f = ⟨x, w⟩/κ` is a solution at each point of `U`, and `df = ⟨w, dx⟩`. With `Integrable.homogeneous` this gives the second equation of the text for each flat vector. Both follow from `BOUNDM.of_flat`, `BOUNDM.grad_ex` and `BOUNDM.to_flat` of the library. `W` is finite and irreducible, each `m`. No cited theorem.

`PLZ5.euler_at` is the equation of Euler for a solution, and `PLZ5.sol_one` says that in rank one each solution is a multiple of `x^(m+1)`.

Equation (3.2) for the branches of a flat vector along the path (`scaling`, `branch_ex`): `V_ℂ = B → ℂ` in the coordinates of the simple roots; the roots have length `1` in Lean, so `bil` is half of `⟨ , ⟩`, on both sides of each equation. `fl χ m w x = ⟨x, w(x)⟩/κ`, as `2/(mh+2) = 1/κ`.
A multivalued solution along the path is written as its branches: `w u` is a function near `γ(u) = e^(ut) x` that solves `dw = Ω w` on an open set `O u` without mirror points that contains `γ(u)` (`IsFlatm`), and for `u'` near `u` in `[0, 1]` the functions `w u'` and `w u` are equal near `γ(u')`. This is the usual continuation along the path.
`scaling`: (1) for each `u` in `[0, 1]` the branch `f_u` has at each point `z` of `O u` the differential `⟨w_u(z), dx⟩`; (2) the value at `e^t x` of the branch at the end of the path is `e^(κt)` times the value at `x` of the branch at the start. For each complex `t`.
`branch_ex`: the hypothesis can be satisfied for each start: for each flat vector `w` on an open set `U` without mirror points, each `x` in `U` and each `t` there is such a family with `w 0 = w` near `x`. It is `w_u(z) = e^((κ-1)ut) w(e^(-ut) z)`. `W` finite irreducible, each `m`. No cited theorem.

The last sentence, rank one (`rank_one_flat`): `B` has one element, `x = ⟨α, z⟩` is the coordinate. `w = x^m α` is a flat vector where `x ≠ 0`, its function `⟨x, w⟩/κ` is `x^(m+1)/(m+1)`, and each solution is near each point a multiple of it. Each `m`. No cited theorem.

The local system (`local_system`): `FlatFn cs χ m U` is the space of the flat functions of level `m` on an open set `U` without mirror points, and `res` is the restriction. (1) A function on a union of open sets is flat if and only if it is flat on each of them. (2) Each regular point has arbitrarily small convex open neighbourhoods without mirror points. (3) On each nonempty one of them the space has the dimension `n`, and the restriction to each nonempty connected open subset is bijective. Together this says that the flat functions form a local system of dimension `n`: a locally constant sheaf with fibres of dimension `n`. `W` is finite and irreducible, each `m`. For a product of irreducible groups the text makes a definition; it has no Lean statement here. No cited theorem.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem. The trace $nh/2$ is the trace of the sum in `sum_projections`, which is $h/2$ times the identity.

Reader verdicts:

- `MilnorFibres.Integrable.integrable`: SAME, Section 3.1, "It is integrable": Closed and commuting coefficients, and a local solution with each start value at each regular point. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Integrable.scalar_on_component`: STRONGER, Section 3.1, the scalar on the components: For the roots orthogonal to any set X, so for flats of each codimension; scalar on each irreducible stable subspace. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Integrable.commutes`: STRONGER, Section 3.1, the commutation: For any set X, not only codimension two: the sum commutes with each pi_b and is 0 on X. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Integrable.sum_projections`: SAME, Section 3.1, the sum of the projections: Lean roots have length 1, so (b,x)b is the printed pi_b and the sum is h/2 times x. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Integrable.flat_function`: SAME, Section 3.1, the first equation of (3.2): df = <w,dx> for f = <x,w>/kappa, kappa = D/2; the factor 2 between the two forms is on both sides. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Integrable.homogeneous`: WEAKER, Section 3.1, the second equation of (3.2): Missing: that f = <x,w>/kappa for a flat vector w is a solution in the sense of the hypothesis (which contains the Euler equation); for such solutions the printed equation along e^{ut}x is complete. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatVectors.flat_iff`: SAME, Section 3.1: definition of a flat function, f(x)=<x,w(x)>/kappa for a flat vector w: Right side is the printed definition for one-valued w on an open set without mirrors, up to replacing w by 2w; left side is the second-order system, which the paper does not print; all m>=0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatVectors.flat_solution`: WEAKER, Section 3.1, equation (3.2): df=<w,dx> and f(e^t x)=e^{kappa t}f(x): df=<w,dx> matches; missing: the scaling law along the path e^{ut}x (only its derivative form Df(z)z=kappa f(z) is stated). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `BOUNDM.of_flat`: WEAKER, Section 3.1, equation (3.2): df=<w,dx> and f(e^t x)=e^{kappa t}f(x): The same content as `MilnorFibres.FlatVectors.flat_solution`, for any f that agrees with <x,w(x)>/kappa on U. Missing: the scaling law along the path. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.euler_at`: WEAKER, Section 3.1, the second equation of (3.2): Missing: the equation for f(e^t x); it gives only the Euler equation near z, which is part of its hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.sol_one`: WEAKER, Section 3.1, the case of rank one: Missing: that x^{m+1}/(m+1) is a flat function and w = x^m; it says only that each solution is a multiple of x^{m+1}, and the multiple may be 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatScaling.scaling`: STRONGER, Section 3.1, equation (3.2): df = <w,dx> on each branch and f(e^t x) = e^(kappa t) f(x) along e^(ut)x, kappa = D/2, all complex t; the paper has m >= 1 here, Lean has every m >= 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatScaling.branch_ex`: SAME, Section 3.1, equation (3.2), the branch along the path: Each local flat vector continues along e^(ut)x, u in [0,1]; this is what "multivalued solution" and "along the path" need, so `scaling` is not empty; every m >= 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankOneFlat.rank_one_flat`: SAME, Section 3.1, rank one: w = x^m and f = <x,w>/kappa = x^(m+1)/(m+1), with df = <w,dx>; each solution is locally a multiple of x^(m+1). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LocalSystem.local_system`: STRONGER than the sentence of Section 3.1 on the local system: it is for every m >= 0, and the section has m >= 2. The other sentences of the section are not in it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 3.2

Printed text:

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

Status: proved. Lean: `Z3Wall.lem_wall`, `MilnorFibres.PeriodExistence.real_form`. Column `second_proof`: `MilnorFibres.WallFunctions.wall_functions`.

The Lean statement, and every difference that a reading found:

The statement is for each finite irreducible `W`, each two-colouring and `m ≥ 1` (as in the print), and it is word for word the statement `Z3Wall.lem_wall` of the library (last lines of the file). The flat functions on `C` are represented on the tube `C + iV`, which is convex and has no mirror point.
`IsSolm`: flat of level `m` near the point. `BVm`: with continuous extension to the closure. `re2c x` is the real point `x`, `oCh`, `cCh` the open and the closed chamber, `cv (ω l)` the point `ω_l`. "`f` vanishes on the wall" is: `f` tends to `0` at each point of the closed wall. `uS χ m k` is `i^m` for `k ∈ I_1` and `1` for `k ∈ I_0`.
`IsTurnm cs χ m 1 j f g` says `T_j f = g`: a flat function `F` on the convex set `{Re b > 0 for the positive roots b ≠ α_j, Im α_j > 0}` is `f` on its part in the tube, and `g(z) = F(s_j z)`. `Tq` is the right side of (3.3): `(-1)^(m+1) q_j` for `k = j`, `q_k + Γ_jk q_j` for `j ∈ I_1`, `q_k + (-1)^m Γ_jk q_j` for `j ∈ I_0`.
From the library file with this statement only the two definitions `Tq` and `Gam` are used, no theorem. Quoted from the general library: the edge basis with its positivity (the maximum principle of step (1)), the form of the half turns (`HREALM.numbers`), the scaling lemma on trees. Lemma A.1 is used in its proved form. No published theorem is a hypothesis.
REMARK ON THE PRINT. In step (4) the rank-two number is computed at the level `m` itself. The print does the same.

Notes:

- Second proof: `MilnorFibres.WallFunctions.wall_functions`, with the same statement. In the step with two mirrors it uses the conjugate half turn.
- The proof in `Library/` is another one. Other proofs of this folder that quote Lemma 3.2 use the proof in `Library/`.

One more theorem:

* `real_form`: for the same `W`, `χ` and `m` there is exactly one `R` with `IsRl`. `IsRl` says that `R` is, near each regular point, a real span of a basis of flat functions, stable under continuation in `V^reg/W`, and equal on the chamber to the real span of the functions `q_j` of Lemma 3.2 (with the scaling `p_j(ω_j) = 1`; a positive scaling does not change the real span). It does not restate all clauses of Lemma 3.2; these are in the library theorem `Z3Wall.lem_wall`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.real_form`: WEAKER than the printed statement 3.2: It gives only the text after the lemma (the real span of p_i, i^m p_k continues to one real form). Missing from Lemma 3.2: the functions that vanish on a wall form a line; p_j > 0 on C; p_j = alpha_j^(m+1) times a function without zeros; the p_j form a basis (not a clause); the half-turn formulas (3.3). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `Z3Wall.lem_wall`: STRONGER than the printed statement 3.2: all clauses: the line of the flat functions that vanish on a wall, p_j > 0, the factor alpha_j^(m+1), the values at the omega_l, the basis, and the four half-turn formulas. More: m = 1. A flat function on C is given as one on the tube over C. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.WallFunctions.wall_functions`: STRONGER than the printed statement 3.2: the same statement as `Z3Wall.lem_wall`. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.


## Definition 3.3

Printed text:

> Let $\Sig(W)$ be the set of the points $x\in\VC$ such that, for one sector at $x$, all real flat functions on this sector have a real limit at $x$.

Status: definition. Lean: `MilnorFibres.Sectors.sig_sector`.

The Lean statement, and every difference that a reading found:

`Sig cs χ m R` is `Σ^(m)(W)`; `R` is the real structure: `R e` is the set of the real flat functions near the regular point `e`, and `Z3Flat.real_ex` shows that it exists. `RLim cs χ m R x S`: all real flat functions on the sector `S` have a real limit at `x`.
All statements are for each finite irreducible `W`, with no theorem of a paper as a hypothesis. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.Sectors.sig_sector`: SAME as the printed statement 3.3: The set has the printed definition; it is also stated that a sector exists and that the choice does not matter, as the text after the definition says. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 3.4

Printed text:

> The set $\Sig(W)$ is closed in $\VC$, stable under $W$ and under scaling by positive numbers.

Status: proved. Lean: `MilnorFibres.RealLocus.sig_closed_stable`.

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group (`IsIrreducible M`), `m ≥ 1`, any two-colouring `χ`. `V_ℂ` is `B → ℂ`, the coefficients at the simple roots; `pr M b z` is `⟨b, z⟩` for the root `b` with square `1` (the paper has square `2`; the mirrors and the signs are the
same); `wC cs g` is the action of `g`. `IsSolm cs χ m f z`: `f` is a flat function of level `m` near `z` (holomorphic, the second derivatives given by the system, `f` homogeneous of degree `κ = (mh + 2)/2`). `Z3Flat.IsSector cs z S`: `S` is a component of the set of the points `x`
of a ball round `z` with `Re(e b(x)) ≠ 0` for all roots `b` with `b(z) = 0`, `|e| = 1`, where the ball is so small that it meets no other mirror. `Z3Flat.IsRl cs χ m R`: `R e` is the set of the real flat germs at the regular point `e`: `R` is stable under continuation and under
`W`, and at the points of the chamber (of the tube over it) `R` is the real span of `u_j p_j`, `u_j = i^m` on the colour `true` and `1` on the colour `false`, `p_j` the edge basis (`p_j(ω_i) = δ_ij`, a positive multiple of the `p_j` of Lemma 3.2). The first part of
`sig_closed_stable` says that there is exactly one such `R`, so that `Z3Flat.Sig cs χ m R` is the set of Definition 3.3. A positive factor of `p_j` does not matter for a real span. No theorem of a paper is a hypothesis. The proof is uniform in `W`.

Reader verdicts:

- `MilnorFibres.RealLocus.sig_closed_stable`: STRONGER than the printed statement 3.4: Closed, W-stable, stable under positive scaling, for m >= 1 (print: m >= 2); the real form is also shown to exist and to be unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 3.5

Printed text:

> Let $W$ be a finite irreducible reflection group of rank $n\ge1$ with a two-colouring, and let $m\ge1$. There is a homeomorphism $\Psi\colon\VC\to\VC$ with the following properties.
> \begin{enumerate}
> \item $\Psi(0)=0$, $\Psi(C)=C$, and $\Psi$ commutes with $W$, with complex conjugation and with multiplication by $\zeta=e^{\pi\ii/D}$. For $r>0$ we have $\Psi(r^\kappa z)=r\Psi(z)$.
> \item For each facet $A$ the set $\Psi(C_1(A)^\circ)$ consists of regular points, and near it there is a basis $u_a$, $a\in A$, of the real flat functions with
> \[
> u_a\Bigl(\Psi\bigl(\textstyle\sum_{a'\in A}\psi_{a'}\rho_1(a')\bigr)\Bigr)=\psi_a .
> \]
> \item If a regular point $x$ has the property that all real flat functions are real at $x$, then $x\in\Psi(C_1)$.
> \end{enumerate}

Status: proved. Lean: `K1.Z3Per.thm_period` for every `m ≥ 1`; `Z3Per.thm_period`, `MPO.period`, `MilnorFibres.PeriodExistence.period_map` for `m ≥ 2`.

`K1.Z3Per.thm_period` (`ShortProofs/PeriodAllLevels.lean`) is the printed statement. It has the text of `Z3Per.thm_period` with `1 ≤ m` in the place of `2 ≤ m`, so the explanations below hold for it too. Its proof follows Appendix A for odd `m`; the files of `Library/MilnorLevelOne/` have the steps. For even `m` it takes the flat coordinates from the map of Section 6, and the print has one proof for all `m`.

```lean
theorem thm_period (hM : IsIrreducible M) (χ : Bicolouring cs) (hm2 : 1 ≤ m) :
    ∃ st : B → B, (∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i)) ∧
    ∃ (R : Reg cs → Set ((B → ℂ) → ℂ)) (Ψ : VC cs ≃ₜ VC cs), IsRl cs χ m R ∧ IsPR cs χ st m R Ψ.symm ∧
      (Ψ (toVC cs 0) = toVC cs 0 ∧ Ψ '' Ch cs = Ch cs ∧ (∀ (w : W) z, Ψ (w • z) = w • Ψ z) ∧ (∀ z, Ψ (cj cs z) = cj cs (Ψ z)) ∧
        (∀ z, Ψ (zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) z) = zc cs (Real.pi / ((m : ℝ) * χ.order + 2)) (Ψ z)) ∧
        ∀ r : ℝ, 0 < r → ∀ z, Ψ ((r ^ (((m : ℝ) * χ.order + 2) / 2)) • z) = r • Ψ z) ∧
      (∀ A : Finset Cl, (A : Set Cl) ∈ Fcs χ st m → (∀ z ∈ C1o cs χ m A, Ψ z ∈ Reg cs) ∧
        ∃ (a : B ≃ A) (O : Set (B → ℂ)) (u : (B → ℂ) → B → ℂ), IsOpen O ∧ (∀ z ∈ C1o cs χ m A, vc cs (Ψ z) ∈ O) ∧ (∀ z ∈ O, ∃ e : Reg cs, vc cs e.1 = z) ∧
          (∀ e : Reg cs, vc cs e.1 ∈ O → IsFramem cs χ m u e ∧ (∀ i, (fun z => u z i) ∈ R e) ∧ ∀ f ∈ R e, ∃ c : B → ℝ, ∀ᶠ z in 𝓝 (vc cs e.1), f z = ∑ i, (c i : ℂ) * u z i) ∧
          ∀ ψ : Cl → ℝ, (∀ a ∈ A, 0 < ψ a) → ∀ i, u (vc cs (Ψ (toVC cs (∑ a ∈ A, ψ a • rv χ m false a)))) i = ψ (a i).1) ∧
      ∀ e : Reg cs, (∀ f ∈ R e, (f (vc cs e.1)).im = 0) → e.1 ∈ Ψ '' SETCMP.Cone1 cs χ st m
```

- Reader: `K1.Z3Per.thm_period` STRONGER than the print: each printed clause is there with the same meaning; the real structure `R` with its defining properties and the property `IsPR` are more than the print. The Lean statement was read without its proof and compared with the printed text.

The Lean statement for `m ≥ 2`, and every difference that a reading found. This part and its verdicts compare with the form of the statement that has `m ≥ 2` in the place of `m ≥ 1`; no reader compared these theorems with the printed form.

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

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.period_map`: SAME as the printed statement 3.5: All clauses of (1), (2), (3) for one homeomorphism, m >= 2, any irreducible W and two-colouring. (3) is printed in one direction only, as in Lean. Extra: the same map has IsHolForm and IsPR. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text with `m ≥ 2`:

- `Z3Per.thm_period`: SAME as the printed statement 3.5: all of (1), (2) and (3) for one homeomorphism. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MPO.period`: WEAKER than the printed statement 3.5: a homeomorphism with the symmetries and the flat coordinates exists. Missing: Psi(r^kappa z) = r Psi(z), that the flat bases consist of real flat functions, and part (3). `Z3Per.thm_period` and `MilnorFibres.PeriodExistence.period_map` have all of it. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.


## Definition 3.6

Printed text:

> The \emph{period cone} is $\Kper=\Psi(C_1)\setminus\{0\}$.

Status: definition. Lean: `MilnorFibres.PeriodCone.period_cone` for `m ≥ 2`; for every `m ≥ 1`: `LV1.MilnorFibres.PeriodCone.period_cone`. The definition itself has no condition on `m`.

The Lean statement, and every difference that a reading found:

`period_cone` is for each finite irreducible `W`, `m ≥ 2`, and each pair `(R, Φ')` with `IsPR cs χ st m R Φ'`; `Ψ` is the inverse of `Φ'`. By `Z3Per.thm_period` such a pair exists, and it is the pair of Theorem 3.5; so the statement is for the `Ψ` of Theorem 3.5, and `R` is the real structure there. The
first line of the conclusion identifies `SETCMP.KC` with the set `K` of Definition 3.6, in the coordinates of `V_ℂ` at the simple roots. Closed in `V_ℂ \ {0}`: the preimage in the subtype of the points not `0` is closed. `GG cs D` is `W × μ_D`, `rootsOfUnity D`, and `(w, z)` acts on `V_ℂ` as `z w`. `VT χ m`
are the vertices, `rc` the vectors `ρ_1(v)`; the action of `G` on the vertices is fixed by the clause `ρ_1(g v) = g ρ_1(v)`, as `ρ_1` is injective; so `exp(2πi/D)` acts as the `R` of the paper by the law `ζ² ρ_1(v) = ρ_1(R v)` of Theorem 2.1. `HXP3T95HT.R (Kx χ m)` is the realisation `|Δ|`, `KK` is `K` with its
`G`-action, `GEquiv` is `G`-homotopy equivalence, `Ray (KK ..)` is the quotient `K/ℝ_{>0}` with the quotient topology. No theorem of a paper is a hypothesis. The proof is uniform in `W`. No difference from the paper.

Reader verdicts:

- `MilnorFibres.PeriodCone.period_cone`: SAME as the printed statement 3.6: Item 1: the set used is Psi(C_1) without 0. The maps are a hypothesis here, and `thm_period` gives them. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
No separate reader has read `LV1.MilnorFibres.PeriodCone.period_cone`; see the entry of Proposition 3.7.


## Proposition 3.7

Printed text:

> \begin{enumerate}
> \item $\Kper$ is closed in $\VC\setminus\{0\}$ and stable under $G$ and under scaling by positive numbers.
> \item Let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as the rotation $R$. Then $|\CPF^{(m)}(W)|$ and $\Kper$ are $G$-homotopy equivalent, and $\Kper/\R_{>0}$ is $G$-homeomorphic to $|\CPF^{(m)}(W)|$.
> \item $\Kper\subset\Sig(W)$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.PeriodCone.period_cone`. For every `m ≥ 1`: `LV1.MilnorFibres.PeriodCone.period_cone`.

The Lean statement, and every difference that a reading found:

`period_cone` is for each finite irreducible `W`, `m ≥ 2`, and each pair `(R, Φ')` with `IsPR cs χ st m R Φ'`; `Ψ` is the inverse of `Φ'`. By `Z3Per.thm_period` such a pair exists, and it is the pair of Theorem 3.5; so the statement is for the `Ψ` of Theorem 3.5, and `R` is the real structure there. The
first line of the conclusion identifies `SETCMP.KC` with the set `K` of Definition 3.6, in the coordinates of `V_ℂ` at the simple roots. Closed in `V_ℂ \ {0}`: the preimage in the subtype of the points not `0` is closed. `GG cs D` is `W × μ_D`, `rootsOfUnity D`, and `(w, z)` acts on `V_ℂ` as `z w`. `VT χ m`
are the vertices, `rc` the vectors `ρ_1(v)`; the action of `G` on the vertices is fixed by the clause `ρ_1(g v) = g ρ_1(v)`, as `ρ_1` is injective; so `exp(2πi/D)` acts as the `R` of the paper by the law `ζ² ρ_1(v) = ρ_1(R v)` of Theorem 2.1. `HXP3T95HT.R (Kx χ m)` is the realisation `|Δ|`, `KK` is `K` with its
`G`-action, `GEquiv` is `G`-homotopy equivalence, `Ray (KK ..)` is the quotient `K/ℝ_{>0}` with the quotient topology. No theorem of a paper is a hypothesis. The proof is uniform in `W`. No difference from the paper.

Reader verdicts:

- `MilnorFibres.PeriodCone.period_cone`: SAME as the printed statement 3.7: Items 2 to 4 are parts (1), (2), (3): the print also claims only the inclusion of K in Sigma. The maps are a hypothesis here, and `thm_period` gives them. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Part (3) for every `m ≥ 1`: `K1.LevelOneForms.cone_sig` (`ShortProofs/LevelOneTypes.lean`).

```lean
theorem cone_sig {R : Reg cs → Set ((B → ℂ) → ℂ)} {Φ' : VC cs ≃ₜ VC cs} (hP : IsPR cs χ st m R Φ') :
    _root_.SETCMP.KC cs χ st m Φ' ⊆ Sig cs χ m R
```

It holds for each pair of a real structure `R` and an inverse period map `Φ'` with the property `IsPR`; `K1.Z3Per.thm_period` gives such a pair for every `m ≥ 1`. `SETCMP.KC` is the set of the points of `Ψ(C_1)` other than `0`, and `Sig` is the set of Definition 3.3.

- Reader: `K1.LevelOneForms.cone_sig` SAME as part (3). The Lean statement was read without its proof and compared with the printed text.

For every `m ≥ 1`: `LV1.MilnorFibres.PeriodCone.period_cone` (`ShortProofs/AllLevelsCriterion.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

No separate reader has read `LV1.MilnorFibres.PeriodCone.period_cone`.


## Theorem 4.1

Printed text:

> Let $m\ge1$, and suppose that there is a homogeneous $W$-invariant polynomial $P_0$ on $\VC$ of degree $D$ with $\Re P_0(x)>0$ for all $x\in\Kper$, and that a good form exists. Then
> \begin{enumerate}
> \item there is a good form $P$ with $\Re P>0$ on $\Kper$, and for each such $P$ the map $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$;
> \item for each good form $Q$ and each of the two signs $\pm$, the complex $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R^{\pm1}$, is $G$-homotopy equivalent to $\{Q=1\}$;
> \item for each $P$ as in (1) the set $A_P=\{P(x)^{-1/D}x:x\in\Kper\}$ is closed in $\{P=1\}$, and it is a strong deformation retract of $\{P=1\}$ by a homotopy that commutes with $G$;
> \item for each good form $Q$ and each of the two signs $\pm$, the fibre $\{Q=1\}$ contains a closed $G$-stable subset that is $G$-homeomorphic to $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R^{\pm1}$, and that is a strong deformation retract of $\{Q=1\}$ by a homotopy that commutes with $G$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.CriterionPrinted.criterion_printed`, `MilnorFibres.CriterionPrinted.criterion_all`. For every `m ≥ 1`: `LV1.MilnorFibres.CriterionPrinted.criterion_printed`, `LV1.MilnorFibres.CriterionPrinted.criterion_all`.

`criterion_printed` is the printed theorem for `m ≥ 2`; the `LV1` theorem of the same name has every `m ≥ 1`. For each finite irreducible `W`, each two-colouring and each `m ≥ 2` it says that the involution `st` with `w_h(α_i) = -α_st(i)` exists and is unique, that a period map `Ψ` with the properties of Theorem 3.5 exists (`IsPeriodMap`), and for each such `Ψ`: its cone is `Ψ(C_1)` without `0` (Definition 3.6), and the two printed hypotheses, a form `P_0` and a good form, give (1) to (4) (`Parts`). `IsPeriodMap` has the clauses (1) to (3) of Theorem 3.5 and two properties of the map from the appendix (`IsHolForm`, `IsPR`); the theorem proves that a map with all of them exists. `criterion_all` is the same without the hypothesis that a good form exists, by Theorem 5.1. No cited theorem.

The proof uses `MilnorFibres.Criterion.criterion_new`, an earlier theorem that has the four conclusions for a given homeomorphism. Its statement:

`KC cs χ st m Φ'` is the period cone of any map `Φ'` with the properties `IsHolForm` of the period theorem (one exists: `MPO.period`). `D = m h + 2`, `G = W × μ_D`. `IsRot χ m s a`: `W` acts as on `Δ` and `e^{2πi/D}` acts as the library
rotation or its inverse; both signs are covered. `CpfEquiv`: `G`-homotopy equivalence of `|Δ|` with the fibre. `IsSDR G A σ`: a homotopy through `G`-maps from the identity to `σ` that fixes `A` at all times; with `σ(y) ∈ A` this is a strong
deformation retraction. `CpfCore`: a closed embedding of `|Δ|` through a `G`-map whose image is such a retract. Clauses (1)-(4) are the printed ones. No theorem is cited.

DIFFERENCES TO THE PRINTED PROOF. The formula for negative `β` comes from the next rotation arc (`rt_two`), not from the conjugation. The ray space is `|Δ|` itself through the map `j` of `jmap`.

In `criterion_new` the homeomorphism `Φ'` with the properties `IsHolForm` is a hypothesis. The paper takes the period cone from Theorem 3.5, and `IsHolForm` has a condition on flat charts that says more than Theorem 3.5 prints. The involution `st` with `w_h(α_i) = -α_st(i)` is also given; this is a standard fact.

Reader verdicts:

- `MilnorFibres.Criterion.criterion_new`: WEAKER, Theorem 4.1: All four conclusions are there, but a homeomorphism with `IsHolForm` is a hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.CriterionPrinted.criterion_printed`: SAME, Theorem 4.1: Parts (1) to (4) with the two printed hypotheses (a positive P_0, a good form exists), both signs, for every map with the properties of Theorem 3.5; it also states that such a map exists. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.CriterionPrinted.criterion_all`: STRONGER, Theorem 4.1 with Theorem 5.1: The same four parts for each period map, without the hypothesis that a good form exists. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every `m ≥ 1`: `LV1.MilnorFibres.CriterionPrinted.criterion_printed`, `LV1.MilnorFibres.CriterionPrinted.criterion_all` (`ShortProofs/AllLevelsCriterion.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

No separate reader has read `LV1.MilnorFibres.CriterionPrinted.criterion_printed`, `LV1.MilnorFibres.CriterionPrinted.criterion_all`.


## Section 4.1: the relations (4.1) and (4.2)

Printed text:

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

Status: proved. Lean, for every `m ≥ 1`: `MilnorFibres.RotationAllLevels.arc_all`, `MilnorFibres.RotationAllLevels.circ_all`, `MilnorFibres.RotationAllLevels.separation_all`, `MilnorFibres.RotationAllLevels.first_part_all`, `MilnorFibres.RotationArcs.arc`, `MilnorFibres.TwoTermAllLevels.two_term_all`, `MilnorFibres.TwoTermAllLevels.stable_all`. Lean, for `m ≥ 2` (`rot_split` for every `m`): `MILROT.arc`, `MILROT.circ`, `CONESEP.separation`, `CONESEP.fp_rot`, `CONESEP.rot_split`, `CONESEP.two_term`.

The Lean statement, and every difference that a reading found:

`MILROT.arc` is (4.1), read through the inverse of `Ψ`; `MILROT.circ` is (4.2). `CONESEP.separation` is the relation for `C_1` without `0`: `C1 cs chi st m` is the set of the points of `C^B` that belong to the union of the cones spanned by the `rho_1(a)`, `a` in a facet of the complex of level `m`; `D = m * chi.order + 2`, where `chi.order` is the Coxeter number. For an irreducible finite Coxeter system with a bicolouring and `m >= 2`:
* `separation`: if `x` and `u x` are in `C1`, `x` is not `0` and `|u| = 1`, then `u ^ D = 1`;
* `fp_rot`: for `x` in `C1` and `0 <= beta <= pi/D` the first part `fp` of `e^{i beta} x` is `(sin(pi/D - beta)/sin(pi/D)) x`.

DIFFERENCES. The cone `C1` contains `0`, so `x` is assumed to be not `0`. `st` is the permutation of the simple roots that the longest element gives, as in the other files on the fan.

`CONESEP.fp_rot` is a step of the proof: the first part of `e^{iβ}z` is `(sin(π/D - β)/sin(π/D)) z`.

For every `m ≥ 1`, in `ShortProofs/RotationAllLevels.lean`: `arc_all` is (4.1), read through `Ψ⁻¹` at a point of the period cone; `circ_all` is (4.2); `separation_all` is the relation for `C_1` without `0`; `first_part_all` is the formula for the first part. They are the four statements above with `1 ≤ m`. In `arc_all` and `circ_all` the period map is any homeomorphism with the properties `IsHolForm`; that one exists for every `m ≥ 1` is Theorem 3.5 (`K1.Z3Per.thm_period`), and these two theorems do not state it. The two-term formula with the signs of its coefficients, and that the point is in the cone of the pair `(A,A)`, are clauses of `MilnorFibres.RotationArcs.arc` for every `m ≥ 1`; see the entry of Remark 9.3.

In `ShortProofs/TwoTermAllLevels.lean`, for every `m ≥ 1`: `two_term_all` has the conclusions of `CONESEP.two_term`, word for word, with `1 ≤ m` in the place of `2 ≤ m`: the two-term formula with both signs, the first part, that `e^{iβ}z` is not in `C_1` for `z ≠ 0`, and `u z ∈ C_1` for each `u` with `u^D = 1`. `stable_all`: for `u^D = 1` the point `u z` is in `C_1` if and only if `z` is; this is the printed "`C_1` is stable under `μ_D`".

Reader verdicts:

- `MILROT.arc`: SAME, (4.1): The printed equation read through the inverse of Psi, for 0 <= t <= pi/2; the omitted point z = 0 is trivial. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MILROT.circ`: SAME, (4.2): x and ux in the period cone with |u| = 1 give u^D = 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONESEP.separation`: SAME, Section 4.1, the text after (4.2), the relation for the cone C_1 without 0: x and ux in C_1, x not 0, |u|=1 give u^D=1, for all m >= 2 and both colourings; the index map i -> i* is given by its defining property. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONESEP.fp_rot`: WEAKER, Section 4.1, the text after (4.2): Missing: the two-term formula for e^{i beta} z itself, and that both coefficients are at least 0. Given in full: for z in C_1 and 0 <= beta <= pi/D the first part of e^{i beta} z is sin(pi/D-beta)/sin(pi/D) z. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONESEP.rot_split`: SAME, Section 4.1, the two-term formula: e^(i beta) z = a z + b zeta z with a = sin(pi/D-beta)/sin(pi/D) and b = sin(beta)/sin(pi/D), for all beta. That a >= 0 and b > 0 for 0 < beta <= pi/D is not a clause, and a second reading says WEAKER for this reason; `CONESEP.two_term` has it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONESEP.two_term`: SAME, Section 4.1, the two-term formula on C_1: The formula, a >= 0 and b > 0, the second part is not 0, e^(i beta) z is not in C_1, and C_1 is stable under mu_D; all m >= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RotationAllLevels.arc_all`: FAITHFUL ON A SMALLER SCOPE, (4.1), every `m ≥ 1`: the period map is a hypothesis; the point `z = 0`, where the relation is trivial, is not covered; the sentence before (4.1) on the cone of the pair `(A,A)` is not in it. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.
- `MilnorFibres.RotationAllLevels.circ_all`: FAITHFUL ON A SMALLER SCOPE, (4.2), every `m ≥ 1`: the period map is a hypothesis. Not in it: that a complex line which meets the cone meets it in exactly `D` rays. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.
- `MilnorFibres.RotationAllLevels.separation_all`: FAITHFUL, the relation (4.2) for `C_1` without `0`, every `m ≥ 1`; no period map occurs. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.
- `MilnorFibres.RotationAllLevels.first_part_all`: FAITHFUL ON A SMALLER SCOPE: only the first part of the rotated point, for `0 ≤ β ≤ π/D`; the two-term formula and its signs are not in it. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.

Reading for the release `milnor-fibres-v1.3`, by a separate AI reader, among altered and reworded statements (`AuditExtra/readers/release-1.3`):

- `MilnorFibres.TwoTermAllLevels.two_term_all`: MATCH, Section 4.1: the two-term formula with its signs and its consequences, for every `m ≥ 1`. It says more: `β = 0` is included in the formula. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.TwoTermAllLevels.stable_all`: MATCH, Section 4.1: `C_1` is stable under `μ_D`, for every `m ≥ 1`. The reader had the printed passage, the Lean statement and its definitions, and not the proof.


## Lemma 4.2

Printed text:

> There is a continuous $G$-map $\varrho\colon\VC\to\Kper\cup\{0\}$ that is the identity on $\Kper\cup\{0\}$ and is $0$ exactly on $\zeta\Kper\cup\{0\}$.

Status: proved. Lean: `MilnorFibres.GoodForms.retract`. For every `m ≥ 1`: `LV1.MilnorFibres.GoodForms.retract`.

The Lean statement, and every difference that a reading found:

`insert 0 K` is `K ∪ {0}`; `exp(iπ/(mh+2))` is `ζ`. All four properties are listed: `ϱ` is a continuous `G`-map, has values in `K ∪ {0}`, is the identity there, and `ϱ(z) = 0` exactly for `z` in `ζ K ∪ {0}`. `m ≥ 2`; the paper has `m ≥ 1`. No other
difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.retract`: SAME as the printed statement 4.2: G-equivariant retraction to K and 0, zero exactly on zeta K and 0. The map Psi is a hypothesis, and `thm_period` gives it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every `m ≥ 1`: `LV1.MilnorFibres.GoodForms.retract` (`ShortProofs/AllLevelsCriterion.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

No separate reader has read `LV1.MilnorFibres.GoodForms.retract`.


## Lemma 4.3

Printed text:

> Let $X$ and $Y$ be homotopy equivalent to wedges of $N$ spheres of the same dimension $k\ge0$, and let $f\colon X\to Y$ and $r\colon Y\to X$ be maps with $rf\simeq\id_X$. Then $f$ is a homotopy equivalence.

Status: proved. Lean: `MilnorFibres.GoodForms.hopf`.

The Lean statement, and every difference that a reading found:

The conclusion says that `f` is the map of a homotopy equivalence. Hopfian free groups and Whitehead's theorem are proved in the library, not cited. No difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.hopf`: SAME as the printed statement 4.3: Same hypotheses, all k >= 0; the map f is a homotopy equivalence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 4.4

Printed text:

> Let $P_0$ be a homogeneous $W$-invariant polynomial of degree $D$ and $Q$ a good form. For all but finitely many $t\in\C$ the form $P_0+tQ$ is good. If $\Re P_0>0$ on $\Kper$, then $\Re(P_0+tQ)>0$ on $\Kper$ for all sufficiently small $t$.

Status: proved. Lean: `MilnorFibres.GoodForms.near_all` for the first sentence; for the second sentence `MilnorFibres.NearPosAllLevels.near_pos_all` (every `m ≥ 1`) and `MilnorFibres.GoodForms.near_pos` (`m ≥ 2`).

The Lean statement, and every difference that a reading found:

`P_0` needs no condition on its critical points. `near_pos` is for each `Φ'` with the properties `IsHolForm` of the period map; `period_ex` says that one exists. `near_pos` has `m ≥ 2`. `near_pos_all` is the same statement for every `m ≥ 1`, as in the paper; for `m = 1` the map exists by `K1.Z3Per.thm_period`. In both, `P_0` need not be invariant under `W`, and `t` is a complex number. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.GoodForms.near_all`: STRONGER than the printed statement 4.4: First statement: P_0 + tQ is good for all but finitely many t; also for reducible W and any degree that is not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GoodForms.near_pos`: SAME as the printed statement 4.4: Second statement: one bound for |t| that holds on all of K, as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.NearPosAllLevels.near_pos_all`: FAITHFUL ON A SMALLER SCOPE, the second sentence, every `m ≥ 1`: the cone is that of any homeomorphism with the properties `IsHolForm`; that such a map exists is a hypothesis here and is not in the statement. One bound for `|t|` holds for all points of the cone. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.


## Theorem 5.1

Printed text:

> For every finite irreducible reflection group $W$ and every $m\ge1$ there is a good form of degree $mh+2$. It can be chosen with real coefficients.

Status: proved. Lean: `MilnorFibres.Existence.exists_good`.

The Lean statement, and every difference that a reading found:

5.1 (`exists_good`): `h` is `χ.order`, the order of the product of the two colour classes of a two-colouring, as in the paper; `IsGood` is Definition 2.4; `Q` is the form with real coefficients. The step to real coefficients is not that of the paper (which takes the real or the imaginary part of `f`); the statement is the same.
5.2 (`singular_polynomials`): `ρ` is a faithful irreducible representation of a finite group by real orthogonal `n × n` matrices that is generated by reflections (`ReflRep`); so this is a finite irreducible reflection group in orthonormal real coordinates. The number `h` is given by `h n = 2 · (number of the reflections)`. `Singular c q` says that
all Dunkl operators with the constant parameter `c` annihilate `q`: for each direction `u` and each point `x` off the mirrors `∂_u q(x) = c Σ_b (⟨b,u⟩/⟨b,x⟩)(q(x) - q(s_b x))`, with one root for each mirror; the quotients do not depend on the length of the roots. The theorem holds also for `n = 1` and `m = 0`. It is proved here and it is not a hypothesis.
No other difference from the paper.

Reader verdicts:

- `MilnorFibres.Existence.exists_good`: SAME as the printed statement 5.1: A good form of degree mh+2 with real coefficients for each m >= 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 5.2

Printed text:

> Let $n\ge2$ and $m\ge1$. There is a nonconstant $W$-invariant polynomial $f$ on $\VC$ all of whose first partial derivatives in orthonormal real coordinates are singular for $c=(mh+1)/h$.

Status: proved. Lean: `MilnorFibres.Existence.singular_polynomials`.

The Lean statement, and every difference that a reading found:

5.1 (`exists_good`): `h` is `χ.order`, the order of the product of the two colour classes of a two-colouring, as in the paper; `IsGood` is Definition 2.4; `Q` is the form with real coefficients. The step to real coefficients is not that of the paper (which takes the real or the imaginary part of `f`); the statement is the same.
5.2 (`singular_polynomials`): `ρ` is a faithful irreducible representation of a finite group by real orthogonal `n × n` matrices that is generated by reflections (`ReflRep`); so this is a finite irreducible reflection group in orthonormal real coordinates. The number `h` is given by `h n = 2 · (number of the reflections)`. `Singular c q` says that
all Dunkl operators with the constant parameter `c` annihilate `q`: for each direction `u` and each point `x` off the mirrors `∂_u q(x) = c Σ_b (⟨b,u⟩/⟨b,x⟩)(q(x) - q(s_b x))`, with one root for each mirror; the quotients do not depend on the length of the roots. The theorem holds also for `n = 1` and `m = 0`. It is proved here and it is not a hypothesis.
No other difference from the paper.

Reader verdicts:

- `MilnorFibres.Existence.singular_polynomials`: STRONGER than the printed statement 5.2: Non-constant invariant f, all partial derivatives singular for c = (mh+1)/h; also for n = 1 and m = 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Example 5.3

Printed text:

> (1) For $W=\mathfrak S_N$ acting on the vectors with sum $0$, take the coefficient of $T^{mN+2}$ in $\prod_{i=1}^N(1-x_iT)^{(mN+1)/N}$. (2) In the types $B_n$ and $D_n$ the number $D$ is even, and $\sum x_i^D$ is good. (3) In type $I_2(k)$ choose coordinates $u,v$ of $\VC$ such that the reflections are $(u,v)\mapsto(\xi v,\xi^{-1}u)$ with $\xi^k=1$. Then $uv(u^{mk}+v^{mk})$ is good. At a critical point $v((mk+1)u^{mk}+v^{mk})=0$ and $u(u^{mk}+(mk+1)v^{mk})=0$, and this gives $u=v=0$.

Status: proved. Lean: `MilnorFibres.ClassicalForms.classical_forms`.

The Lean statement, and every difference that a reading found:

`IsGoodOn E S D P` says that `P` is a good form of degree `D` on the space `E` for the set `S` of linear maps: `P` is homogeneous of degree `D`, each map of `S` carries `E` to `E` and does not change `P` on `E`, and the differential of the restriction of `P` to `E` vanishes at `x` if and only if `x = 0`. In (1) `E`
is the space of the vectors with sum `0` in `ℂ^N`; in (2) and (3) it is the whole space. In (1), (2) `S` is the whole group; in (3) it is the set of the reflections, which generate the group. The power `(1 - xT)^a` with a rational `a` is the binomial series `Σ_k binom(a, k) (-x)^k T^k` (`bin`); `bin_pow` shows that its
`N`-th power is `(1 - xT)^(mN+1)`. The paper gives no proof of (1) and (2); the proofs are here. The statements are for each `m ≥ 0` in (1), (2) and each `m ≥ 1` in (3), and for each `N`, also `N ≤ 1`, `n ≥ 1` for `B_n`, `n ≥ 2` for `D_n`, `k ≥ 1`; the paper has the ranges of the finite irreducible types. The Coxeter numbers are written as
numbers. No other difference from the paper.

Reader verdicts:

- `MilnorFibres.ClassicalForms.classical_forms`: SAME as the printed statement 5.3: All three examples, with even D in types B and D and the two printed derivatives in type I_2(k); invariance in I_2(k) is stated for the reflections, which generate the group. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 6.1

Printed text:

> Let $m\ge2$ be even, $\kappa=mh/2+1$. There is a $W$-equivariant polynomial map $q\colon\VC\to\VC$, homogeneous of degree $\kappa$ and real on $V$, such that the real flat functions of level $m$ are the functions $\ip a{q(x)}$, $a\in V$. For each root $b$ the polynomial $b^{m+1}$ divides $b\circ q$, and $\det(dq)$ is a nonzero constant times $\prod_bb^m$. Moreover
> \[
> \Kper=\{x\in\VC\setminus\{0\}:q(x)\in V\},\qquad q(x)=0\ \text{ only for }x=0 .
> \]

Status: proved. Lean: `MilnorFibres.EvenMap.qmap_new`.

The Lean statement, and every difference that a reading found:

Notation: coordinates of `V_ℂ` are those in the simple roots, `q = (q_i)`, `pr M u z` is `⟨u, z⟩`; `IsSolm` is a flat germ; "real" is: real on `V` near a real regular point; the product is over the positive roots, one for each mirror; roots have length 1. `K` is the period cone of
the period map `Φ'` that the theorem gives.
WHAT IS USED. Step (a) and step (b) are proved in the file EvenConstruction from Lemma 3.2 with its half turns (3.3), step (f) in the module EvenPeriodCone from the charts of Appendix A.5 and Theorem 3.5, and (c), (d), (e) here. From the library come: Lemma 3.2 and Theorem 3.5 in their proved forms,
the polynomial continuation of the flat functions of an even level, and general lemmas. The passage from complex to real flat functions (`real_solutions`, with `form_onto`, `flat_real`) is proved here. Not in the Lean statement: the sentence of the proof on finite fibres and properness, which the proposition does not state.

Reader verdicts:

- `MilnorFibres.EvenMap.qmap_new`: STRONGER than the printed statement 6.1: all printed clauses, with the period cone equal to the set of the x that are not 0 with q(x) real; it adds the signs of q on the chamber. The reader is a separate AI reader. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 6.2

Printed text:

> Let $m\ge2$ be even, let $q$ be as in Proposition 6.1, and let $P(x)=\ip{q(x)}{q(x)}$.
> \begin{enumerate}
> \item $P$ is a good form with real coefficients, and $P(x)$ is real and positive for $x\in\Kper$.
> \item $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$.
> \item The set $Z=\Kper\cap\{P=1\}=\{x:q(x)\in V,\ |q(x)|=1\}$ is a strong deformation retract of $\{P=1\}$ by a homotopy $h_t$ that commutes with $G$ and with complex conjugation. For $q(x)=a+\ii b$ with $a,b\in V$ the vector $q(h_t(x))$ is a positive multiple of $a+\ii(1-t)b$, and $(h_t)$ is the only continuous homotopy with $h_0=\id$ and this property.
> \end{enumerate}

Status: proved. Lean: `Z2EVEN.even`, `Z3EvPer.even_period`, `MilnorFibres.PeriodExistence.even_exists`.

The Lean statement, and every difference that a reading found:

`Z2EVEN.even` is for each period map `Φ'` (a homeomorphism with the property `EXTENDM.IsHolForm`) and each polynomial map `q` with the properties of Proposition 6.1, with the equation of the period cone by `q` as one of them; `MilnorFibres.EvenMap.qmap_new` gives such a pair. `Z3EvPer.even_period` has the same conclusion for each period map with the clauses of Theorem 3.5 (`Z3Per.IsPR`) and each flat map `q`; there the equation of the cone is proved and not supposed. The roots have length 1 in Lean and length √2 in the paper. So `⟨q, q⟩` of Lean is one half of the printed form for the same `q`. The theorem holds for each such `q`, so also for `q` times √2; this step is by hand.

The proof of `Z3EvPer.even_period` shows that the points with `q(x)` real are in the period cone by the density of the regular points in the cone, and not by the openness of the finite map `q`.

Reader verdicts:

- `Z2EVEN.even`: SAME as the printed statement 6.2: All three parts, with the uniqueness of the homotopy; the map q of Proposition 6.1 and the formula for the period cone enter as hypotheses. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `Z3EvPer.even_period`: SAME as the printed statement 6.2: All three parts, with the uniqueness of the homotopy; the formula for the period cone is not a hypothesis. The map q of Proposition 6.1 enters by its properties. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

One more theorem:

* `even_exists` (6.2), `conj_exists` (6.6), `onezero_exists` (7.3), `special_exists` (7.4), `planestage_exists` (7.6): there is a map `Φ'` with `IsHolForm` (6.2: with `R` and `IsPR`) such that the conclusion of the library theorem holds for it, with the same quantifiers over all other data. In 7.3, 7.4 and 7.6 one map serves for all models `E`, all `f` and all `H`. The models `E` with `IsVC` and the actions `A` with `IsFull` are still hypotheses there. Their existence is in the library lemmas `model_ex` and `exists_act`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.even_exists`: SAME as the printed statement 6.2: (1), (2), (3) with uniqueness of the homotopy, equivariance under G and conjugation, and Z = {q real, |q| = 1}. The map has IsPR, so its cone is tied to the real form; q exists and the result holds for each such q. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 6.3

Printed text:

> For each subgroup $H\le G$ the homotopy $h_t$ preserves $\{P=1\}\cap E_H$. For even $m$ we did not use the homology of the fixed complexes in (3). [...]

Status: proved. Lean: `MilnorFibres.EvenLevels.retraction_fixed`.

The Lean statement, and every difference that a reading found:

The theorem is the first sentence. The second sentence is about the method and states nothing.

* `V_ℂ = B → ℂ` in the coordinates of the simple roots; the invariant form has the value `1` at a simple root, and it has the value `2` in the text. So `EVMIL.sqQ M q` is `⟨q, q⟩ / 2` of the text. A positive scaling of `q` changes one into the other.
* The hypotheses on `q` in `retraction_fixed` and `rank_one_level_two` are the properties of the map `q` of Proposition 6.1 and the description of the period cone by `q` of the same proposition. `Φ'` is a period map, and `SETCMP.KC` is its cone.
* In `retraction_fixed` the homotopy is any continuous `h` with `h(0, x) = x` that moves each point as Theorem 6.2 says (`Z2EVEN.IsRay`). The theorem gives such an `h`.

Reader verdicts:

- `MilnorFibres.EvenLevels.retraction_fixed`: SAME as the printed Remark 6.3: first sentence, for each subgroup H of G, with q and h given as in 6.1 and 6.2(3); the second sentence is about the method. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 6.4

Printed text:

> Let $m=2k$ with $k\ge1$, so that $\kappa=kh+1$. By Proposition 6.1 the map $q$ is $W$-equivariant and homogeneous of degree $kh+1$, and $q(x)=0$ only for $x=0$. So $q$ is a system of degree $kh+1$ in the sense of [the paper on the Strong Parking Conjecture], and its fixed points are related to the noncrossing parking functions. Let $c$ be a Coxeter element, and let $\mathrm{Park}_c(k)$ be the set of the $k$-noncrossing parking functions of Rhoades, with its actions of $W$ and of a cyclic group of order $kh$. By [the paper on the Strong Parking Conjecture, Theorem 1.2(2)] there is an equivariant surjective map from $\mathrm{Park}_c(k)$ to the finite set $\{x\in\VC:q(x)=x\}$, where the generator of the cyclic group acts on this set as $e^{2\pi\ii/(kh)}$. The number of the elements over a point is its multiplicity as a solution of $q(x)=x$. So there is an equivariant bijection if and only if all solutions are simple. The two theorems of [the paper on the Strong Parking Conjecture] that we use differ in this point: Theorem 1.2(2) of that paper holds for every system and gives only a surjective map, while Theorem 1.1(2) of that paper assumes that all fixed points are simple and gives a bijection. For $q$ all solutions are simple, for all $W$ and $k$, by Theorem 6.8 below. For the gradient of a good form the corresponding statement can fail (Remark 2.7). So the proof that the solutions are simple has to use more than the equivariance and the degree of $q$. It uses that $dq$ is singular only on the mirrors and that $q$ maps each mirror to itself.
>
> Thus one map $q$ is related to both kinds of parking functions: to the noncrossing ones by the equation $q(x)=x$, and to the complex $\CPF^{(2k)}(W)$ by the conditions $q(x)\in V$ and $\ip{q(x)}{q(x)}=1$ (Theorem 6.2). The two sets are different, and so are the cyclic groups that act on them: their orders are $kh$ and $D=2(kh+1)$.

Status: proved. Lean: `QLINK.unitProof_QLINK`, `QLINK.iso_iff_reduced`, `MilnorFibres.EvenLevels.two_sets`, `MilnorFibres.PeriodicPoints.periodic_points`, `MilnorFibres.ParkingRemark.gradient_can_fail`, `MilnorFibres.ParkingRemark.mirrors_and_complex`.

The Lean statement, and every difference that a reading found:

`QLINK.unitProof_QLINK`, part (A): in orthonormal coordinates `q` is a system of degree `kh + 1`; there is an equivariant surjective map from the `k`-noncrossing parking functions to the solutions of `q(x) = x`, with as many elements over a point as its multiplicity; there is an equivariant bijection exactly if all solutions are simple, and this holds in three small cases. Part (B): `⟨q, q⟩` is a good form, and the points of `{P = 1}` with `q(x)` real are an equivariant strong deformation retract. `QLINK.iso_iff_reduced` is the equivalence for each system. `MilnorFibres.EvenLevels.two_sets` is the last part of the remark: the two sets are different, and so are the orders of the cyclic groups. In Lean `k = j + 1`. The results of the paper on the Strong Parking Conjecture that the remark cites are proved in `Library/`; none is a hypothesis. The small cases that `unitProof_QLINK` names are not in the present text, which has all $W$ and $k$.

* `V_ℂ = B → ℂ` in the coordinates of the simple roots; the invariant form has the value `1` at a simple root, and it has the value `2` in the text. So `EVMIL.sqQ M q` is `⟨q, q⟩ / 2` of the text. A positive scaling of `q` changes one into the other.
* `two_sets` needs only that `q` is homogeneous of degree `kh + 1`. The other sentences of Remark 6.4 are in `QLINK.unitProof_QLINK` and `QLINK.iso_iff_reduced`.

`PeriodicPoints.periodic_points` is Theorem 6.8. For `r = 1` it says that all solutions of `q(x) = x` are simple, for each `W` and `k`, and that the equivariant bijection exists. It is for the maps `q` with the sign of the construction; `PeriodicPoints.periodic_points_printed` (Theorem 6.8) is for each `q` of Proposition 6.1. This is the sentence "For $q$ all solutions are simple, for all $W$ and $k$, by Theorem 6.8 below".

`ParkingRemark.gradient_can_fail`: the witness for "can fail". `W` is the group of type `B_2` of the signed permutations of the plane, `h = 4`, `k = 2`, and the form is `Q` of Remark 2.7. Its gradient is a system of degree `kh + 1 = 9`, not all solutions of `∇Q(x) = x` are simple, and there is no equivariant bijection with the `2`-noncrossing parking functions.
`ParkingRemark.mirrors_and_complex`: for each irreducible `W` and `k = j + 1`, for each map `q` with the properties of Proposition 6.1 (one exists): `dq_x` is invertible exactly off the mirrors, `q` maps each mirror to itself, and Theorem 1.2 holds for `q`, with the homeomorphism of the set `{q(x) ∈ V, ⟨q(x), q(x)⟩ = 1}` with the complex. No cited theorem.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem. The sentences on what the proof has to use and uses are on the proof and state no result.

Reader verdicts:

- `QLINK.unitProof_QLINK`: it contains the sentences of the remark on the system, the surjective map, the count, the bijection and the small cases. The Lean statement was read alone, and later it was compared with the present printed text; at this comparison the reader knew the print.
- `QLINK.iso_iff_reduced`: the equivalence of the remark for each system, read and compared in the same way.
- `MilnorFibres.EvenLevels.two_sets`: SAME as the printed Remark 6.4, last sentences: the two sets differ (by the point 0), they are stable under the roots of unity of order kh and D = 2(kh+1), and kh is not D; the rest of the remark is not in this theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodicPoints.periodic_points`: SAME for the maps `q` with the sign of the construction in the paper, and only for them; see the entry of Theorem 6.8, which has this verdict in full.
- `MilnorFibres.ParkingRemark.gradient_can_fail`: WEAKER than the whole of Remark 6.4; the clause that it names is there without loss. The form is not named in the statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ParkingRemark.mirrors_and_complex`: WEAKER than the whole of Remark 6.4; the clauses that it names are there without loss, for every k = j + 1. Missing in both theorems: the surjective map from Park_c(k) with the multiplicities; that a bijection exists if and only if all solutions are simple; that the solutions are simple for q; that the two sets and the orders kh and D are different. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `QLINK.iso_iff_reduced`: STRONGER than its part of the printed statement 6.4: an equivariant bijection exists if and only if all solutions are simple, for every system of degree kh+1 and not only for q. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodicPoints.periodic_points`: STRONGER than its part of the printed statement 6.4: the case r = 1 is the sentence "For q all solutions are simple, for all W and k"; the other iterates are there also. It is for q with the sign of the construction in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenLevels.two_sets`: STRONGER than its part of the printed statement 6.4: the two sets are different and have the actions of the roots of unity of the orders kh and 2(kh+1), for every homogeneous q of degree kh+1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `QLINK.unitProof_QLINK`: SAME as its part of the printed statement 6.4: q is a system of degree kh+1; the equivariant surjective map from Park_c(k), with the multiplicity as the number of the elements over a point; a bijection if and only if all solutions are simple; the retraction of the fibre onto the points where q is real. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Example 6.5

Printed text:

> Let $n=1$ and $m=2$. Then $h=2$, $D=6$, $q(x)=cx^3$, $P=c^2x^6$ and $\Kper=\{x\ne0:x^3\in\R\}$ for real $c\ne0$. These are six rays, one for each vertex of $\Delta$. There is no such map for $m=1$: the same formula with $q(x)=cx^2$ would give $P=c^2x^4$ and the four rays with $x^2\in\R$. But $x^2$ is invariant under $W$, so $q$ is not equivariant. For $n\ge2$ and odd $m$ the local system of the flat functions has a nontrivial monodromy on $\Vreg$. So for odd $m$ we use another argument in the next section.

Status: proved. Lean: `MilnorFibres.EvenLevels.rank_one_level_two`, `MilnorFibres.EvenLevels.rank_one_level_one`, `MilnorFibres.EvenLevels.monodromy_odd`.

The Lean statement, and every difference that a reading found:

One theorem for each of the three parts: level 2, level 1, and the monodromy at odd levels.

* `V_ℂ = B → ℂ` in the coordinates of the simple roots; the invariant form has the value `1` at a simple root, and it has the value `2` in the text. So `EVMIL.sqQ M q` is `⟨q, q⟩ / 2` of the text. A positive scaling of `q` changes one into the other.
* The hypotheses on `q` in `retraction_fixed` and `rank_one_level_two` are the properties of the map `q` of Proposition 6.1 and the description of the period cone by `q` of the same proposition. `Φ'` is a period map, and `SETCMP.KC` is its cone.
* `rank_one_level_two` gives the bijection of the six vertices with the sixth roots of unity: the period map takes the ray of the vertex `v` to the ray of the root `e v`.
* `rank_one_level_one` has the formula of the text for each real `c ≠ 0`. "Four rays" is: each point of the set is on the ray of exactly one of the four fourth roots of unity.
* `monodromy_odd`: the monodromy is not trivial if there is a flat function on the tube over the chamber that is not the restriction of a one-valued flat function on `V_reg`. `V_reg` is the complement of the mirrors (`EVEN.Rg`). For trivial monodromy
  each flat function on the tube, which is simply connected, has such a continuation. The level `m = 1` is included.

Reader verdicts:

- `MilnorFibres.EvenLevels.rank_one_level_two`: SAME as the printed Example 6.5: h = 2, D = 6, q = c x^3, P = c^2 x^6 with c real and not 0, the period cone x^3 real, six rays, one for each vertex; q, the period map and the description of the cone are the objects of 6.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenLevels.rank_one_level_one`: SAME as the printed Example 6.5: c x^2 gives c^2 x^4 and the four rays with x^2 real; x^2 is W-invariant, and c x^2 is not equivariant. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenLevels.monodromy_odd`: SAME as the printed Example 6.5: for n >= 2 and odd m a flat function on the tube has no single-valued extension to the regular points; the tube is convex, so this is nontrivial monodromy. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 6.6

Printed text:

> Let $m\ge2$, and let $W\times\Dih$ act on $\Delta$ as in Section 2.2.
> \begin{enumerate}
> \item The period cone $\Kper$ is stable under $W\times\Dih$.
> \item If there is a homogeneous $W$-invariant polynomial $P_0$ of degree $D$ with $\Re P_0>0$ on $\Kper$, then there is a good form $P$ with real coefficients and $\Re P>0$ on $\Kper$.
> \item For each good form $P$ with real coefficients and $\Re P>0$ on $\Kper$ there is a $W\times\Dih$-map $|\Delta|\to\{P=1\}$ that is a $W\times\mu_D$-homotopy equivalence.
> \end{enumerate}

Status: proved. Lean: `PLDIH.dihall`, `MilnorFibres.PeriodExistence.conj_exists`, `MilnorFibres.PeriodStages.stages`.

The Lean statement, and every difference that a reading found:

The statement is for each finite irreducible `W`, each `m ≥ 2` and each period map. "Real coefficients" is written as `P(conj z) = conj P(z)`. In (3) the map, its homotopy inverse and both homotopies are written out; the map commutes with `W × Dih`, the inverse and the homotopies commute with `W × μ_D`, as in the text. Both signs of the rotation are covered. The complex is the library model: its vertices are the coloured almost positive roots.

`PeriodStages.stages`: a period homeomorphism as in Theorem 3.5 exists, and for each of them the statement holds for its period cone. The one theorem has the texts of 6.6, 7.3, 7.4 and 7.6, so the period cone is the same one in all four.

Reader verdicts:

- `PLDIH.dihall`: SAME as the printed statement 6.6: All three parts; the equivalence is for W x mu_D and the map is for W x Dih, as printed. Both signs. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

One more theorem:

`conj_exists`: * `even_exists` (6.2), `conj_exists` (6.6), `onezero_exists` (7.3), `special_exists` (7.4), `planestage_exists` (7.6): there is a map `Φ'` with `IsHolForm` (6.2: with `R` and `IsPR`) such that the conclusion of the library theorem holds for it, with the same quantifiers over all other data. In 7.3, 7.4 and 7.6 one map serves for all models `E`, all `f` and all `H`. The models `E` with `IsVC` and the actions `A` with `IsFull` are still hypotheses there. Their existence is in the library lemmas `model_ex` and `exists_act`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.conj_exists`: WEAKER than the printed statement 6.6: All of (1), (2), (3), both signs of the rotation. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5, so KC is not stated to be the printed period cone. The action on the complex is a hypothesis; its existence is not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodStages.stages`: SAME as the printed statement 6.6: All three parts, for the period homeomorphism that this theorem also shows to exist. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Text after Proposition 6.6

Printed text:

> If $m$ is even and $P$ is the form of Theorem 6.2, then it is a homeomorphism onto $Z$ followed by the inclusion, so by Theorem 1.2 it is a $W\times\Dih$-homotopy equivalence. For $n=1$ it is, at every level, a bijection of finite sets.

Status: proved. Lean: `MilnorFibres.RankOneMap.rank_one_map`, `MilnorFibres.RankOneMap.rank_one`, `MilnorFibres.EvenConj.even_conj`.

The Lean statement, and every difference that a reading found:

`n = 1` is `[Subsingleton B]` (`B` is the set of the simple reflections, not empty since `M` is irreducible). `R (Kx χ m)` is the realization of the complex `Δ` with its topology and `hP.Lev` is `{P = 1}` for a good form `P` of degree `mh + 2`, in the terms of the Lean form of Proposition 6.6 (`MilnorFibres.PeriodExistence.conj_exists`).
`rank_one`: both spaces are finite, and each continuous map `f` between them that has a homotopy inverse is bijective. `rank_one_map`: for a form `P` as in 6.6 (good, positive on the period cone, real), the equivariant map of 6.6 exists and is a bijection of finite sets. The clause on even `m` is not in this module (it is `even_exists`). `m ≥ 2`. No cited theorem.

`rank_one_map` and `rank_one` are the last sentence. `even_conj` is the sentence before it: for even `m`, `P = ⟨q, q⟩` and each period homeomorphism, the map of (3) is a homeomorphism onto `Z` followed by the inclusion, and it is a `W × Dih`-homotopy equivalence. `q` is any map with the properties of Proposition 6.1. No cited theorem.

Reader verdicts:

- `MilnorFibres.RankOneMap.rank_one_map`: SAME, Section 6, the text after Proposition 6.6, n = 1: For n = 1, m >= 2 and P real with Re P > 0 on the period cone there is a W x Dih-map |Delta| -> {P=1} that is a bijection of finite sets. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RankOneMap.rank_one`: STRONGER, Section 6, the text after Proposition 6.6, n = 1: Both spaces are finite and every homotopy equivalence between them is bijective, for m >= 1 and each good form. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenConj.even_conj`: SAME, the text after Proposition 6.6, even m: The map of 6.6(3) is a homeomorphism onto Z followed by the inclusion and a W x Dih-homotopy equivalence. The map q (Proposition 6.1) and the dihedral action (2.1) are given data, as in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Remark 6.7

Printed text:

> In Theorem 1.1 we cannot replace $W\times\mu_D$ by $W\times\Dih$ for all good forms with real coefficients. This remains so if we choose another action of conjugation on the complex, the same one for all forms. Indeed, if the complex with one action of $W\times\Dih$ were $W\times\Dih$-homotopy equivalent to two Milnor fibres, then their real level sets would be homotopy equivalent.
>
> Let $m$ be even and $P=\ip qq$ as in Theorem 6.2. Then $-P$ is also a good form with real coefficients. As $P>0$ on $V\setminus\{0\}$, the set $\{-P=1\}\cap V$ is empty and $\{P=1\}\cap V$ is not.
>
> There are also examples for odd $m$. Let $W=\mathfrak S_3$ and $m=3$, so $D=11$. In the coordinates of Example 1.3 let
> \[
> Q_c=z_1z_2(z_1^3+z_2^3)(z_1^6+c\,z_1^3z_2^3+z_2^6),\qquad c\in\R,\ c\ne\pm2 .
> \]
> This is a good form with real coefficients, because its $11$ linear factors are pairwise nonproportional. At $z_1=\overline{z_2}=re^{\ii\theta}$ it has the value $2r^{11}\cos3\theta\,(2\cos6\theta+c)$. So $\{Q_c=1\}\cap V$ consists of disjoint open arcs, one for each sector of $V$ in which $Q_c>0$. There are $3$ of them for $|c|>2$ and $9$ for $|c|<2$.

Status: proved. Lean: `MilnorFibres.ConjugationExamples.real_level_sets`, `MilnorFibres.ConjugationExamples.even_example`, `MilnorFibres.ConjugationExamples.odd_example`, `PLDIH.dihev`.

The Lean statement, and every difference that a reading found:

`real_level_sets` is the general argument, `even_example` the example for even `m`, `odd_example` the example with `𝔖_3` and `m = 3`. The number of arcs is given by a homeomorphism with 3 or 9 disjoint lines. `PLDIH.dihev` is more: for even `m` the set `Z` of Theorem 6.2 is a `W × Dih`-equivariant strong deformation retract and `W × Dih`-homeomorphic to the complex, as the text says after Proposition 6.6, and no continuous map from the complex to `{-P = 1}` carries the action of the conjugation to the conjugation.

* `V_ℂ = B → ℂ` in the coordinates of the simple roots, `V = B → ℝ`. `IsGood cs D P` is a good form of degree `D`, and `hP.Lev` is `{P = 1}`. `EVMIL.sqQ M q` is one half of `⟨q, q⟩` in the normalization of the text.
* `IsLevelAction`: `W` acts as on `V_ℂ`, the rotation `r 1` of the dihedral group with `2D` elements acts as `exp(2πi/D)`, and `sr 0` acts as the complex conjugation. This fixes the action. `level_action` shows that it exists for a form with real
  coefficients; "real coefficients" is `P(conj z) = conj P(z)`.
* `Y` is any topological space with any action of `W × Dih`. So the complex with every action of `W × Dih` is included. `GEquiv` is a homotopy equivalence by equivariant maps with equivariant homotopies.
* In (3) `W` has the Coxeter matrix with two nodes `i ≠ j` and `m_ij = 3`. `z1 i j` and `z2 i j` are the coordinates `z_1, z_2`. That `0` is the only critical point is proved from the partial derivatives; the text says that the `11` linear factors are pairwise not proportional.
* The arcs are given by a homeomorphism of the level set with `Fin 3 × ℝ` or `Fin 9 × ℝ`. "One for each sector of `V` in which `Q_c > 0`" is the homeomorphism `level_angles` of the level set with the set of the angles of positive value.

Reader verdicts:

- `MilnorFibres.ConjugationExamples.real_level_sets`: STRONGER than the printed Remark 6.7: for any space Y with an action of W x Dih, any D and any finite W; the printed sentence has Y = the complex. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ConjugationExamples.even_example`: SAME as the printed Remark 6.7: -P is good and real, P > 0 on V minus 0, one real level set is empty and the other is not; it also gives that no Y is equivalent to both fibres. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ConjugationExamples.odd_example`: SAME as the printed Remark 6.7: D = 11, Q_c good and real for c not 2 or -2, the printed value, 3 and 9 open arcs; "one for each sector of V in which Q_c > 0" is not a separate clause, but it follows at once from the value formula. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLDIH.dihev`: WEAKER than the printed statement 6.7: Even m, P and -P only, with the conjugation S_1. Missing: any other action of conjugation on the complex, and the odd example (S_3, m = 3, 3 and 9 arcs). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 6.8

Printed text:

> Let $r\ge1$ and $l=(\kappa^r-1)/h$.
>
> (1) All fixed points of $q^r$ are simple.
>
> (2) For each Coxeter element $c$ there is a bijection from $\{x\in\VC:q^r(x)=x\}$ to $\mathrm{Park}_c(l)$ that commutes with $W$ and carries the multiplication by $e^{2\pi\ii/(lh)}$ to the generator of the cyclic group of order $lh$.

Status: proved. Lean: `MilnorFibres.PeriodicPoints.periodic_points_printed`, `MilnorFibres.PeriodicPoints.periodic_points`.

The Lean statement, and every difference that a reading found:

`periodic_points_printed`: `IsPrintedMap cs χ k q` is the first sentence of Proposition 6.1 for the level `m = 2k`: `q` is a polynomial map with components of degree `kh + 1`, commutes with `W`, is real on `V` (it commutes with the complex conjugation), and near each regular point the flat functions of level `m` are exactly the linear combinations of its components. No clause fixes the sign or the factor of `q`. The theorem says that there is a `q` such that `q` and `-q` are such maps, and that for each such map the last two statements below hold, word for word. `real_multiple`, in the same file: each such map is a real multiple, not `0`, of the map with `EVEN.IsQ`.

`periodic_points`: `cs` is a Coxeter system of a finite group `W` with irreducible matrix `M`; `χ.order` is the order `h` of the Coxeter element; `k = j + 1`, so `m = 2k` and `kappa = (j+1) h + 1`; `pmap q` is the polynomial map with the components `q i`. `EVEN.IsQ` is the list of the properties of the map of Proposition 6.1, with one clause more (`chm`), which fixes the signs of the coordinates of `q` on the chamber. The theorem says:
* there is such a map `q` with homogeneous components of degree `kappa`;
* for each such `q` and each `r >= 1`, each `z` with `q^r(z) = z` and each `v` with `d(q^r)(z) v = v` satisfy `v = 0`;
* there are orthonormal coordinates `R` of the reflection representation, and for each such `R` the map `q^r` in these coordinates is a system of degree `(l+1) h + 1 = kappa^r` whose fixed points are all simple (`Reduced`), and `PaperP.IsoR c l`, the equivariant bijection of the paper on the Strong Parking Conjecture with `Park_c((kappa^r - 1)/h)`, holds for each Coxeter element `c`.

DIFFERENCES. `periodic_points_printed` is for each map as in Proposition 6.1, with either sign, as printed. `periodic_points` is for the maps with the sign of the construction only: `EVEN.IsQ` does not hold for both `q` and `-q` (`not_both_signs`). The parameter `(kappa^r-1)/h` is `l + 1`. No theorem is assumed.

Reader verdicts:

- `MilnorFibres.PeriodicPoints.periodic_points`: SAME for the maps `q` with the sign of the construction in the paper, and only for them (corrected after a second comparison; `periodic_points_printed` has every `q`), Theorem 6.8: For each r >= 1 no fixed point of q^r has the eigenvalue 1, and there is a bijection onto Park_c((kappa^r-1)/h) that commutes with W and with the cyclic group; the noncrossing parking functions, the rotation and the root of unity agree with the paper on the Strong Parking Conjecture. Extra: q exists, and each Coxeter element c is covered. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reading for the release `milnor-fibres-v1.5` on 30 December 2026, by a separate AI reader:

- `MilnorFibres.PeriodicPoints.periodic_points_printed`: STRONGER than the printed statement 6.8 (the reader: "says more"). Parts (1) and (2) are both there in full, and no clause of the theorem is missing or weaker. The extra clauses are:
  - there is a map `q` such that `q` and `-q` both have the properties (in the paper: Proposition 6.1);
  - `h` is the order of each Coxeter element `c`, and there is an integer `l` with `(l+1)h + 1 = kappa^r` (in the paper: before the theorem);
  - `q^r` in orthonormal coordinates is homogeneous of the degree `kappa^r`, commutes with `W` and has the only zero `0`;
  - `Park_c`, its action of `W` and the generator of its cyclic group are written out: the elements are `(C; t_0, ..., t_(l+1))` with the product `c`, where the reflection lengths add up and `C` is a coset of the stabilizer of the fixed space of `t_0`; with `t = c t_(l+1) c⁻¹` the generator carries this to `(C t⁻¹; t t_0 t⁻¹, t, t_1, ..., t_l)`. The `l` of the paper is `l + 1` here.

The reader wrote down what the Lean statement and its definitions say, without the proof and the comments, and only then opened the printed text. The names were the real ones, and there were no altered statements.

Differences of form in Theorems 6.8 and 6.11; none changes the content. Roots have the length 1 in Lean and the square length 2 in the paper. "The real flat functions are the `⟨a, q⟩`, `a` in `V`" is written as "the complex linear combinations of the `q_i` are all flat germs at each regular point" and "`q` commutes with the complex conjugation"; for even `m` the two are equivalent. The clauses of Proposition 6.1 on `b^(m+1)`, the determinant and the period cone are neither assumed nor stated.

The paper cites the definition of `Park_c(l)`; the reader compared the Lean definition with that of Rhoades from memory, not with a printed text. In four cases of rank one the reader computed that the fixed points and the parking functions have the same number and orbit types.


## Remark 6.9

Printed text:

> The map $q$ induces a holomorphic map of $\PP(\VC)$. By Proposition 6.1 the points at which its differential is singular are on the mirrors, and it maps each mirror to itself. So it is a post-critically finite map, and the periodic points of such maps have a general theory. The proof of Theorem 6.8(1) above is direct and treats all cycles in the same way. The statement itself also follows from the general theory, by theorems of Le. They differ in the cycles and in the dimensions that they cover. The first result is for the cycles off the mirrors, and for all cycles if $n=3$ [Le2022, Theorems 1 and 2]. The second one is for all cycles and $n\ge3$ [Le2023, Theorem 1.1]. Its hypothesis holds by a theorem of Astorg [Astorg2020, Theorem A], because the postcritical set is a union of hyperplanes. The third one, for all cycles and all $n$, is the recent preprint [Le2026]. These results say that each eigenvalue of the differential along the cycle is zero or has an absolute value greater than one, and $dq^r_p(p)=\kappa^rp$ at a fixed point $p$ of $q^r$. The use of bounded inverse branches in this theory goes back to Ueda [Ueda1998].
>
> For type $A$ and $m=2$ the map itself was known. For $\mathfrak S_N$ acting on the vectors with sum $0$, Crass [Crass2005, Theorems 4.1 to 4.3] constructed an equivariant map of degree $N+1$ of $\PP^{N-2}$ that maps each mirror to itself and is doubly critical on it, and he proved that it is the only one. By Remark 6.10 this is the map that $q$ induces for $m=2$. For type $A$ and all even levels the maps occur in [BuffEpsteinKoch2012, Section 3]. There a point $x$ with sum $0$ goes to the vector of the values $f(x_1),\dots,f(x_N)$ of the polynomial $f$ that has the critical points $x_i$ and for which these values have the sum $0$. Such maps preserve the subspaces on which the coordinates in given blocks are equal, and the restrictions are post-critically finite [BuffEpsteinKoch2012, Proposition 3]. The differentials at their fixed points are described in [BuffEpsteinKoch2012, Proposition 4]. If there are $N$ blocks of $k$ points, then the restriction has the degree $kN+1$, and the difference of two components is divisible by $(x_i-x_j)^{2k+1}$. So it is $q$ for $\mathfrak S_N$ and $m=2k$, up to a constant factor, again by Remark 6.10. What we add for these maps is the relation with the clusters and with the other types.

Status: proved relative to a cited hypothesis. Lean: `MilnorFibres.EvenMapRemarks.projective_map`, `MilnorFibres.EvenMapRemarks.iterate_euler`, `MilnorFibres.TypeAMap.type_a`, `MilnorFibres.CrassMap.crass_map`, `MilnorFibres.QuotedCycles.cycles`, `MilnorFibres.QuotedCycles.induced_pcf`, `MilnorFibres.QuotedCycles.postcrit_eq`, `MilnorFibres.QuotedCycles.lift_periodic`.

Hypotheses: none, but cycles, which has one hypothesis for each of the three printed cases: Le 2022, Theorem 2 of arXiv:1906.04097v2, for the cycles off the mirrors (LeOutside); Theorem 1 of the same paper for n = 3 (LePlane); and the Main Theorem of the preprint Le 2026, arXiv:2611.35828v1, which is not refereed, for all cycles and all n (LeAll).

The Lean statement, and every difference that a reading found:

`q` is any polynomial map with the properties `IsQ` of Proposition 6.1 and with components of the degree `(m/2)h + 1`; `m ≥ 1` is even (so `m = 2k`). `CLHREAL.PR cs` is the set of the positive roots, `pr M u` the linear form `⟨u, ·⟩`, `NFEXP.lf` the same form as a polynomial, `EVEN.Rg` the complement of the mirrors. Roots have length `1` here, so `⟨a,b⟩b(q)` of the print is `2⟨a,u⟩⟨u,q⟩` for `u = b/|b|`.
`projective_map`: the induced map `F` of the projective space with `F[x] = [q(x)]`; `Dq x` is the linear map `V_C/Cx → V_C/Cq(x)` with `[v] ↦ [dq_x(v)]`, the differential of `F` at `[x]` in the usual description of the tangent spaces of the projective space; if it is not bijective, then `x` is on a mirror that contains also all `q^r(x)`. So the critical points and all their iterates are on the finitely many mirrors ("post-critically finite").
"Holomorphic" is stated in the affine charts of the image: near each `x ≠ 0` a component `q_j` is not zero, and `y ↦ q(y)/q_j(y)` is holomorphic (as a map of `y ∈ V_C`, so also on each affine chart `y_i = 1` of the source).
`iterate_euler`: `d(q^r)_p(p) = κ^r p`; and if `1` is not an eigenvalue of the map that `d(q^r)_p` induces on `V_C/Cp`, then `1` is not an eigenvalue of `d(q^r)_p`. This is the step from the cited results on the projective space to statement (1) of Theorem 6.8; the cited results themselves are not used in it; `cycles` has them as hypotheses.

`type_a`: `CoxeterMatrix.A n` is the Coxeter matrix of `S_N`, `N = n + 1`, `n ≥ 1`; `cs` any Coxeter system of this type, so `V_ℂ = Fin n → ℂ` in the coordinates of the simple roots is the space of the vectors with sum `0`; the mirrors are the kernels of `pr M b`, `b` in `roots cs`; `NFEXP.lf (pr M b)` is the linear form `b` as a polynomial. `EVEN.IsQ cs χ 2` is the list of the properties of the map `q` of Proposition 6.1 for `m = 2`.
`type_a`: there is such a `q` with components homogeneous of degree `N + 1`; `b ∘ q = b³ r` with `b` not a divisor of `r`; and each `θ ≠ 0` with components homogeneous of degree `N + 1` and `b³ | b ∘ θ` for all roots `b` is `c q` with `c ≠ 0`, is not `0` outside `0`, and `[θ(x)] = [q(x)]` for each point `[x]`. For `n = 1` the projective space is a point. The last printed sentence ("extend his family") is history.

`crass_map`: `crass n l` is the formula for the components of the map that Crass prints (Publ. Mat. 49 (2005), Section 4), `N = n + 1`, in the coordinates `u_l = x_l - x_N`. The components have the degree `N + 1`; `u_l³` divides `g_l` and `(u_k - u_l)³` divides `g_k - g_l`, so the map is doubly critical on each mirror; and for each map `q` with the properties of Proposition 6.1 for `m = 2` it is `c q` with `c ≠ 0` in these coordinates, so the two maps of the projective space are equal. The uniqueness of a doubly critical map of this degree is `type_a`. The proofs of Crass are not used. That he constructed the map is history. For all `W` and all even `m` the maps `q` are in Proposition 6.1.

`cycles`: for a fixed point `p ≠ 0` of `q^r`, `r ≥ 1`, the sentence on the eigenvalues, in the three cases of the text. `Dcyc hq hp` is the linear map of `V_C/Cp` that `d(q^r)_p` induces, that is, the differential of the `r`-th iterate of the induced map at the point `[p]`; "eigenvalue along the cycle" is an eigenvalue of this map. (1) If `p` is on no mirror, each eigenvalue has an absolute value `> 1`. (2) If `n = 3`, each eigenvalue is `0` or has an absolute value `> 1`. (3) The same for all `p` and all `n`. In each case the theorem also gives that `1` is not an eigenvalue of `d(q^r)_p`, which is statement (1) of Theorem 6.8. That statement has a proof without a cited theorem in the entry of Theorem 6.8.
CITED HYPOTHESES (named, never axioms; none is proved here). Each case has its own hypothesis, and no case needs the hypothesis of another one:
(1) `LeOutside`: V. T. Le, Periodic points of post-critically algebraic holomorphic endomorphisms, Ergodic Theory Dynam. Systems 42 (2022), 2382-2414, Theorem 2 in the numbering of arXiv:1906.04097v2.
(2) `LePlane`: the same paper, Theorem 1.
(3) `LeAll`: V. T. Le, Periodic cycles of post-critically finite endomorphisms are either super-saddle or repelling, arXiv:2611.35828v1, 26 November 2026, Main Theorem. THIS IS A PREPRINT THAT IS NOT REFEREED. Only the case "all cycles and all n" uses it.
The hypotheses are stated for all homogeneous polynomial maps with no common zero but `0`, not only for `q`. `PCF` ("post-critically finite") says that the post-critical set is the zero set of homogeneous polynomials that are not all zero on the space. The first comment of the module says why this gives the conditions of both papers, and why the statement for each period `a ≥ 1` follows from the one for the smallest period.
`induced_pcf`: the map that `q` induces has the property `PCF`. `postcrit_eq`: its post-critical set is equal to the union of the mirrors. `lift_periodic`: each periodic point of the induced map is `[p]` with `q^r(p) = p`, so `cycles` speaks of all cycles. These three have no cited hypothesis; the paper does not print the last two.

Coverage of the printed text by all theorems of this entry: all mathematical claims have a theorem. First paragraph: the holomorphic map, its singular points and the mirrors in `projective_map`; "post-critically finite" in `induced_pcf`; the consequence of the results of Le for the cycles in `cycles`, relative to the three hypotheses; $dq^r_p(p)=\kappa^rp$ in `iterate_euler`. Second paragraph: that the map of Crass has the degree $N+1$, is doubly critical on each mirror and is the map that $q$ induces is `crass_map`; that it is the only one is `type_a`, where "doubly critical" is read as the divisibility by $b^3$; neither has a cited hypothesis. The maps $q$ for all $W$ and all even $m$ are in the entry of Proposition 6.1. The other sentences (who found what, the work of Ueda, the remark that the proof of Theorem 6.8 is direct) are history or comment and have no theorem.

Reader verdicts:

- `MilnorFibres.EvenMapRemarks.projective_map`: SAME, Remark 6.9, the map on the projective space: Well defined, holomorphic, singular only on the mirrors, each mirror is kept, so post-critically finite. The map q of Proposition 6.1 enters as a premise by its properties. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenMapRemarks.iterate_euler`: STRONGER, Remark 6.9, dq^r_p(p) = kappa^r p: The formula and the step to the eigenvalue 1, for every homogeneous map of this degree. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.TypeAMap.type_a`: SAME, Remark 6.9, "this is the map that q induces for m=2": Type A_n, n = N-1, degree n+2 = N+1: each nonzero theta of this degree with b^3 dividing b o theta for all roots b is c q, c not 0, and gives the same map of the projective space. The theorem does not name the map of Crass; that his map has this degree and is doubly critical on each mirror, read as this divisibility, is in `crass_map`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.CrassMap.crass_map`: WEAKER than Remark 6.9. Missing: the uniqueness of the doubly critical map; the first paragraph of the remark. The identity with q is for each given q with the properties of Proposition 6.1, as in the text. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotedCycles.cycles`: SAME as its part of the printed statement 6.9, the eigenvalues along the cycles: The three printed cases (off all mirrors; n = 3; all n), each relative to its cited theorem of Le, give 0 or |mu| > 1 and that 1 is no eigenvalue. Off the mirrors |mu| > 1. The printed formula dq^r_p(p) = kappa^r p is not in it. The reader did not compare the three hypotheses with the papers of Le; the quotations in the module were compared with the cited arXiv versions. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotedCycles.induced_pcf`: SAME as its part of the printed statement 6.9, "So it is a post-critically finite map": the post-critical set is a proper closed algebraic cone. No cited theorem is used. The paper prints no definition of the term. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotedCycles.postcrit_eq`: DIFFERENT from the printed statement 6.9, a supporting result: the paper says only that the singular points are on the mirrors and that q maps each mirror to itself. The theorem gives an equality for the post-critical set, which is more than the paper infers, but it states neither printed fact. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotedCycles.lift_periodic`: DIFFERENT from the printed statement 6.9, a supporting result: it turns a cycle of the map on the projective space into a fixed vector of q^r, which the remark uses without saying so. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `MilnorFibres.EvenMapRemarks.projective_map`: SAME as its part of the printed statement 6.9: a holomorphic map of the projective space, singular only on the mirrors, which it keeps; each critical orbit stays in one mirror, so the map is post-critically finite. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenMapRemarks.iterate_euler`: WEAKER than its part of the printed statement 6.9: it has dq^r_p(p) = kappa^r p and the step from the projective to the linear differential for the eigenvalue 1. Missing: that each eigenvalue along the cycle is zero or has an absolute value greater than one, which the paper quotes from Le. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.TypeAMap.type_a`: SAME as its part of the printed statement 6.9: the degree N+1, the exact order 3 on each mirror, and the uniqueness as a map of the projective space. The map of Crass is identified by the uniqueness only, not by name. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 6.10

Printed text:

> The degree and the divisibility in Proposition 6.1 determine $q$ up to a constant factor, by a theorem of Terao on multiarrangements that we recall here. What we add is the set on which $q$ is real: it is $\Kper\cup\{0\}$, the period cone with the point $0$, and this gives the relation with the cluster parking functions. Let $n\ge2$, $m=2k$, and let $D^{(m+1)}$ be the module of the polynomial vector fields $\theta$ on $\VC$ such that $\theta(b)$ is divisible by $b^{m+1}$ for each root $b$. Terao proved that it is free with a basis of degrees $kh+m_1,\dots,kh+m_n$, where $m_1,\dots,m_n$ are the exponents of $W$ [Terao2002, Theorem 1.1]. The smallest exponent is $1$, and it occurs once. Therefore the vector fields of degree $kh+1$ in $D^{(m+1)}$ form a line. As $b^{m+1}$ divides $b\circ q$, this line is spanned by $\sum_jq_j\partial_j$, where the $q_j$ are the coordinates of $q$. So the degree and the divisibility determine $q$ up to a constant factor. Yoshinaga [Yoshinaga2002, Theorem 7] constructs a basis of such modules from the primitive derivation. Integral formulas for a basis are known for type $A$ [SuyamaYoshinaga2021] and for the groups $G(r,p,\ell)$ [FeiginWangYoshinaga2025, Section 3], which include the types $B$ and $D$. Such modules for complex reflection groups are studied in [HogeManoRohrleStump2019,AbeRohrleStumpYoshinaga2024].
>
> The map also occurs in the theory of quasi-invariants. By $\ip a{q(x)}-\ip a{q(s_bx)}=\ip ab\,b(q(x))$ the components of $q$ are invariant under $s_b$ up to a multiple of $b^{2k+1}$. So they are quasi-invariants of multiplicity $k$ in the sense of Chalykh and Veselov [ChalykhVeselov1990,FeiginVeselov2002]. This relation is known: the $W$-invariant vector fields in the modules above correspond to the copies of the reflection representation in the quasi-invariants [AbeEnomotoFeiginYoshinaga2024, Theorem 3.4]. Quasi-invariants are related to rational Cherednik algebras in [BerestEtingofGinzburg2003].

Status: proved. Lean: `MilnorFibres.EvenMapRemarks.line`, `MilnorFibres.EvenMapRemarks.quasi_invariant`.

The Lean statement, and every difference that a reading found:

`q` is any polynomial map with the properties `IsQ` of Proposition 6.1 and with components of the degree `(m/2)h + 1`; `m ≥ 1` is even (so `m = 2k`). `CLHREAL.PR cs` is the set of the positive roots, `pr M u` the linear form `⟨u, ·⟩`, `NFEXP.lf` the same form as a polynomial, `EVEN.Rg` the complement of the mirrors. Roots have length `1` here, so `⟨a,b⟩b(q)` of the print is `2⟨a,u⟩⟨u,q⟩` for `u = b/|b|`.
`line`: a homogeneous vector field `θ` of the degree `kh+1` is in `D^(m+1)` if and only if it is a multiple of `q`, and `q ≠ 0`; so these fields form a line, spanned by `q`. No cited hypothesis. Also for `n = 1`. For `m = 2` it is also the uniqueness that the text of 6.9 takes from Crass in type `A`, if "doubly critical" on each mirror is read as the divisibility by `b³`.
`quasi_invariant`: the printed formula, and the quotient by `u^(m+1)` as a polynomial. The history and the names of the theories in the two remarks need no theorem.

DIFFERENCES. The paper takes the line of the vector fields from the theorem of Terao on the free module; the Lean proof does not use that theorem, and it has no Lean statement here. The set on which `q` is real is Theorem 6.2.

Reader verdicts:

- `MilnorFibres.EvenMapRemarks.line`: STRONGER, Remark 6.10, the line of vector fields: The fields of degree kh+1 with b^(m+1) dividing theta(b) are the multiples of q, and q is not 0; without the theorem of Terao, rank one included. The map q of Proposition 6.1 enters as a premise by its properties. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenMapRemarks.quasi_invariant`: SAME, Remark 6.10, quasi-invariants: The printed identity (the roots have norm 1 there, so there is a factor 2) and the factor b^(m+1) = b^(2k+1). The map q of Proposition 6.1 enters as a premise by its properties. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 6.11

Printed text:

> Let $r\ge1$, and let $A_r=W\times\mu_{\kappa^r-1}$. Let $\Gamma_r=A_r\rtimes\langle t\rangle$, where $t$ has order $r$ and $t(w,z)t^{-1}=(w,z^\kappa)$. By $q(zwx)=z^\kappa wq(x)$ the group $\Gamma_r$ acts on $\{x\in\VC:q^r(x)=x\}$, where $(w,z)$ acts as $x\mapsto zwx$ and $t$ acts as $q$.
>
> Let $L$ be a subgroup of $\Gamma_r$. Let $e\ge1$ be the divisor of $r$ such that $t^e$ generates the image of $L$ in $\langle t\rangle$, and let $E$ be the space of the vectors of $\VC$ that all elements of $L\cap A_r$ fix. Then $L$ fixes exactly $\kappa^{e\dim E}$ points of $\{x\in\VC:q^r(x)=x\}$.

Status: proved. Lean: `MilnorFibres.PeriodicPoints.subgroup_counts_printed`, `MilnorFibres.PeriodicPoints.subgroup_counts`.

The Lean statement, and every difference that a reading found:

`q` is a map with the properties of Proposition 6.1 (`EVEN.IsQ`) and homogeneous components of degree `kappa = (j+1) h + 1`, `r >= 1` (`NeZero r`). `Fixed q r` is the set of the solutions of `q^r(z) = z`; `A cs kappa r = W x mu_{kappa^r - 1}`; `Big cs kappa r` is the semidirect product of `A` with the cyclic group `ZMod r`, written multiplicatively; `el w ζ` and `tt` are the elements `(w, ζ)` and `t`. The theorem says for the action `bigAct`:
* `el w ζ` acts as `z ↦ ζ w z`, and `t` acts as `q`; `t (w, ζ) t^{-1} = (w, ζ^kappa)`;
* for each subgroup `L` there is a divisor `d >= 1` of `r` such that `t^d` generates the image of `L`;
* for each such `d`, the number of the points of `Fixed q r` that all elements of `L` fix is `kappa^(d dim E)`, where `E = fixE L` is the space of the vectors of `V_C` that all elements of `L ∩ A` fix.

DIFFERENCES. None in content for `subgroup_counts_printed`: it has the hypothesis `IsPrintedMap` (see Theorem 6.8), so it is for `q` with either sign, and the conclusion of `subgroup_counts` word for word. `subgroup_counts` is for the maps `q` with the sign of the construction only. If the image of `L` is trivial, then `d = r` is the only divisor with the property.

The divisor `d` of the Lean statement is the printed `e`.

Reader verdicts:

- `MilnorFibres.PeriodicPoints.subgroup_counts`: SAME for the maps `q` with the sign of the construction in the paper, and only for them (corrected after a second comparison; `subgroup_counts_printed` has every `q`), Theorem 6.11: The same semidirect product of W x mu_{kappa^r-1} and the cyclic group of order r, where t acts as q and t zeta t^{-1} = zeta^kappa; for each subgroup L the number of the points that all of L fixes is kappa^(e dim E), with e and E as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.PeriodicPoints.subgroup_counts`: SAME as the printed statement 6.11 (corrected later: only for the maps `q` with the sign of the construction in the paper): the group, its action (now printed before the theorem) and the number kappa^(e dim E) of the points that L fixes. This is a later reading, against the present printed text; the proof was not read.

Reading for the release `milnor-fibres-v1.5` on 30 December 2026, by a separate AI reader:

- `MilnorFibres.PeriodicPoints.subgroup_counts_printed`: SAME as the printed statement 6.11: the number `kappa^(e dim E)`, `e`, `E`, the group and its action agree. Lean also states the formulas of the action, `t(w,z)t⁻¹ = (w, z^kappa)`, and that `e` exists; the paper has these in the text before the theorem. `q` is a hypothesis here, as in the paper; that such a `q` exists is in `MilnorFibres.PeriodicPoints.periodic_points_printed`.

See Theorem 6.8 for how the reader worked and for the differences of form.


## Text before Lemma 6.12

Printed text:

> We call a continuous map $T\colon[0,1]\times\VC\to\VC$, $T_t=T(t,\cdot)$, a *reversible family* if $T_0=\id$, all $T_t$ commute with $W$, and for each $s<1$ there is a continuous map $T'\colon[0,1]\times\VC\to\VC$ with
>
> $$T'_0=\id,\qquad T'_u\circ T_s=T_{(1-u)s},\qquad T_s\circ T'_1=\id .\tag{6.2}$$
>
> For $u=1$ we get $T'_1\circ T_s=\id$, so $T_s$ is a bijection that commutes with $W$, and it maps $\Vreg$ onto itself. By (6.2) each $T'_u$ also maps $\Vreg$ onto itself. The maps $\sigma_t$ are a reversible family, where $T'_u$ multiplies $b$ by $(1-(1-u)s)/(1-s)$.

Status: proved. Lean: `MilnorFibres.ReversibleFamilies.family_regular`, `MilnorFibres.ReversibleFamilies.sigma_family`.

Differences and notes:

`Fam W T` is the printed definition of a reversible family, `Reg W` is the set of the points that no reflection of `W` fixes, and `V_ℂ = ℂ^n`. `family_regular`: for each `s < 1` the map `T_s` is bijective, commutes with `W` and maps `Reg W` onto itself, and each `T'_u` maps `Reg W` onto itself. `sigma_family`: the maps `σ_t(a + ib) = a + i(1-t)b` are a reversible family with the printed `T'`. No cited theorem.

Reader verdicts:

- `MilnorFibres.ReversibleFamilies.family_regular`: STRONGER, Section 6.2, the text before Lemma 6.12, T_s and T'_u: T_s is bijective, commutes with W and maps the regular points onto themselves; the same onto-statement for each reverse map; for every subgroup of the isometries of R^n. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ReversibleFamilies.sigma_family`: STRONGER, Section 6.2, the text before Lemma 6.12, sigma_t: sigma_t is a reversible family with the printed factor (1-(1-u)s)/(1-s), for every subgroup of the isometries of R^n. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 6.12

Printed text:

> Let $T$ be a reversible family. There is a continuous map $S\colon[0,1]\times\VC\to\VC$ with $S_0=\id$ and $q\circ S_t=T_t\circ q$ for all $t$, and $S$ is a reversible family.

Status: proved. Lean: `ITRETRACT.gen_lift`, `ITRETRACT.Fam.lift`, `ITRETRACT.family_lift_unique`.

The Lean statement, and every difference that a reading found:

`Fam W T` is the printed "reversible family". For a family `T` there is a continuous `S` with `S_0 = id` and `f(S_t(x)) = T_t(f(x))` (`gen_lift`), and each such `S` is a family (`Fam.lift`). The two theorems together are the lemma. `V = ℝ^n`, and `Flat W h k f`, `DetF W k f` are the properties of `q = f` in Proposition 6.1.

Reader verdicts:

- `ITRETRACT.gen_lift`: WEAKER, Lemma 6.12: Missing: that S is a reversible family, which `ITRETRACT.Fam.lift` gives. The existence of S is given for more families T than in the text: T needs only to keep regular points regular for t < 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `ITRETRACT.Fam.lift`: WEAKER, Lemma 6.12: Missing: the existence of S, which `ITRETRACT.gen_lift` gives. Given in full: a continuous lift S of a reversible family with S_0 = id is a reversible family, all three relations of the definition included. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `ITRETRACT.family_lift_unique`: STRONGER, Lemma 6.12: The whole lemma, and also that S is unique; W is any finite orthogonal group. The hypotheses on q are its properties in Proposition 6.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Theorem 6.13

Printed text:

> Let $r\ge1$, $m'=2(\kappa^r-1)/h$ and $D'=m'h+2=2\kappa^r$, and let $P_r(x)=\ip{q^r(x)}{q^r(x)}$.
>
> (1) $P_r$ is a good form of degree $D'$, and it has real coefficients.
>
> (2) The set $Z_r=\{x\in\VC:q^r(x)\in V,\ P_r(x)=1\}$ is a strong deformation retract of $\{P_r=1\}$ by a homotopy that commutes with $W\times\mu_{D'}$ and with complex conjugation.

Status: proved. Lean: `ITRETRACT.iterates`.

The Lean statement, and every difference that a reading found:

`V = R^n`, `W` is a subgroup of the linear isometries of `V` with `IsFinIrrRefl W`, `c` a Coxeter element and `h = orderOf c`. `Flat W h k f`, `DetF W k f`, `RealOn f` are the properties of `q = f` in the statement, `val f` is the map of `V_C = C^n`, and `(val f)^[r]` is its iterate. There are `l` with `l h = (k h + 1)^r - 1` and a polynomial `P` such that:
* `P` is homogeneous of degree `2 l h + 2`, `P(x)` is the sum of the squares of the coordinates of `f^r(x)`, `P(conj x) = conj P(x)`, `P` is invariant under `W`, and `0` is the only point where all partial derivatives of `P` vanish;
* there is a continuous `H : [0,1] x V_C -> V_C` that maps `{P = 1}` to itself for each `t`, with `H_0 = id` on `{P = 1}`, `f^r(H_1(x))` real, `H_t(x) = x` if `f^r(x)` is real, and that commutes on `{P = 1}` with `x -> w g x` (`g` in `W`, `w^{2lh+2} = 1`) and with complex conjugation.

DIFFERENCES. None in content. The existence of `q` is not part of this statement; it is Proposition 6.1.

The sentence after the theorem, that `Z_r` is `W × μ_D'`-homotopy equivalent to the complex of the level `m'`, is not a part of the Lean statement; see the next entry.

Reader verdicts:

- `ITRETRACT.iterates`: WEAKER, Theorem 6.13 and the sentence after it: The parts (1) and (2) are given in full, also for r = 0 and k = 0; q enters by the properties of Proposition 6.1, as in the text. Missing: the sentence after the theorem that Z_r is W x mu_D'-homotopy equivalent to |CPF^(m')(W)|. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Text after Theorem 6.13

Printed text:

> As $m'\ge2$, part (2) and Theorem 1.1 show that the inverse image $Z_r$ of the unit sphere of $V$ under $q^r$ is $W\times\mu_{D'}$-homotopy equivalent to $|\CPF^{(m')}(W)|$. So the level $m'$ is twice the parameter $l=(\kappa^r-1)/h$ of Theorem 6.8. The fixed points of $q^r$ correspond to the parking functions $\mathrm{Park}_c(l)$, and the points at which $q^r$ is real and has length one form a space of the homotopy type of the cluster parking functions of level $2l$. For $r=1$ we have $l=k$ and $2l=m$, and $Z_1$ is even homeomorphic to $|\CPF^{(m)}(W)|$ by Theorem 1.2.

Status: proved. Lean: `MilnorFibres.IterateComplex.iterate_complex`, `MilnorFibres.IteratesJoint.iterates_joint`, `MilnorFibres.PreimageOfSphere.preimage_one`, `MilnorFibres.PeriodicPoints.periodic_points`.

Differences and notes:

`iterate_complex`: for `r ≥ 1` there is the even number `m' ≥ 2` with `m'h + 2 = 2(kh+1)^r`; `P_r` is a good form of that degree, the set `Z_r` is stable under `W × μ_D'`, and for both signs of the rotation it is `W × μ_D'`-homotopy equivalent to the complex of the level `m'`. This is the first sentence, and the part of the third sentence on the points at which `q^r` is real.
`iterates_joint` is the first sentence for each `q` with the properties of Proposition 6.1, with the numbers `l h = κ^r - 1` and `m' = 2l`; it gives also the good form and the retraction of Theorem 6.13 in the coordinates of the simple roots.

`preimage_one`: `m = 2k`. For `r = 1` the equation `l h = κ^1 - 1` gives `l = k` and `2l = m`; for both signs of the rotation there is a homeomorphism from the realization of the complex of the level `m` to `Z_1` that commutes with `W × Dih`. `q` is any map with the properties of Proposition 6.1. No cited theorem.
`PeriodicPoints.periodic_points` is Theorem 6.8, with the bijection of the fixed points of `q^r` with the parking functions of the number `(κ^r - 1)/h`.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem: `iterates_joint` for the first and the third sentence, with $m'=2l$, `periodic_points` for the fixed points, and `preimage_one` for $r=1$.

Reader verdicts:

- `MilnorFibres.IterateComplex.iterate_complex`: SAME, the sentence after Theorem 6.13: Z_r is the set of all points with q^r real and P_r = 1; both signs of the rotation. q enters by its properties, as in the paper after Proposition 6.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.IteratesJoint.iterates_joint`: SAME, the text after Theorem 6.13, first sentence: Z_r is W x mu_D'-homotopy equivalent to the complex of level m' = 2(kappa^r-1)/h, for both signs. The map q and the rotation action are given data, as in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PreimageOfSphere.preimage_one`: STRONGER than the sentence after Theorem 6.13 on r = 1: the homeomorphism also commutes with W x Dih. The sentences on general r are not in it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodicPoints.periodic_points`: see the entries of Remark 6.4 and Theorem 6.8.


## Theorem 7.1

Printed text:

> Let $W$ be a finite irreducible reflection group with a two-colouring, and let $m\ge3$ be odd. Then $|\Delta|$, on which $e^{2\pi\ii/D}$ acts as $R$ or as $R^{-1}$, is $G$-homotopy equivalent to $\{f=1\}$ for each good form $f$.

Status: proved. Lean: `PLZ1M.main_thm`, `PLUF.odd_level`, `MilnorFibres.OddUniform.odd_uniform`.

The Lean statement, and every difference that a reading found:

`PLZ1M.main_thm` is for each `m ≥ 2` and both actions, by `R` and by `R⁻¹`; it says also that a good form exists. It contains the printed theorem. Its proof for odd `m` is another one than the print: it goes by the types of `W`. `PLUF.odd_level` is proved along the printed proof, without the list of types; it is for odd `m ≥ 3` and the action by `R`. The case `R⁻¹` follows for the form `x ↦ conj f(conj x)`, as in the text. The complex is the library model: its vertices are the coloured almost positive roots.

`OddUniform.odd_uniform`: Theorem 7.1 for both signs of the rotation, by a proof that does not go by the types of `W`.

Reader verdicts:

- `PLZ1M.main_thm`: STRONGER than the printed statement 7.1: All of 7.1, and also even m and the existence of a good form. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLUF.odd_level`: WEAKER than the printed statement 7.1: Missing: the sign R^{-1}. The action by R is complete. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.OddUniform.odd_uniform`: STRONGER than the printed statement 7.1: All of 7.1 (odd m >= 3, every good form, both signs), and a good form exists. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.2

Printed text:

> Suppose that for each closed $H$ with $s\ge1$ the following holds. Let $\varphi'\colon X'_E\to Y'_E$ be a $\Gamma$-map that restricts to a homotopy equivalence $X_{E'}\to Y_{E'}$ for each closed $H'\supsetneq H$ that is generated, up to closure, by $H$ and elements of $N_G(H)$, where $E'=E_{H'}$. Then $\varphi'$ extends to a $\Gamma$-map $X_E\to Y_E$ that is a homotopy equivalence. Under this condition $|\Delta|$ and $Y$ are $G$-homotopy equivalent.

Status: proved. Lean: `Z3Stage.lem_stages`.

The Lean statement, and every difference that a reading found:

`StP E X Y H` is the condition of the lemma at `H`. The given map is a function on `X_E` with conditions only on `X'_E`, the points with a nontrivial stabiliser in `Γ`: there it is continuous and equivariant. It is a homotopy equivalence `X_{E'} → Y_{E'}` for each closed `H' > H` for which there is a group `J` with `H ≤ J ≤ N_G(H)`, `J ≤ H'` and `E_{H'} = E_J`; as `H'` is closed, it is the closure of `J`. `Closed E H` says that each larger subgroup has a smaller fixed space. The theorem is for each finite irreducible `W`, each `m ≥ 2` and each good form; `e^{2πi/D}` acts as `R`. The complex is the library model: its vertices are the coloured almost positive roots. The step of the proof for the points whose stabiliser in `G` is larger than `H`, but whose stabiliser in `Γ` is trivial, is `Z3Stage.fix`.

Reader verdicts:

- `Z3Stage.lem_stages`: SAME as the printed statement 7.2: The same condition for all closed H with s >= 1 and the same conclusion; the condition is a premise in print also. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 7.1: the fixed spaces, and the case s = 1

Printed text:

> We embed $|\Delta|$ in $\Kper$ by $\sum t_vv\mapsto\Psi(\sum t_v\rho_1(v))$. It meets each ray of $\Kper$ in one point. Fix a good form $f$ and let $Y=\{f=1\}$. We subdivide $\Delta$ such that all fixed sets are subcomplexes. [...] A subgroup $H\le G$ is *closed* if it contains every element of $G$ that is the identity on $E_H$. For a subgroup $L$ with closure $H$ we have $E_L=E_H$, $|\Delta|^L=|\Delta|^H$ and $Y^L=Y^H$.
>
> The group $\Gamma$ acts faithfully on $E$, and it contains $\mu_D$ as central scalars. By Theorem 2.2 and Proposition 2.8 $X_E$ and $Y_E$ are both homotopy equivalent to a wedge of $(D-1)^s$ spheres of dimension $s-1$, and $\dim X_E\le s-1$. In particular $\Kper\cap E$ is not empty. It is stable under $\Gamma$, so by (4.2) the scalars in $\Gamma$ are the elements of $\mu_D$.
>
> If $s=1$, then $X'_E=\emptyset$, and $\Gamma$ acts on $E$ by scalars. So $\Gamma=\mu_D$, and $X_E$ and $Y_E$ are free transitive $\Gamma$-sets. This is the case $s=1$ of the condition.

Status: proved. Lean: `MilnorFibres.FixedLine.cone_meets`, `MilnorFibres.FixedLine.scalars`, `MilnorFibres.FixedLine.line`, `MilnorFibres.FixedSetLine.fixed_rays`, `MilnorFibres.FixedSetLine.fixed_line`, `MilnorFibres.PlaneGraph.cpf_ray`, `MilnorFibres.PlaneGraph.sd_inj`, `MilnorFibres.PlaneGraph.sd_surj`, `MilnorFibres.StageEmbedding.embedding`, `MilnorFibres.StageEmbedding.fixed_subcomplexes`, `MilnorFibres.LineFibre.line_stage`, `MilnorFibres.ClosedSubgroups.closed_subgroups`.

The Lean statement, and every difference that a reading found:

`G = GG cs D = W × μ_D`, `D = mh + 2`, acts on `V_ℂ = B → ℂ`; `Fixd H` is the fixed space `E` of the subgroup `H`. `KC cs χ st m Φ'` is the period cone `K_per` for the period map `Φ'` (`IsHolForm`; it exists by `MilnorFibres.GoodForms.period_ex`). `IsGood` says good form.
`cone_meets`: `K_per ∩ E` is not empty if `E ≠ 0`. `scalars`: if an element of the normalizer of `H` acts on `E ≠ 0` as a scalar `u`, then `u^D = 1`; and each such `u` occurs, for an element of the normalizer that is central in `G`.
`line`: let `E` have dimension `1`. (1) Each element of the normalizer acts on `E` as a unique scalar `u`, with `u^D = 1`; with `scalars` this says `Γ = μ_D` (the elements that act as `1` on `E` are `H` if `H` is closed). (2) `K_per ∩ E` is not empty, and for `z`, `z'` in it there is exactly one `u` with `u^D = 1` such that `z'` is on the ray of `u z`: the set `X_E` of the rays is free and transitive under `μ_D`. (3) `Y_E = {z in E : P(z) = 1}` is not empty, and for `z`, `z'` in it there is exactly one `u` with `u^D = 1` and `z' = u z`. That `X_E = |Δ|^H` is the set of the rays of `K_per ∩ E` is the embedding of `|Δ|` from the start of Section 7.1; it is in the library and not in this statement. `m ≥ 2`, `W` finite irreducible. No cited theorem.

`G = GG cs D = W × μ_D`, `D = mh + 2`; `HXP3T95HT.R (Kx χ m)` is `|Δ|`, with the action of `G` of Proposition 3.7 (`exp(2πi/D)` acts as the rotation `R`; `vtA`); `Fixd H` is `E_H`; `FixD H` is `|Δ|^H`, the points of the complex that each element of `H` fixes.
`fixed_rays`: there are a period map `Φ'` and a `G`-homeomorphism `e` from `|Δ|` to the rays of the period cone such that for each subgroup `H` (closed or not, each `s`) and each point `x` of `|Δ|` with `e(x)` the ray of `z`: `x` is in `|Δ|^H` if and only if `z` is in `E_H`.
`fixed_line`, for `dim E_H = 1`: (1) `X_E` is not empty; (2) `N_G(H)` keeps `X_E`; (3) for `x`, `y` in `X_E` there is exactly one `u` in `μ_D` with `y = u x`; (4) each `g` in `N_G(H)` acts on `E` and on `X_E` as one element `u` of `μ_D`; (5) if `H` is closed, `Γ = N_G(H)/H` acts on `X_E` transitively and freely: for `x`, `y` in `X_E` some `g` in `N_G(H)` has `g x = y`, and `g` in `N_G(H)` with `g x = x` is in `H`. So `X'_E` is empty. The period map is not in the statement of `fixed_line`. The part on `Y_E` is in `FixedLine.line`. The theorem is for the action by `R`; the paper reduces to it. `W` finite and irreducible, `m ≥ 2`. No cited theorem.

`cpf_ray`, `sd_inj` and `sd_surj`: a continuous equivariant map from the barycentric subdivision of the complex to the period cone that meets each ray once, and the bijection of the subdivision with the complex.

The printed embedding and the subdivision (`embedding`, `fixed_subcomplexes`): `G = GG cs D = W × μ_D`, `D = mh+2`. `HXP3T95HT.R (Kx χ m)` is `|Δ|`: the functions `x ≥ 0` on the vertices with sum `1` and support in a face (`x_v = t_v`), with the topology of the coordinates; `actD` is the action of `G` (Proposition 3.7). `rc χ (vv v)` is the vector `ρ_1(v)` in the coordinates of `V_ℂ = B → ℂ`. `Φ'` is any period map in the direction `V_ℂ → C`, with `IsHolForm`; `Ps Φ'` is the same map in the coordinates `B → ℂ`, and `(Ps Φ').symm` is the paper's `Ψ`; the map of Theorem 3.5 has this property (`PeriodExistence.period_map`). `SETCMP.KC cs χ st m Φ'` is `K_per` (`PeriodCone.period_cone`, first clause: `Ψ(C_1)` without `0`).
`embedding`: the printed map is a closed embedding (`Topology.IsClosedEmbedding`) of `|Δ|` in `V_ℂ`, its values are in `K_per`, it commutes with `G`, and for each `z` in `K_per` exactly one point of its image is on the ray of `z`.
`fixed_subcomplexes`: `chK (Kx χ m)` is the barycentric subdivision (finite set of the chains of nonempty faces; `Fc` is the type of the nonempty faces), a complex; there is a homeomorphism `s` of its realization to `|Δ|`, given by `(s y)_v = ∑_(q ∋ v) y_q/|q|`, that commutes with `G`, and for each subgroup `H` of `G` the chains of the faces that `H` fixes form a subcomplex, whose realization `s` maps onto the fixed set `|Δ|^H`. One subdivision serves for all `H`. `W` finite irreducible, `m ≥ 2`. No cited theorem.

The case `s = 1` for `X_E` and `Y_E` together (`line_stage`): `G = GG cs D = W × μ_D`, `D = mh + 2`, acts on `V_ℂ = B → ℂ`. `Fixd H` is `E_H`, `FixD H` is `|Δ|^H`, `Subgroup.normalizer H` is `N_G(H)`. `hE` says `s = 1`; `hc` says that `H` is closed: each `g` in `G` that is the identity on `E_H` is in `H`. `f` is any good form (`IsGood`: homogeneous of degree `D`, `W`-invariant, no critical point outside `0`).
`line_stage`: (1) a homomorphism `u` of `N_G(H)` onto `μ_D` with the kernel `H`, such that `g` acts on `E` as the number `u(g)`: this is `Γ = μ_D`, acting on `E` by scalars; (2) and (3), for `X_E` and for `Y_E`: the set is not empty, `N_G(H)` keeps it, it is transitive, and an element of `N_G(H)` that fixes one point is in `H`. As `H` acts trivially on both sets, this says that they are free transitive `Γ`-sets, and that no point has a nontrivial stabiliser in `Γ` (`X'_E = ∅`, `Y'_E = ∅`). `W` finite irreducible, `m ≥ 2`. No cited theorem.

The closure of a subgroup (`closed_subgroups`): for each subgroup `L` of `G` there is a closed subgroup `H` that contains `L` and has the same fixed points as `L` in `V_ℂ`, in the fibre `{Q = 1}` of each good form and in the complex. The action on the complex is the one of this section (`R`). `m ≥ 2`. No cited theorem.

That `Γ` acts faithfully on `E` is the definition of "closed". The homotopy types of `X_E` and `Y_E` are Theorem 2.2 and Proposition 2.8.

Reader verdicts:

- `MilnorFibres.FixedLine.cone_meets`: SAME, Section 7.1, the period cone meets E: The period cone meets each fixed space that is not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FixedLine.scalars`: SAME, Section 7.1, the scalars: The scalars given by N_G(H) on a fixed space that is not 0 are exactly the D-th roots of unity. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FixedLine.line`: WEAKER, Section 7.1, the case s = 1: Missing: X_E = |Delta|^H itself; the orbit is stated for the rays of the period cone in E, and the passage to |Delta|^H (Prop. 3.7(2)) is not in the statement. Y_E and the scalars by which N_G(H) acts are complete. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FixedSetLine.fixed_rays`: SAME, Section 7.1 The stages: X_E=|Delta|^H inside K (with Proposition 3.7(2), second clause: K/R_{>0} is G-homeomorphic to |CPF|): A period homeomorphism exists with a G-homeomorphism from |Delta| to the rays of K, and the fixed points of each H correspond to the rays in E_H. The statement does not say if e^{2 pi i/D} acts as R or as its inverse. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FixedSetLine.fixed_line`: WEAKER, Section 7.1 The stages, case s=1: "Gamma=mu_D, and X_E and Y_E are free transitive Gamma-sets", X'_E empty: For closed H all of the X_E part (Gamma acts by the scalars mu_D, free and transitive, X'_E empty); missing: the same for Y_E={f=1} in E. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraph.cpf_ray`: WEAKER, Section 7.1 The stages: "We embed |Delta| in K by sum t_v v -> Psi(sum t_v rho_1(v)). It meets each ray of K in one point": Missing: the printed formula of the map (only a continuous G-map that meets each ray once is asserted, on the barycentric subdivision); the vertex action is a hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraph.sd_inj`: WEAKER, Section 7.1 The stages: "We subdivide Delta such that all fixed sets are subcomplexes": Only the injectivity of the subdivision map; `sd_surj` is the surjectivity. Missing: that the fixed sets are subcomplexes. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraph.sd_surj`: WEAKER, Section 7.1 The stages: "We subdivide Delta such that all fixed sets are subcomplexes": Only the surjectivity of the subdivision map; `sd_inj` is the injectivity. Missing: that the fixed sets are subcomplexes. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.StageEmbedding.embedding`: STRONGER, Section 7.1, the embedding formula, one point on each ray of K_per: The printed formula with Psi the inverse of Phi; exactly one image point on each ray; it adds that the embedding is closed and G-equivariant. The period map is a premise; `MilnorFibres.PeriodExistence.period_map` gives its existence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.StageEmbedding.fixed_subcomplexes`: STRONGER, Section 7.1, a subdivision in which all fixed sets are subcomplexes: One barycentric subdivision serves every subgroup H of G; it adds the explicit map and its G-equivariance; no hypothesis beyond W irreducible, a colouring and m >= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LineFibre.line_stage`: STRONGER, Section 7.1, the case s = 1: N(H)/H = mu_D acting by scalars, X_E and Y_E not empty, free and transitive (so X'_E is empty); all m >= 2, the paper has odd m >= 3. The good form f is fixed in Section 7.1 also. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ClosedSubgroups.closed_subgroups`: SAME, Section 7.1, closed subgroups: E_L = E_H and equal fixed sets in the fibre and in the complex, for the action of the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 7.2: the plane graph and its faces

Printed text:

> Let $s=2$. The results up to Lemma 7.6 hold for all $m\ge2$. [...] Let $\mathcal X\subset\PP(E)$ be the set of the lines that meet $\Kper$, and let $\overline\Gamma$ be the image of $\Gamma$ in $\mathrm{PGL}(E)$. The scalars in $\Gamma$ are the elements of $\mu_D$, and by (4.2) $\mathcal X$ is the quotient of the finite graph $X_E$ by the free action of $\mu_D$. So $\mathcal X$ is a connected finite graph embedded in the sphere $\PP(E)$, with
> \[
> \chi(\mathcal X)=\tfrac1D\bigl(1-(D-1)^2\bigr)=2-D .
> \]
> By the theorem of Schoenflies an embedded finite graph in the sphere is tame [Mohar and Thomassen 2001, Chapter 2]. So the complement of $\mathcal X$ has $D$ components, the *faces*. Each face $F$ is an open disc, and there is a continuous map from the closed disc to $\overline F$ that is a homeomorphism from the interior to $F$ and maps the boundary circle to a closed walk $\partial F$ in $\mathcal X$.

Status: proved. Lean: `MilnorFibres.PlaneGraph.plane_graph`, `MilnorFibres.PlaneGraph.graph_quot`, `MilnorFibres.PlaneGraph.face_card`, `MilnorFibres.PlaneGraph.face_disc`, `MilnorFibres.PeriodExistence.onezero_exists`, `MilnorFibres.EvenDiscFaces.face_disc_even`, `MilnorFibres.EvenDiscFaces.face_disc_even_exists`, `MilnorFibres.PlaneGraphQuotient.lines_quotient`, `MilnorFibres.FixedLine.scalars`, `MilnorFibres.PlaneGraph.schoenflies_faces`, `MilnorFibres.AuditSolution.faces_of_graphs`.

Hypotheses: none

The Lean statement, and every difference that a reading found:

`E` is a general plane: `EH E H`, the fixed space of any subgroup `H` of `W × μ_D`, with `ds H = 2` its complex dimension; there is no other condition on `H`. `Kp` is `K_per ∩ E`, for each period map (`IsHolForm`), in any unitary model `L` of `V_ℂ` (as in the library theorem on the number of faces, `Z3Planes.lem_onezero`). `Lines` is the set of the points of the complex projective line `ℙ(E)`, with its quotient topology, that are the line of a point of the period cone. `plane_graph` states: `Lines` is path connected, and it is a finite graph (`FinGraph`: vertices, arcs, their incidences and the union, all explicit) with `v + D = e + 2`, which is `v - e = 2 - D`, `D = mh + 2`. The Euler number of a finite graph does not depend on the graph structure; the theorem gives one structure. The faces are in the module PlaneFaces. The scalars of `Γ` are in the module FixedLine (`scalars`).

`PFace X` is the set of the components of the complement of `X`. `face_card` has no hypothesis on faces: the complement of `𝒳 = Lines (K_per ∩ E)` in `ℙ(E)` has exactly `D = mh + 2` components.
`DiscFace F a b` is the printed property of a face: a map `f` on the closed unit disc of `ℂ`, continuous, with image the closure of `F`, a homeomorphism from the open disc onto `F`, and the circle is cut into finitely many arcs, each of which runs once through one edge `b j` (in one of the two directions; `φ` is a continuous bijection of intervals), or, for a graph that is one point, stays at a vertex. This is a closed walk.
No cited theorem. The paper cites Mohar and Thomassen, Graphs on Surfaces, 2001, Chapter 2; here `GraphFaces.schoenflies_faces` proves the clause on the disc and the closed walk for each face of each connected finite graph in the sphere of a complex plane, from the theorem of Jordan and Schoenflies in `Library/ThirdParty/Schoenflies`. The number of the vertices and edges in `face_disc` is that of `plane_graph`, for the same graph structure.

`FinGraph X v e` (with `IsGr`) says in plain terms that `X` is a finite graph with `v` vertices and `e` edges in a space: `v` different points `a i`, `e` paths `b j` on `[-1, 1]`, continuous, injective on the open interval, also for two different paths, that meet no vertex on the open interval, with both ends at vertices, and `X` is the union. 

`PeriodExistence.onezero_exists` gives the number `D` of the faces; see Lemma 7.3.

`face_disc_even` and `face_disc_even_exists` have the conclusion of `face_disc` for even `m`, by a direct proof without the theorem of Schoenflies.

`lines_quotient`: `X_E = |Δ|^H` is a finite graph with `v - e = 1 - (D - 1)²`; `μ_D` acts freely on it; an equivariant continuous map `F` of `|Δ|` into the space meets each ray of `K_per ∩ E` exactly once from `X_E`; and the map `X_E → 𝒳` that takes `x` to the line of `F(x)` is a quotient map whose fibres are the orbits of `μ_D`. The period map enters by its properties, and it exists (`PeriodExistence.onezero_exists`). No cited theorem.
`FixedLine.scalars`: an element of the normalizer of `H` that acts on `E` as a scalar `u` has `u^D = 1`, and each such `u` occurs. See also Section 7.1.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem. No clause has a cited hypothesis. For even $m$ the clause on the disc and the closed walk has a second proof without the theorem of Schoenflies (`face_disc_even`). The paper cites the theorem of Schoenflies for the tameness of the graph and takes the clause from it; that deduction is `schoenflies_faces`.

`schoenflies_faces` (`ShortProofs/GraphFaces.lean`): let `V` be a complex vector space of dimension 2 and `X` a connected finite graph in the sphere `ℙ(V)`, given by vertices `a` and edges `b` as in `IsGr`. Then each face `F` of `X` has the property `DiscFace F a b`. Loops, multiple edges and the graph of one point are included, and the edges are only continuous. `faces_of_graphs` (`AuditExtra/SolutionFaces.lean`) is the same statement with definitions from Mathlib alone, in `AuditExtra/ChallengeFaces.lean`.

Reader verdicts:

- `MilnorFibres.PlaneGraph.plane_graph`: SAME, Section 7.2 Planes: "X is a connected finite graph embedded in P(E), chi(X)=2-D": Path connected, an embedded finite graph, v + D = e + 2, for each H with dim E_H = 2 and m >= 2; it holds for every homeomorphism with the listed properties, and `fixed_rays` shows that one exists. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraph.graph_quot`: STRONGER, Section 7.2 Planes: "X is the quotient of the finite graph X_E by the free action of mu_D" (step; not a numbered statement): A general lemma: any finite group, any free finite one-dimensional complex; the Euler number of the complex is a hypothesis; it gives the graph and its Euler number that this step uses. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraph.face_card`: SAME, Section 7.2 Planes: "the complement of X has D components": Exactly mh+2 connected components for each H with dim E_H = 2 and m >= 2; no hypothesis on planar graphs; it holds for every homeomorphism with the listed properties. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraph.face_disc`: the reader found that the conclusion matches Section 7.2 Planes: "Each face F is an open disc ... maps the boundary circle to a closed walk", and that the statement was WEAKER only by the hypothesis `SchoenfliesFaces`. The reading was of the earlier statement, which had this theorem as a hypothesis; the hypothesis is now proved and the rest of the statement did not change.
- `MilnorFibres.PeriodExistence.onezero_exists`: WEAKER, Section 7.2, first paragraph: Missing: X is a connected finite graph, chi(X) = 2-D, each face is an open disc with a boundary walk; only the number D of the faces is given (it also gives the printed Lemma 7.3). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenDiscFaces.face_disc_even`: WEAKER, Section 7.2, the faces: Missing: odd m; the complement has D components; the graph is connected; the graph is the quotient of X_E by mu_D. The period map is a hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.EvenDiscFaces.face_disc_even_exists`: WEAKER, Section 7.2, the faces: As `face_disc_even`, but the period map is proved to exist, one for all planes. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaneGraphQuotient.lines_quotient`: WEAKER than the text of Section 7.2 before Lemma 7.3. Missing: that the graph is connected; that the set of the lines is a finite graph with the Euler number 2 - D; that the scalars of Gamma are the elements of mu_D; the D faces, which are open discs with closed walks as boundaries. The theorem assumes the homeomorphism of the period theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FixedLine.scalars`: see the entry of Section 7.1.

Reading for the release `milnor-fibres-v1.3`, by a separate AI reader, among altered and reworded statements (`AuditExtra/readers/release-1.3`):

- `MilnorFibres.PlaneGraph.schoenflies_faces`: MATCH, Section 7.2: each face is an open disc and the boundary circle goes to a closed walk, for every connected finite graph in the sphere. The walk is a finite chain of whole edges, and pieces that stay at a vertex are allowed. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.PlaneGraph.face_disc`: MATCH, Section 7.2: the number `2 - D` of the graph of the paper and the sentence on the discs and the closed walks, for `m ≥ 2`. The number of the faces is not in it. The reader had the printed passage, the Lean statement and its definitions, and not the proof.

No separate reader has read `MilnorFibres.AuditSolution.faces_of_graphs`.


## Lemma 7.3

Printed text:

> For each face $F$ let $z_F\in F$, and let $g=\prod_Fl_{z_F}$. This is a form of degree $D$, and there is a continuous function $\theta\colon\Kper\cap E\to\R$ with $g=|g|e^{\ii\theta}$ and $\theta(rx)=\theta(x)$ for $r>0$.

Status: proved. Lean: `Z3Planes.lem_onezero`, `MilnorFibres.PeriodExistence.onezero_exists`, `MilnorFibres.PeriodStages.stages`.

The Lean statement, and every difference that a reading found:

The number `D` of the faces is a part of the conclusion. A face is a component of the set of the nonzero vectors on the lines that do not meet the period cone. `H` need not be closed.

`PeriodStages.stages`: a period homeomorphism as in Theorem 3.5 exists, and for each of them the statement holds for its period cone. The one theorem has the texts of 6.6, 7.3, 7.4 and 7.6, so the period cone is the same one in all four.

Reader verdicts:

- `Z3Planes.lem_onezero`: SAME as the printed statement 7.3: One zero in each face gives a form of degree D with a continuous argument, constant on rays; it also states that there are D faces. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

One more theorem:

`onezero_exists`: * `even_exists` (6.2), `conj_exists` (6.6), `onezero_exists` (7.3), `special_exists` (7.4), `planestage_exists` (7.6): there is a map `Φ'` with `IsHolForm` (6.2: with `R` and `IsPR`) such that the conclusion of the library theorem holds for it, with the same quantifiers over all other data. In 7.3, 7.4 and 7.6 one map serves for all models `E`, all `f` and all `H`. The models `E` with `IsVC` and the actions `A` with `IsFull` are still hypotheses there. Their existence is in the library lemmas `model_ex` and `exists_act`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.onezero_exists`: WEAKER than the printed statement 7.3: Degree D and the continuous argument theta agree, also the count of D faces, and H need not be closed. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodStages.stages`: SAME as the printed statement 7.3: The statement of `Z3Planes.lem_onezero`, with the period homeomorphism shown to exist. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.4

Printed text:

> Let $y=\C x$ be special.
> \begin{enumerate}
> \item If $y\in\mathcal X$, then every good form is nonzero at $x$, and $y=E_{H'}$ for a closed group $H'\supsetneq H$.
> \item If $y\notin\mathcal X$, then every $\Gamma$-invariant form of degree $D$ on $E$ is zero at $x$.
> \end{enumerate}

Status: proved. Lean: `Z3Planes.lem_special`, `MilnorFibres.PeriodExistence.special_exists`, `MilnorFibres.PeriodStages.stages`.

The Lean statement, and every difference that a reading found:

`SpL H x` says that `ℂx` is special, `InX x` that this line meets the period cone.

`PeriodStages.stages`: a period homeomorphism as in Theorem 3.5 exists, and for each of them the statement holds for its period cone. The one theorem has the texts of 6.6, 7.3, 7.4 and 7.6, so the period cone is the same one in all four.

Reader verdicts:

- `Z3Planes.lem_special`: SAME as the printed statement 7.4: Both parts. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

One more theorem:

`special_exists`: * `even_exists` (6.2), `conj_exists` (6.6), `onezero_exists` (7.3), `special_exists` (7.4), `planestage_exists` (7.6): there is a map `Φ'` with `IsHolForm` (6.2: with `R` and `IsPR`) such that the conclusion of the library theorem holds for it, with the same quantifiers over all other data. In 7.3, 7.4 and 7.6 one map serves for all models `E`, all `f` and all `H`. The models `E` with `IsVC` and the actions `A` with `IsFull` are still hypotheses there. Their existence is in the library lemmas `model_ex` and `exists_act`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.special_exists`: WEAKER than the printed statement 7.4: Both parts agree. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5, so 'the line meets the period cone' is stated for the cone of an unnamed map. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodStages.stages`: SAME as the printed statement 7.4: The statement of `Z3Planes.lem_special`, with the period homeomorphism shown to exist. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 7.5

Printed text:

> Let $s=2$. Then $X_E$ and $Y_E$ are $\Gamma$-homotopy equivalent.

Status: proved. Lean: `Z3Planes.prop_plane`.

The Lean statement, and every difference that a reading found:

`H` need not be closed, and each good form is allowed.

Reader verdicts:

- `Z3Planes.prop_plane`: STRONGER than the printed statement 7.5: The same equivalence for s = 2; H need not be closed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.6

Printed text:

> Let $s=2$, and suppose that $f|_E$ has a zero in $\PP(E)$ that is not special, or that the special lines in $\mathcal X$ form at most one $\overline\Gamma$-orbit. Then the condition of Lemma 7.2 holds for $H$.

Status: proved. Lean: `Z3Planes.lem_planestage`, `MilnorFibres.PeriodExistence.planestage_exists`, `MilnorFibres.PeriodStages.stages`.

The Lean statement, and every difference that a reading found:

The conclusion is `Z3Stage.StP`, the condition of Lemma 7.2 in the form of the theorem there. `FreeZero f H` says that the form has on `E` a zero that is not special.

`PeriodStages.stages`: a period homeomorphism as in Theorem 3.5 exists, and for each of them the statement holds for its period cone. The one theorem has the texts of 6.6, 7.3, 7.4 and 7.6, so the period cone is the same one in all four.

Reader verdicts:

- `Z3Planes.lem_planestage`: SAME as the printed statement 7.6: Alternative (i) is a zero that is not special, (ii) is at most one orbit of special lines, conclusion the condition of 7.2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

One more theorem:

`planestage_exists`: * `even_exists` (6.2), `conj_exists` (6.6), `onezero_exists` (7.3), `special_exists` (7.4), `planestage_exists` (7.6): there is a map `Φ'` with `IsHolForm` (6.2: with `R` and `IsPR`) such that the conclusion of the library theorem holds for it, with the same quantifiers over all other data. In 7.3, 7.4 and 7.6 one map serves for all models `E`, all `f` and all `H`. The models `E` with `IsVC` and the actions `A` with `IsFull` are still hypotheses there. Their existence is in the library lemmas `model_ex` and `exists_act`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.planestage_exists`: WEAKER than the printed statement 7.6: The hypothesis, the extension property of Lemma 7.2 and dim E = 2 agree. Missing: that the map (IsHolForm only) is the period map of Theorem 3.5. One sign of the rotation only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PeriodStages.stages`: SAME as the printed statement 7.6: The statement of `Z3Planes.lem_planestage`, with the period homeomorphism shown to exist. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.7

Printed text:

> Let $m\ge3$. The condition of Lemma 7.6 holds for each closed $H$ with $s=2$.

Status: proved. Lean: `MilnorFibres.PlaneOrbits.plane_orbits`.

The Lean statement, and every difference that a reading found:

The condition of Lemma 7.6 is written out.

`E` is any unitary model of `V_ℂ` with the action of `G = W × μ_D` (`IsVC L`), `EH E H` is the fixed space of `H`, `Closed E H` says that `H` is the group of all elements that fix it, and `dm E H` is its dimension. `f` is a `G`-invariant form of degree `D = mh + 2` whose only
critical point is `0`. `SpL H x` says that the line of `x` is special, and `InX` that it is in `𝒳`, that is, it meets the period cone; `Φ'` is any period map. "At most one orbit" is: each two such lines are in one orbit of `N_G(H)`.
The lemma of the text says that the condition of Lemma 7.6 holds; this condition is the conclusion here.

Reader verdicts:

- `MilnorFibres.PlaneOrbits.plane_orbits`: SAME as the printed Lemma 7.7: the printed condition of 7.6 is itself an "or": a zero that is not special, or at most one orbit of special lines that meet the period cone; m >= 3, each closed H with s = 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.8

Printed text:

> Let $v\in N\oplus\Lambda^3$, and let $\lambda\colon N\oplus\Lambda^3\to\Lambda$ be a $\Lambda$-map with $\lambda(v)=1$. Then a product of shears maps $v$ to the last basis vector of $\Lambda^3$.

Status: proved. Lean: `PLZ4.straighten`.

The Lean statement, and every difference that a reading found:

`Γ` is any finite group, `Λ = ℤΓ`, and modules are left modules.

The first pivot of the Lean proof is a unit modulo 2. The print takes a unit of the rational group ring. So the Lean proof needs no theorem on the stable range.

Reader verdicts:

- `PLZ4.straighten`: SAME as the printed statement 7.8: Any module N, three free summands, the last basis vector. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.9

Printed text:

> Let $K$ and $K'$ be lattices of the same rank over $\Z$. Let $K$ be a submodule of a free $\Lambda$-module $F$ of finite rank such that $F/K$ is torsion free over $\Z$. Let $\Phi\colon K\oplus\Lambda^q\to K'\oplus\Lambda^q$ be an isomorphism and $\varphi\colon K\to K'$ its component. If $K'$ has a direct summand isomorphic to $\Lambda^2$, then there is a $\Lambda$-map $\vartheta\colon F\to K'$ such that $\varphi+\vartheta|_K$ is an isomorphism.

Status: proved. Lean: `PLUNI.cancel_target`.

The Lean statement, and every difference that a reading found:

"`F/K` is torsion free" is written out. The first pivot of the proof is that of Lemma 7.8.

Reader verdicts:

- `PLUNI.cancel_target`: SAME as the printed statement 7.9: The same hypotheses and the same map theta from F to K'. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 7.10

Printed text:

> Let $m\ge2$, let $H$ be closed with $s\ge3$, and let $K_Y=H_{s-1}(Y_E;\Z)$. If the $\Z\Gamma$-module $K_Y$ has a direct summand isomorphic to $(\Z\Gamma)^2$, then the condition of Lemma 7.2 holds for $H$.

Status: proved. Lean: `MilnorFibres.HighStages.high_stage`.

The Lean statement, and every difference that a reading found:

The conclusion is the condition of Lemma 7.2 in the form `Z3Stage.StP` of the theorem there.

* `V_ℂ` is a finite-dimensional complex inner product space `E` with a unitary action of `G`, and `IsVC L` says that `L` identifies it with the complex reflection representation, where `μ_D` acts by scalars. `EH E H` is the fixed space, `dm E H` its
  dimension, `Closed E H` says that each larger subgroup has a smaller fixed space, and `Nq H = N_G(H)/H`.
* `Xc A` is the parking complex with the action `A` of `G`, and `Lv f = {f = 1}`. A good form is a homogeneous polynomial of degree `D = mh + 2` (`PolF`) that is `G`-invariant (`Iv`) and has no critical point except `0`.
* `StP` is the condition of Lemma 7.2 in the words of the text: it is about the closed subgroups `J > H` that have the fixed space of a subgroup of `N_G(H)`.
* `KY f H` is the reduced cellular homology `H_{s-1}(Y_E; ℤ)` as a module over `ℤ[N_G(H)/H]`, and `TwoFree` says that it is the direct sum of two submodules, of which one is free of rank `2`.
* `a3_near` needs only that `F` is homogeneous.

Reader verdicts:

- `MilnorFibres.HighStages.high_stage`: SAME as the printed Proposition 7.10: the two free summands are the printed hypothesis, and the conclusion is the condition of 7.2 for H; the generator acts by the inverse rotation on both sides, which is the printed action after k -> -k. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 7.11

Printed text:

> Let $m\ge2$, let $H$ be closed with $s\ge3$, and let $f$ be a good form. Suppose that there are a $\Gamma$-invariant form $F$ on $E$ of degree $D$ and a point $x\in E$ with $f(x)\ne0$ such that $\C x$ is free and $F$ has an $A_3$ point at $x$. Then the $\Z\Gamma$-module $H_{s-1}(Y_E;\Z)$ has a direct summand isomorphic to $(\Z\Gamma)^2$.

Status: proved. Lean: `MilnorFibres.HighStages.local_summand`.

The Lean statement, and every difference that a reading found:

The definition of an `A_3` point is `A3Point`, with coordinates on the complement `T`, as in the text, for each `T`.

* `V_ℂ` is a finite-dimensional complex inner product space `E` with a unitary action of `G`, and `IsVC L` says that `L` identifies it with the complex reflection representation, where `μ_D` acts by scalars. `EH E H` is the fixed space, `dm E H` its
  dimension, `Closed E H` says that each larger subgroup has a smaller fixed space, and `Nq H = N_G(H)/H`.
* `Xc A` is the parking complex with the action `A` of `G`, and `Lv f = {f = 1}`. A good form is a homogeneous polynomial of degree `D = mh + 2` (`PolF`) that is `G`-invariant (`Iv`) and has no critical point except `0`.
* `StP` is the condition of Lemma 7.2 in the words of the text: it is about the closed subgroups `J > H` that have the fixed space of a subgroup of `N_G(H)`.
* `KY f H` is the reduced cellular homology `H_{s-1}(Y_E; ℤ)` as a module over `ℤ[N_G(H)/H]`, and `TwoFree` says that it is the direct sum of two submodules, of which one is free of rank `2`.
* In `local_summand` the hypothesis `s ≥ 3` is a part of `A3Point`, because `dim T = s - 1 ≥ 2`. "The line is free" is: an element of `Γ` that maps `x` to a multiple of `x` is a scalar on `E`.
* `a3_near` needs only that `F` is homogeneous.

Reader verdicts:

- `MilnorFibres.HighStages.local_summand`: STRONGER than the printed Proposition 7.11: all printed hypotheses and the printed conclusion; it also allows m = 0, 1 and reducible W; s >= 3 comes from the A_3 point. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.12

Printed text:

> Let $k=s-1\ge2$, $x\in E\setminus\{0\}$, and let $u_1,\dots,u_k$ be homogeneous polynomials on $E$ of positive degrees that are $0$ at $x$ and whose differentials at $x$ are linearly independent. Let $a,b,c,c_i$ be homogeneous polynomials on $E$ that are not $0$ at $x$. If one of the polynomials
> \begin{align}
> &a\,u_1^2+b\,u_1u_2^2+\textstyle\sum_{i\ge3}c_iu_i^2,\\
> &a\,u_1u_2+b\,u_1u_3^2+c\,u_2u_3^2+\textstyle\sum_{i\ge4}c_iu_i^2\qquad(k\ge3)
> \end{align}
> is homogeneous, then it has an $A_3$ point at $x$.

Status: proved. Lean: `MilnorFibres.SingularPoints.make_a3`.

The Lean statement, and every difference that a reading found:

Both forms of the lemma are in the theorem.

`make_a3` has both forms.
* `E` is the space `ℂ^(k+1)` of functions on `Fin (k + 1)`: a basis of `E` is chosen. The polynomials are `MvPolynomial (Fin (k + 1)) ℂ`.
* `u 0, u 1, …` are the `u_1, u_2, …` of the text, and `d i` is `c_{i+1}`.
* `A3Point T F x` is the definition of the text, with the number `j` in the place of the number 1. "Holomorphic coordinates of `T` at `0`" are `k = dim T` analytic functions that are `0` at `0` and have linearly independent
  differentials there; by the inverse function theorem this is the same.
* The text fixes one complement `T`. The Lean statement has every complement `T`.
* The text supposes that `a, b, c, c_i` and the whole polynomial are homogeneous and that the degrees of the `u_i` are positive. The Lean statement does not need these hypotheses, so it is stronger.

Reader verdicts:

- `MilnorFibres.SingularPoints.make_a3`: STRONGER than the printed Lemma 7.12: both forms, for each complement T; no homogeneity of the coefficients or of the polynomial is needed; E = C^(k+1) in coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 7.13

Printed text:

> Let $m\ge3$ be odd, let $H\le G$ with $s\ge3$, suppose that $E$ is not real, and let $e$ be the order of the image of $H$ in $\mu_D$. Then $e\ge3$, $\mathcal I$ has at least three elements, $e$ divides $g$, and $d_1$ is $g$ or $2g$. If $d_1=2g$, then
> \begin{enumerate}
> \item $g=e$ is odd and divides $m-1$, or
> \item $n=8$, $h=30$ and $g=e=4$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.Degrees.degrees`.

The Lean statement, and every difference that a reading found:

`V = ℝ^n` (`EV n`), `V_ℂ = ℂ^n`, `R = Φ` with squared length 2, simple roots `a`, `W = reflGroup Φ` irreducible, `h = k` the Coxeter number, `D = mh + 2`, `G = W × μ_D` acting by `(w, z) x = z w x`; `H ≤ G` is `hH`. `FE H` is the fixed space `E`, `s` its complex dimension, `cj`
the complex conjugation (`E` not real: `hr`), `eo H` the order `e` of the image of `H` in the scalars. `p, d` are basic invariants and their degrees, any choice (`BasicInv`; they exist by `NCL.chevalleyThm`), `I = {i : p_i is not 0 on E}`, `g = I.gcd d`, `d₁` the least degree on `I`.
`cs` presents the same group with the Gram matrix of `a` (used for `|R| = nh` only). No cited theorem is a hypothesis: the places of the printed proof that cite Springer 1974 (Theorem 3.4 and Section 4) and Steinberg 1964 are proved here (`springer`, `cox_char`, `root_ex`).
DIFFERENCES from the printed proof: for `h = 18` the seventh degree is excluded by the sum of the degrees `n(h+2)/2` (library: `NCL.coxeterThm`) in place of the real eigenvalue `-1`; the sign-change step evaluates `p_j` at a point with `⟪f_i, x⟫ = 0` in place of the parity of the monomials.

Reader verdicts:

- `MilnorFibres.Degrees.degrees`: SAME, Proposition 7.13: The same hypotheses (m odd >= 3, s >= 3, E not real) and all conclusions. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 7.14

Printed text:

> Let $s\ge3$, and let $P$ be a form on $E$ of degree at least $2$ whose only critical point is $0$. Then $P$ is irreducible.

Status: proved. Lean: `MilnorFibres.InvariantForms.irreducible_form`.

The Lean statement, and every difference that a reading found:

`E` is `ℂ^s` in coordinates.

* `irreducible_form`: `E` is `ℂ^s`, and "critical point" is a common zero of the partial derivatives. "Irreducible" is `Irreducible` in the ring of polynomials.
* `E` is given by `hE`: it is the subspace of the vectors that all elements of `H` fix. `H` is any subgroup.
* `F` is a polynomial on `V_ℂ`, and `A3Point T (fun y : E => F y) x` is the `A₃` point of `F|_E`, for every complement `T` of `ℂx` in `E`.

Reader verdicts:

- `MilnorFibres.InvariantForms.irreducible_form`: SAME as the printed Lemma 7.14: s >= 3, degree >= 2, only critical point 0, so irreducible; E = C^s in coordinates. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 7.5: the basic invariants

Printed text:

> Let $p_1,\dots,p_n$ be basic invariants of $W$, that is, homogeneous generators of the algebra of the $W$-invariant polynomials, with the degrees $d_1,\dots,d_n$. We have $d_i\le h$. The only common zero of the $p_i$ is $0$, because each linear form $\lambda$ is a zero of the monic polynomial $\prod_{w\in W}(X-\lambda\circ w)$, whose other coefficients are invariants of positive degree.

Status: proved. Lean: `CRGFIB.basic_zero`.

The Lean statement, and every difference that a reading found:

`CRGFIB.basic_zero`: for a finite subgroup of `GL_n(ℂ)` and `n` homogeneous generators of positive degrees of its algebra of invariants, the only common zero is `0`. The sentence `d_i ≤ h` is not a part of it.

Reader verdicts:

- `CRGFIB.basic_zero`: STRONGER, Section 7.5, the common zero of the basic invariants: Any finite subgroup of GL_n(C) with n homogeneous generators of positive degree, not only a real reflection group. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 7.15

Printed text:

> Let $m\ge3$ be odd, let $H\le G$ with $s\ge3$, and let $f$ be a good form. There are a $W$-invariant form $F$ on $\VC$ of degree $D$ and a point $x\in E$ with $f(x)\neq0$ such that each element of $N_G(H)$ that preserves the line $\C x$ is a scalar on $E$, and $F|_E$ has an $A_3$ point at $x$.

Status: proved. Lean: `MilnorFibres.InvariantForms.invariant_form`.

The Lean statement, and every difference that a reading found:

The `A_3` point is for each complement `T`.

* `invariant_form`: `B` is the set of the nodes, and `V_ℂ = B → ℂ` in the coordinates of the simple roots. `M` is an irreducible Coxeter matrix of a finite group `W`, `χ` a two-colouring, `χ.order = h`, `MILROT.GG cs D = W × μ_D`.
  `MILROT.IsGood cs D f` says that `f` is a homogeneous `W`-invariant polynomial of degree `D` whose only critical point is `0`.
* `E` is given by `hE`: it is the subspace of the vectors that all elements of `H` fix. `H` is any subgroup.
* `F` is a polynomial on `V_ℂ`, and `A3Point T (fun y : E => F y) x` is the `A₃` point of `F|_E`, for every complement `T` of `ℂx` in `E`.

Reader verdicts:

- `MilnorFibres.InvariantForms.invariant_form`: SAME as the printed Proposition 7.15: F is W-invariant of degree D, f(x) is not 0, the line of x is kept only by scalars, and F on E has an A_3 point at x (for each complement T). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 7.16

Printed text:

> Let $n\ge6$, and suppose that the orders $m_{ij}$ of the products $s_is_j$ are at most $3$. Let $R$ be the set of all roots, with $\ip bb=2$. Then one of the following holds.
> \begin{enumerate}
> \item $V$ is spanned by a finite $W$-stable set $Y$ of vectors of the same length such that $\ip y{y'}$ has the same value for all $y\ne y'$ in $Y$.
> \item $V$ has an orthonormal basis $f_1,\dots,f_n$ such that $R=\{\pm f_i\pm f_j:i\ne j\}$, and $h=2(n-1)$.
> \item $(10-n)h=6(n+2)$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.RootSets.rootset`.

The Lean statement, and every difference that a reading found:

`Φ` is the set `R` of all roots, of squared length 2, `a` the simple roots, `W = reflGroup Φ` irreducible on `V = E`, `n = finrank ℝ E ≥ 6`; `m_ij` is the order of `s_i s_j`, at most 3; `k` is the Coxeter number `h` (`IsCoxeterNumber`: each product of all simple
reflections, in any order, has the order `k`). `cs` presents the same group by the matrix `M` with the Gram matrix of `a`; it is used only for `|R| = nh`, through the root count `F26.coxnum` of the library. The three alternatives are the printed ones.
DIFFERENCES OF BOOKKEEPING: `h = 2(n-1)` is counted by the second moment at one basis vector and not by `|R| = 2n(n-1)`; the trace is taken in one orthonormal basis; `P` is one eigenspace of `A` on `e^⊥` and `Q` its complement.

Reader verdicts:

- `MilnorFibres.RootSets.rootset`: SAME, Lemma 7.16: n >= 6, orders at most 3, and the three printed alternatives. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Lemma 7.17

Printed text:

> Let $n\ge6$. Then all $m_{ij}\le3$, or $V$ has an orthonormal basis $f_1,\dots,f_n$ such that $\{\pm f_1,\dots,\pm f_n\}$ is stable under $W$, and $-1\in W$.

Status: proved. Lean: `MilnorFibres.Diagrams.fourcases`.

The Lean statement, and every difference that a reading found:

`Φ` is the set of all roots, of squared length `2`, `a` the simple roots, `reflGroup Φ` is `W`, irreducible on `E = V`, `n = finrank ℝ E`. `m_ij` is the order of `s_i s_j` (`1` for `i = j`). The stability of
`{±f_i}` is: each `g ∈ W` maps each `f_i` to some `±f_j`. DIFFERENCES OF BOOKKEEPING: the parts of the cut are built by adding vertices one at a time, and the text's fact that the diagram is a tree is used only where it is
needed (the vertex `u` has one neighbour); it is proved there by the same negative square. The pivots enter as vectors that realize the bound. No theorem is cited.

Reader verdicts:

- `MilnorFibres.Diagrams.fourcases`: SAME as the printed statement 7.17: n >= 6: all orders <= 3, or a stable signed orthonormal basis and -1 in W. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 8.1

Printed text:

> Let $m\ge1$ be odd, and let $W$ be of type $A_n$ $(n\geq1)$, $B_n$ $(n\ge2)$, $D_n$ $(n\ge4)$, $H_3$ or $I_2(k)$ $(k\ge3)$, with any two-colouring. There is a homogeneous $W$-invariant polynomial $P_0$ of degree $mh+2$ with $\Re P_0(x)>0$ for all $x\in\Sig(W)\setminus\{0\}$.

Status: proved. Lean: `K1.LevelOneForms.form_ex`, `PLZ1S.oddpos_sig`, `MilnorFibres.PeriodExistence.oddpos_exists`.

The Lean statement, and every difference that a reading found:

The types are given by their Gram matrices, with the nodes numbered in the standard way. `m = 1` is allowed. `Σ(W)` is the set of Definition 3.3, with limits on a sector.

Reader verdicts:

- `K1.LevelOneForms.form_ex`: SAME as the printed statement 8.1: every odd `m ≥ 1`, an invariant polynomial in the coordinates of the simple roots. It is for each `R` with `IsRl`; such an `R` exists and is unique. The Lean statement was read without its proof and compared with the printed text.

The other verdicts of this entry compare with the form of the statement that has `m ≥ 3` in the place of `m ≥ 1`; no reader compared these theorems with the printed form.

- `PLZ1S.oddpos_sig`: STRONGER than the printed statement 8.1: all printed types and all two-colourings, and also m = 1. Sigma is taken for each R with `IsRl`; that such an R exists is Lemma 3.2 (`real_form`) and is not a clause of this theorem. The reader is a separate AI reader. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

One more theorem:

* `oddpos_exists` (8.1), `phases_exist` (8.6): `m ≥ 3` is odd, as printed, and the statement is for the one family `R` with `IsRl`. In 8.6 (2) the constant `c` is chosen before `m`.
* The sign conventions and the models of the complex are those of the library theorems.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodExistence.oddpos_exists`: SAME as the printed statement 8.1: All types A, B, D, H3, I2 of the paper, m >= 3 odd, any two-colouring, degree mh+2, W-invariant, Re P0 > 0 on Sig(W) minus 0. Types are given on the standard numbering (a relabelling only). Extra: the real form exists and is unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Text after Theorem 8.1

Printed text:

> So for these groups and all odd $m$ there is by Theorems 4.1(1) and 5.1 a good form $P$ with $\Re P>0$ on $\Kper$, and $x\mapsto P(x)^{-1/D}x$ is a $G$-homotopy equivalence $\Kper\to\{P=1\}$.

Status: proved. Lean: `MilnorFibres.OddFormulaAllLevels.odd_formula_all` (every odd `m ≥ 1`), `MilnorFibres.OddFormulaAllLevels.level_one_formula` (its case `m = 1`), `MilnorFibres.OddFormula.odd_formula` (odd `m ≥ 3`).

Differences and notes:

`odd_formula`: for the types `A_n` (`n ≥ 1`), `B_n` (`n ≥ 2`), `D_n` (`n ≥ 4`), `H_3` and `I_2(k)` (`k ≥ 3`), given by their Coxeter matrices, with any two-colouring, for odd `m ≥ 3` and each period map of Theorem 3.5, the four parts of Theorem 4.1 hold (`Parts`). Part (1) is the printed sentence for `m ≥ 3`. No cited theorem.

`odd_formula_all` (`ShortProofs/OddFormulaAllLevels.lean`): the printed sentence for the same types, any two-colouring and every odd `m ≥ 1`. `Formula cs χ m` says: the map `i ↦ i*` exists and is unique; a period map exists; and for each period map `Ψ`, with `𝒦 = Ψ(C_1)` without `0`, there is a good form `P` of degree `D` with `Re P > 0` on `𝒦`, and for each such `P` the map `x ↦ P(x)^(-1/D) x` (principal power) is a `W × μ_D`-homotopy equivalence `𝒦 → {P = 1}`. This is more than the print, which has one `P`. Theorem 8.1 itself is not in it. No cited theorem.

Reader verdicts:

- `MilnorFibres.OddFormula.odd_formula`: STRONGER, the text after Theorem 8.1: All printed types, every colouring, odd m >= 3: a good positive P and the explicit equivalence, and also the parts (2) to (4) of Theorem 4.1. Theorem 8.1 itself (positivity on Sigma) is not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.OddFormulaAllLevels.odd_formula_all`, `MilnorFibres.OddFormulaAllLevels.level_one_formula`: FAITHFUL ON A SMALLER SCOPE: all odd `m`, the good form, its positivity on the cone, the map and the equivariant equivalence agree, and no hypothesis is empty. The scope is a limit of the reading: the quoted sentence does not define "these groups", `G`, `D` and the cone, so the reader took them from the standard reading and did not compare them with the paper; the words "by Theorems 4.1(1) and 5.1" are a citation and are not in the statement. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.


## Corollary 8.2

Printed text:

> Let $m\ge1$ be odd, let $W$ be as in Theorem 8.1, let $Q$ be a good form, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then $\{Q=1\}$ contains a closed $W\times\mu_D$-stable subset that is $W\times\mu_D$-homeomorphic to $|\CPF^{(m)}(W)|$ and is a strong deformation retract of $\{Q=1\}$ by a homotopy that commutes with $W\times\mu_D$.

Status: proved. Lean: `PLF5.unit_sdrodd`. For every odd `m ≥ 1`: `LV1.RetractLevelOne.retract_families`.

The Lean statement, and every difference that a reading found:

The theorem is for odd `m ≥ 3` and the types of Theorem 8.1. It says also that a good form and both actions of the rotation exist. The complex is the library model: its vertices are the coloured almost positive roots.

Reader verdicts:

- `PLF5.unit_sdrodd`: SAME, Corollary 8.2: The same types and ranges, all two-colourings, odd m >= 3, each good form, both signs of the rotation, the closed copy and the equivariant strong deformation retraction; it also proves that good forms exist. The complex is given by labels (positive root, colour), and the paper defines it by places; this theorem does not state that the two are isomorphic. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every odd `m ≥ 1`: `LV1.RetractLevelOne.retract_families` (`ShortProofs/RetractAllLevels.lean`).

It is the statement `PLF5.unit_sdrodd` without `3 ≤ m`: the same types, each two-colouring, each good form and both signs. So for `m = 1` the retraction holds in all ranks. The proof is the printed one: the period theorem for `m ≥ 1`, the form of Theorem 8.1, part (3) of Proposition 3.7 and Theorem 4.1 (4), each for `m ≥ 1`. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `LV1.RetractLevelOne.retract_families`: STRONGER than the print: the same types, two-colourings, good forms and signs; added are `m = 1` and the existence of a good form and of both actions.


## Lemma 8.3

Printed text:

> \begin{enumerate}
> \item Let $\mathfrak S_N$ act on $V=\{x\in\R^N:\sum x_k=0\}$, the type $A_{N-1}$. If $\delta$ is a path between two of the $x_k$ that avoids the others, moving with $x$, then $F(x)=\int_\delta P_x(t)^{m/2}\,dt$ is a flat function of level $m$.
> \item Let $W$ be of type $D_n$ with the roots $\pm e_k\pm e_l$, $n\geq2$. If $\delta$ is a path between two of the $\pm x_k$ in $\C\setminus\{0\}$ that avoids the others, or a loop in $\C\setminus\{0,\pm x_1,\dots,\pm x_n\}$ on which $g_x$ is single-valued, then $F(x)=\int_\delta g_x(p)\,dp$ is a flat function of level $m$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.FlatIntegrals.integrals_A`, `MilnorFibres.FlatIntegrals.integrals_D`, `MilnorFibres.FlatIntegrals.integrals_loop`.

The Lean statement, and every difference that a reading found:

`integrals_A` is part (1); `integrals_D` and `integrals_loop` are part (2) for paths and for loops.

* "Moving with `x`" is `Motion`: on an open set `U` of regular points there is for each `x` a path `Δ x` with a branch `G x` of the root along it, and both are continuous in `(s, x)`. The ends of `Δ x` are the two points of the text for each `x ∈ U`. Every such motion is allowed. That a path has such a motion near each regular point is proved in the
  lemmas on which this file builds (for paths with positive speed at the ends if `m = 1`).
* `IsPath` says that a path is continuous on `[0,1]` and piecewise continuously differentiable with a bounded derivative, that it avoids the pole, and that it has no zero of the function in its interior. `val δ g 0 1` is the integral of `g` along `δ`.
* `IsFlatFn` is the definition of a flat function: `F = ⟨x, w⟩/κ` and `dF = ⟨w, dx⟩` for a solution `w` of the system `dw = Ω w` of level `m`; `IsFlA` and `IsFl` are the systems of the types `A` and `D` in the coordinates of `ℂ^N` and `ℂ^n`.
* The type `A` is on `ℂ^N`. The last clause says that the derivative of `F` in the direction `(1, …, 1)` is `0`. So `w` is in the space `∑ w_k = 0`, and `F` is a function on `V_ℂ`.
* The two ends of a path can be the same point.

Reader verdicts:

- `MilnorFibres.FlatIntegrals.integrals_A`: SAME as the printed Lemma 8.3: part (1), stated on C^N with derivative 0 along (1,...,1); moving the path by a translation gives the statement on sum x_k = 0; constant 1 + mN/2 as printed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatIntegrals.integrals_D`: SAME as the printed Lemma 8.3: part (2) for paths between two of the points +-x_k that avoid 0; constant 1 + m(n-1) as printed; x_i, x_j not 0 follows from the printed "in C minus 0". The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatIntegrals.integrals_loop`: SAME as the printed Lemma 8.3: part (2) for loops that avoid 0 and all +-x_k and on which the root returns to its value; the base point may move with x. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Definition 8.4

Printed text:

> Let $\Pi_{n,m}$ be the set of the $x\in\C^n$ such that $\int_\delta g_x\,dp$ is real for every path $\delta$ between two zeros of $\phi_x$, equal or not, that has no zero in its interior and avoids the pole $0$ if there is one.

Status: definition. Lean: `PLZ1.PiSet`.

The Lean statement, and every difference that a reading found:

A path is continuous and piecewise continuously differentiable with a bounded derivative, and it carries a continuous branch of the square root of `φ_x`. The definition is for each `n` and each `m`.

Reader verdicts:

- `PLZ1.PiSet`: SAME, Definition 8.4: The same function, the pole rule, and the paths between zeros; paths are continuous and piecewise C^1 with bounded derivative. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 8.1: the symmetries of the set of Definition 8.4

Printed text:

> By the substitution $p\mapsto rp$,
> \[\tag{8.1}
> \int g_{rx}(p)\,dp=r^{\kappa}\int g_x(p)\,dp,\qquad\kappa=m(n-1)+1,
> \]
> over corresponding paths, for $r\in\C^*$. In particular $\Pi_{n,m}$ is stable under positive scaling, and it is stable under all signed permutations of the coordinates.

Status: proved. Lean: `MilnorFibres.PiSymmetry.scale`, `MilnorFibres.PiSymmetry.pi_scale`, `MilnorFibres.PiSymmetry.pi_signed`.

The Lean statement, and every difference that a reading found:

`IsPath φ Pole δ g s t`: `δ` is a continuous, piecewise `C¹` path on `[s, t]` that avoids the pole and has no zero of `φ` in its interior, and `g` is a continuous branch of `φ^(1/2)` along it. `val δ g s t` is `∫ g dp` along `δ`. `PiSet n m` is Definition 8.4.
`scale`: for each `r ≠ 0` in `ℂ` the path `rδ` with the branch `r^(m(n-1)) g` is a path for `rx`, it has the same zeros at its ends, and its integral is `r^(m(n-1)+1)` times that for `x`. `pi_scale`: for real `r > 0`, `x` is in `Π` if and only if `rx` is. `pi_signed`: for each permutation `τ` and signs `s_k = ±1`, `x` is in `Π` if and only if the vector with the coordinates `s_k x_(τ k)` is.
`residues_real`: `rho1 m 1 x` and `rho2 m 1 x` are the library numbers `i i^(nm) v_(m-1)(x)` and `i u_(m(n-1)+1)(x)`; here `v_j` and `u_j` are the coefficients of the expansions of `g_x` at `0` and at `∞`, `r_1 = i^(nm) v_(m-1)`, `r_2 = u_(m(n-1)+1)`. So `rho1`, `rho2` are `i r_1`, `i r_2`, and `π i r_1`, `π i r_2` are real because `π` is. This holds also if `0` is no pole (then the number `r_1` of the library is `0`). `n ≥ 1`, `m ≥ 1`. No cited theorem.

Reader verdicts:

- `MilnorFibres.PiSymmetry.scale`: SAME, (8.1): Factor r^{m(n-1)+1} over corresponding paths, for each complex r not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PiSymmetry.pi_scale`: SAME, Section 8.1, the positive scaling: Pi is stable under positive scaling (as an equivalence). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PiSymmetry.pi_signed`: SAME, Section 8.1, the signed permutations: Pi is stable under all signed permutations (as an equivalence). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 8.5

Printed text:

> $\Pi_{n,m}$ is closed in $\C^n$.

Status: proved. Lean: `PLZ1.PiSet_isClosed`.

The Lean statement, and every difference that a reading found:

The theorem is for each `n` and each `m ≥ 1`.

Reader verdicts:

- `PLZ1.PiSet_isClosed`: SAME, Lemma 8.5: Closed in C^n for all n and all m >= 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 8.6

Printed text:

> Let $m\ge1$ be odd.
> \begin{enumerate}
> \item For $W$ of type $D_n$, $n\ge4$, there is $\tau\in\C^*$, which depends only on $n$, $m$ and the colouring, with $\tau\,\Sig(W)\subset\Pi_{n,m}$.
> \item For $W$ of type $A_{N-1}$, $N\ge2$, there is $c\in\{1,\ii\}$, which depends only on the colouring, such that for $x\in\Sig(W)$ the number $c^{-1}\int_\delta P_x(t)^{m/2}dt$ is real for all paths $\delta$ between two of the $x_k$, equal or not, that have none of the $x_k$ in their interior.
> \end{enumerate}

Status: proved. Lean: `PLZ1S.per_sig`, `PLZ1.per`, `MilnorFibres.PeriodExistence.phases_exist`, `MilnorFibres.IntegralPhase.integral_phases`, `MilnorFibres.IntegralPhase.integral_phase`.

The Lean statement, and every difference that a reading found:

In `PLZ1S.per_sig` the constants `τ` and `c` are chosen before the point of `Σ(W)`. `m = 1` is allowed. `PLZ1.per` is the same for a larger set, with limits along a path in place of limits on a sector.

Reader verdicts:

- `PLZ1S.per_sig`: WEAKER than the printed statement 8.6: part (1) is there in full, also for m = 1. Missing in part (2): that c depends only on the colouring; here c is chosen after m. The reader is a separate AI reader. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ1.per`: DIFFERENT from the printed statement 8.6: the same conclusions for another set, the limits along one path from the chamber; its relation to the printed Sigma is not stated, and in part (2) c is chosen after m. The reader is a separate AI reader. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Coverage of the printed text by all theorems of this entry: both parts have a theorem, with the printed order of the choices: `integral_phases`.

More theorems:

`phases_exist`: * `oddpos_exists` (8.1), `phases_exist` (8.6): `m ≥ 3` is odd, as printed, and the statement is for the one family `R` with `IsRl`. In 8.6 (2) the constant `c` is chosen before `m`.
* The sign conventions and the models of the complex are those of the library theorems.

* `integral_phases` states both parts. In part (1) `τ` is chosen after `n`, `m` and the colouring `χ₀`. In part (2) `c` is chosen after `r = N - 1` and the colouring `χ₀` (a map on the `r` nodes, so `r` is part of the colouring) and before `m`, the group `W`, the space `R` of the real flat functions, the point `x` of `Σ(W)` and the path.
* `m = 1` is allowed. The paths are piecewise continuously differentiable, with a continuous branch `g` of the square root of `P_x^m` along the path. `Sig` is the set `Σ(W)` of Definition 3.3 and `IsRl` says that `R` is the real structure of Lemma 3.2; `R` exists and is unique for `m ≥ 2` (`MilnorFibres.PeriodExistence.real_form`).

* `integral_phase` is part (2) with the value: `c = 1` if and only if the first node is in `I_1` (colour `true`).
* `m = 1` is allowed. The paths are piecewise continuously differentiable, with a continuous branch `g` of the square root of `P_x^m` along the path. `Sig` is the set `Σ(W)` of Definition 3.3 and `IsRl` says that `R` is the real structure of Lemma 3.2; `R` exists and is unique for `m ≥ 2` (`MilnorFibres.PeriodExistence.real_form`).

Reader verdicts of these theorems:

- `MilnorFibres.PeriodExistence.phases_exist`: SAME as the printed statement 8.6: Both parts. tau depends on n, m and the colouring; c in {1, i} is chosen from the colouring before m, as printed. Extra: the real form exists and is unique. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.IntegralPhase.integral_phases`: STRONGER than the printed statement 8.6: Both parts with the printed order of choices, for each R with IsRl and also for m = 1 (not printed; existence of R for m = 1 is not stated). For m >= 3 the form R exists by `real_form`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.IntegralPhase.integral_phase`: STRONGER than the printed statement 8.6: Part (2) only, with the value of c: c = 1 exactly if the first node is in I_1. It says nothing on part (1). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `MilnorFibres.IntegralPhase.integral_phases`: SAME as the printed statement 8.6: tau depends on n, m and the colouring only, and there is one c in {1, i} for all odd m. The case m = 1 is there also. The real flat functions enter by the hypothesis `IsRl`, which is their printed definition. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.IntegralPhase.integral_phase`: STRONGER than part (2) of the printed statement 8.6: it names c: c = 1 exactly if the first node is in I_1. It is on type A only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 8.2: the coefficients at the poles

Printed text:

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

Status: proved. Lean: `MilnorFibres.AreaSteps.coefficients`, `MilnorFibres.CoefficientForms.coefficient_forms`, `MilnorFibres.BranchSeries.branch_infty`, `MilnorFibres.BranchSeries.branch_zero`, `MilnorFibres.BranchSeries.pole_orders`, `PLZ1.ends_infty`, `PLZ1.ends_zero`.

Differences and notes:

`coefficients`: `bb m x k` and `aa m x k` are the coefficients `b_k` and `a_k` of (8.2), and `binom(m/2, j)` is `Ring.choose (m/2 : ℚ) j`. For odd `m`: `b_k = 0` unless `k ≡ N` modulo `2`; `a_k = 0` for even `k`; formula (8.3), where in the case that some `x_l = 0` it is for `k ≤ -1`; `r_2 = 0` for odd `n`; `r_1 = i^n ∏ x_k ≠ 0` for `m = 1`. No cited theorem.
The statement (8.5) is `residues_real` in the entry on the residues.

`coefficient_forms`, for odd `m` and each `n`: for each `k` there is one symmetric polynomial `T` with `b_k(x) = T(x_1², …, x_n²)`; for each `k ≤ -1` there is one polynomial `P` with `a_k(x) = P(x)`, `∏ x_l` divides `P`, and `P` does not change under a permutation of the `x_l` and under changes of signs with the product `1`, that is, under `W(D_n)`. No cited theorem.
(8.2) in Lean: `a_k` and `b_k` are DEFINED as the coefficients of the formal series of the two products. `PLZ1.ends_infty`: for large `|p|` the sum of the `b_k p^k` for `-N-2 ≤ k ≤ N` and a rest of the size `|p|^(-N-3)` has the square `φ_x(p)`. `PLZ1.ends_zero`: if no `x_k` is `0`, the same near `0` for the `a_k p^k`, up to each finite order. So the sums are the expansions of the two branches up to these orders. The full series are in the next two theorems.

`branch_infty`: let `n ≥ 1`. On the set of the `p` with `|p| > |x_k|` for all `k` the printed product `g_∞`, with principal values of the powers, is holomorphic and has the square `φ_x`; each continuous function with the square `φ_x` on a connected subset is `g_∞` or `-g_∞` ("single-valued up to sign"); the sum of the `b_k p^k` over all integers `k` converges absolutely to `g_∞(p)`, and `b_k = 0` for `k > N`.
`branch_zero`: if `a(x) = 0`, the same for `g_0` on the set of the `p ≠ 0` with `|p| < |x_k|` for all `k`, with the `a_k p^k`, and `a_k = 0` for `k < -m`. The word "near" is here these explicit sets, which contain all large `p`, and all small `p ≠ 0`.
`pole_orders`, for `n ≥ 2` and odd `m`: in the coordinate `1/p` the differential `φ_x dp²` has at `∞` the order `-(2N+4)`, and `2N+4 ≥ 6`; at a pole `0` it has the order `-2m`; and if `r_1(x) = 0`, then `m ≥ 3` and `2m ≥ 6`. The other conditions that the paper has at this place are not needed. No cited theorem in the three.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem: the branches and their series in `branch_infty` and `branch_zero`, the clauses on the $b_k$ and $a_k$ and formula (8.3) in `coefficients` and `coefficient_forms`, the clauses on $r_1$ and $r_2$ in `coefficients`, and the orders of the poles in `pole_orders`. The sentence "For $k\le-1$ all exponents are at least $1$ and odd" is arithmetic ($m$ is odd and $2j<m$) and has no theorem of its own; it is a step of the proof of `coefficient_forms`.

Reader verdicts:

- `MilnorFibres.AreaSteps.coefficients`: WEAKER, Section 8.2, the text from (8.2) to (8.5): Given: b_k = 0 for the wrong parity, a_k = 0 for even k, formula (8.3), r_2 = 0 for odd n, r_1 = i^n prod x_k not 0 for m = 1. Missing: b_k is a symmetric polynomial in the x_k^2; for k <= -1 a_k is divisible by prod x_l and W(D_n)-invariant; (8.5). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.CoefficientForms.coefficient_forms`: WEAKER than the text of Section 8.2 on the coefficients. Missing: formula (8.3); a_k = 0 for even k; b_k = 0 unless k = N modulo 2; the link of the formal coefficients with the branches of g_x at infinity and at 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.BranchSeries.branch_infty`: STRONGER than its part of the text, (8.2) at infinity: The branch g_infinity, the product formula, the sum over k <= N of b_k p^k, and g_x single-valued up to sign, are all there; also n = 1, all m, the full outer domain and absolute convergence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.BranchSeries.branch_zero`: STRONGER than its part of the text, (8.2) at a pole 0: The branch g_0, the product formula, the sum over k >= -m of a_k p^k, and g_x single-valued up to sign, are all there; also all n and m, the full punctured disc and absolute convergence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.BranchSeries.pole_orders`: STRONGER than its part of the text, the orders of the poles: Exactly 2N+4 >= 6 at infinity and 2m >= 6 at a pole 0 with r_1 = 0; x in Pi and r_2 = 0 are not needed. The printed reason r_1 = i^n prod x_k for m = 1 is not stated, only that r_1 is not 0; `coefficients` has the formula. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ1.ends_infty`: WEAKER than (8.2) at infinity: Given, for n >= 1, every m and every x: a sum with the printed coefficients from p^N to p^(-N-2) plus an error O(p^(-N-3)), with a primitive O(p^(-N-2)), has the square phi_x. Missing: the full series (one fixed cut only); that the sum plus the error is the branch g_infinity; b_k = 0 unless k = N modulo 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ1.ends_zero`: WEAKER than (8.2) at 0: Given, for all x_k not 0, any n and m and every cut: a sum with the printed coefficients plus an error O(p^(N+1)), with a primitive O(p^(N+2)), has the square phi_x. Missing: the full convergent series; that the sum plus the error is the branch g_0 (only its square is named); formula (8.3); a_k = 0 for even k. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 8.2: the residues

Printed text:

> Let $x\in\Pi_{n,m}\setminus\{0\}$. A path from a zero to the neighbourhood of a pole at $0$, around it, and back has the integral $\pm2\pi\ii r_1$, because $g_x$ is single-valued there. In the same way a path around a large circle gives $\pm2\pi\ii r_2$ if $n$ is even, and $r_2=0$ if $n$ is odd. So
> \[\tag{8.5}
> \pi\ii r_1(x)\ \text{ and }\ \pi\ii r_2(x)\ \text{ are real for }x\in\Pi_{n,m}.
> \]

Status: proved. Lean: `MilnorFibres.PiSymmetry.residues_real`.

The Lean statement, and every difference that a reading found:

`IsPath φ Pole δ g s t`: `δ` is a continuous, piecewise `C¹` path on `[s, t]` that avoids the pole and has no zero of `φ` in its interior, and `g` is a continuous branch of `φ^(1/2)` along it. `val δ g s t` is `∫ g dp` along `δ`. `PiSet n m` is Definition 8.4.
`scale`: for each `r ≠ 0` in `ℂ` the path `rδ` with the branch `r^(m(n-1)) g` is a path for `rx`, it has the same zeros at its ends, and its integral is `r^(m(n-1)+1)` times that for `x`. `pi_scale`: for real `r > 0`, `x` is in `Π` if and only if `rx` is. `pi_signed`: for each permutation `τ` and signs `s_k = ±1`, `x` is in `Π` if and only if the vector with the coordinates `s_k x_(τ k)` is.
`residues_real`: `rho1 m 1 x` and `rho2 m 1 x` are the library numbers `i i^(nm) v_(m-1)(x)` and `i u_(m(n-1)+1)(x)`; here `v_j` and `u_j` are the coefficients of the expansions of `g_x` at `0` and at `∞`, `r_1 = i^(nm) v_(m-1)`, `r_2 = u_(m(n-1)+1)`. So `rho1`, `rho2` are `i r_1`, `i r_2`, and `π i r_1`, `π i r_2` are real because `π` is. This holds also if `0` is no pole (then the number `r_1` of the library is `0`). `n ≥ 1`, `m ≥ 1`. No cited theorem.

Reader verdicts:

- `MilnorFibres.PiSymmetry.residues_real`: SAME, (8.5): rho_1 = i a_{-1} and rho_2 = i b_{-1}; the text has m odd, n >= 2 and x not 0 in this paragraph, where the statement has content. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 8.7

Printed text:

> $A_0$ is a $W(D_n)$-invariant polynomial, homogeneous of degree $2N+2$. Let $[p^{-1}]H$ be the coefficient of $p^{-1}$ in a Laurent series $H$. If $a(x)=0$, then $A_0(x)=[p^{-1}](Bg_0)-[p^{-1}](Bg_\infty)$. If $a(x)>0$, then $A_0(x)=-[p^{-1}](Bg_\infty)$. For $m=1$ the form $A_0$ is a symmetric polynomial in the $x_k^2$.

Status: proved. Lean: `PLZ1.lemA0`.

The Lean statement, and every difference that a reading found:

The theorem is for `n ≥ 2` and each `m ≥ 1`. The expansions `g_0` and `g_∞` are given by their coefficients. If some `x_k` is `0`, all coefficients of `g_0` are `0` in Lean; in the print only those that enter the residue are. This gives the same `A_0`.

Reader verdicts:

- `PLZ1.lemA0`: SAME, Lemma 8.7: The invariance, the degree 2N+2, both residue formulas and the case m = 1; m need not be odd. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `PLZ1.lemA0`: STRONGER than the printed statement 8.7: all clauses, with the coefficients of p^(-1) as printed; m can also be even. This is a later reading, against the present printed text; the proof was not read.


## Section 8.2: the function u

Printed text:

> Fix a zero $z_0$, and for $p\in\C\setminus\mathcal P$ let $F(p)=\int_{z_0}^pg_x\,dp$. Two values of $F(p)$, for two paths or two choices of signs, differ by a sign and a real number. [...] So $u(p)=|\Im F(p)|$ is a well-defined continuous function on $\C\setminus\mathcal P$, and $u=0$ at all zeros. Outside the zeros $F$ is a local coordinate. So $\{u=0\}$ is a locally finite graph with analytic edges and with its vertices at the zeros, and $u>0$ on both sides of each edge.

Status: proved. Lean: `MilnorFibres.AreaSteps.height`, `MilnorFibres.HeightGraph.height_graph`.

Differences and notes:

`height`, for `x ∈ Π_{n,m}`, `x ≠ 0`: `FromZero φ 𝒫 p v` says that `v` is the integral of a branch of `√φ` over a path from a zero of `φ` to `p` that avoids `𝒫` and has no zero in its interior. Two such numbers differ by a sign and a real number; `u` (`upot`) is their `|Im v|`, it is continuous and `0` at the zeros; there are finitely many zeros; near each other point a primitive of a branch is a local coordinate `G` with `u = |Im G|`, so `{u = 0}` is there the inverse image of the real line. The hypothesis `r_1 = r_2 = 0` is not used. No cited theorem.

`height_graph`, for `m ≥ 1`, `x ∈ Π_{n,m}`, `x ≠ 0` and each fixed zero `z₀`: `Chain` says that a number is a value of `F(p)` along a path from `z₀` to `p` that can go through other zeros, with any choice of the signs. Such a value exists for each `p` outside `𝒫`, `u(p) = |Im F(p)|` for each value, and two values differ by a sign and a real number. There is a zero, and there are finitely many. At a zero of the order `d` there is a holomorphic coordinate in which `{u = 0}` is the union of `d + 2` segments from the zero; at each other point of `{u = 0}` there is a holomorphic coordinate `e` with `u = |Im e|`, so the set is an analytic arc there and `u > 0` on its two sides. The edges are the components of `{u = 0}` without the zeros, and each point outside `𝒫` has a neighbourhood that meets finitely many of them. An edge can end at a point of `𝒫` or at infinity; the text does not exclude this. No cited theorem.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem: the values of $F$ and the graph are in `height_graph`; the continuity of $u$ and the local coordinate $F$ at each point that is not a zero are in `height`.

Reader verdicts:

- `MilnorFibres.AreaSteps.height`: WEAKER, Section 8.2, the function u before Lemma 8.8: Given: values agree up to sign and a real number, u is continuous, u = 0 at the zeros, finitely many zeros, a local coordinate (without r_1 = r_2 = 0). Missing: a path from a zero to each p exists (u is set to 0 where there is none); paths from the fixed zero z_0 that pass through other zeros; {u = 0} is a locally finite graph with analytic edges and vertices at the zeros. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.HeightGraph.height_graph`: WEAKER than the text of Section 8.2 on the function u. Missing: that u is continuous on the complement of the pole; that F is a local coordinate at the points with u > 0. The conditions n >= 2, m odd and r_1 = r_2 = 0 of the text are not needed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 8.8

Printed text:

> \begin{enumerate}
> \item $F$ induces a biholomorphic map from each $\Omega_j$ onto the upper half plane.
> \item There are finitely many $\Omega_j$. There is $\eps>0$ such that for each $j$ exactly one of the sets $\Omega_j\cap\{|p|>1/\eps\}$ and $\Omega_j\cap\{0<|p|<\eps\}$, the second one only if $0\in\mathcal P$, is not empty, and there is a sign $\eps_j$ with $g_j=\eps_jg_\infty$ on the first set or $g_j=\eps_jg_0$ on the second one.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.HalfPlanes.half_new`.

The Lean statement, and every difference that a reading found:

The statement is for each `n ≥ 2` and `m ≥ 1`, for `x ≠ 0` in `Π_{n,m}` with `r_1(x) = r_2(x) = 0`; the print has odd `m`. Notation: `upot = u = |Im F|`, `Up = {u > 0}` outside the pole, `Comps` = the components `Ω_j`, `gp u` = the branch `g_j`, `gi`, `g0` = `g_∞`, `g_0` given by their squares and leading terms, `aa`, `bb` at `-1` = `r_1`, `r_2`, `zc x = 0` = "0 is a pole", `Xor'` = "exactly one".
USED FROM THE LIBRARY: the potential `u` (`pot_phi`), the primitive `H` at the ends and the growth of `φ` (`area_main`, first part only).

Reader verdicts:

- `MilnorFibres.HalfPlanes.half_new`: STRONGER than the printed statement 8.8: both parts, for each m >= 1 and not only for odd m. The two branches near 0 and infinity enter by their squares and leading terms. The reader is a separate AI reader. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 8.9

Printed text:

> Let $x\in\Pi_{n,m}\setminus\{0\}$ with $r_1(x)=r_2(x)=0$. Then
> \begin{equation}
> \sum_j\int_{\Omega_j}|S-\eps_jg_j|^2\,dA=2\pi\Re A_0(x),
> \end{equation}
> where $dA$ is the area element of the $p$-plane. In particular $\Re A_0(x)\ge0$, and $\Re A_0(x)=0$ only if $\phi_x=S^2$.

Status: proved. Lean: `PLZ1.area`.

The Lean statement, and every difference that a reading found:

The sum over the components is a convergent sum. The branches `g_∞` and `g_0` are any functions with the right squares and leading terms; the signs `ε_j` are those of Lemma 8.8. `φ_x = S²` is stated outside the pole.

Reader verdicts:

- `PLZ1.area`: SAME, Proposition 8.9: The area formula with the signs, Re A_0 >= 0, and the case Re A_0 = 0, for each m >= 1. That the integrand is integrable on each component is not a clause; the Lean integral of a function that is not integrable is 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma 8.10

Printed text:

> There is a symmetric polynomial $A_1$ in $x_1^2,\dots,x_n^2$, homogeneous of degree $2N+2$ in $x$, that is real and positive at all $x\in\Pi_{n,m}\setminus\{0\}$ with $r_1(x)=r_2(x)=0$ and $\Re A_0(x)=0$.

Status: proved. Lean: `PLZ1.square`.

The Lean statement, and every difference that a reading found:

The theorem is for `n ≥ 2` and odd `m`.

The Lean proof writes the polynomial directly, and not from its restriction to a subset as the print does.

Reader verdicts:

- `PLZ1.square`: SAME, Lemma 8.10: n >= 2, m odd; symmetric in the x_k^2, degree 2N+2, the value is real and positive at all the printed points. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 8.11

Printed text:

> Let $n\ge2$ and let $m\geq1$ be odd. There is a $W(D_n)$-invariant homogeneous polynomial $P_{n,m}$ on $\C^n$ of degree $2m(n-1)+2$ with $\Re P_{n,m}(x)>0$ for all $x\in\Pi_{n,m}\setminus\{0\}$. For $m=1$ it is a symmetric polynomial in the $x_k^2$.

Status: proved. Lean: `PLZ1.core`.

The Lean statement, and every difference that a reading found:

The polynomial is invariant under all signed permutations and symmetric in the `x_k²` for each `m ≥ 1`.

Reader verdicts:

- `PLZ1.core`: STRONGER, Proposition 8.11: Each m >= 1 (printed: m odd), invariant under all sign changes, and symmetric in the x_k^2 for every m (printed: m = 1). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 8.12

Printed text:

> The $r_J$ preserve $U$ and act on it as the reflections in the $g_J$. They generate on $U$ a finite reflection group $W$, whose diagram has the nodes $J\in\mathcal J$, where $J$ and $L$ are joined by a bond of order $m_{JL}$ with $4\cos^2(\pi/m_{JL})=M_{JL}M_{LJ}$. If $W$ is irreducible, then its Coxeter number is $h'$. For each level $m\geq1$ and for the induced colouring of $W$
> \[
> \Sig(W)\subset\Sig(W').
> \]
> So if $P'$ is a $W'$-invariant form of degree $mh'+2$ with $\Re P'>0$ on $\Sig(W')\setminus\{0\}$, then $P'|_{U_\C}$ is a $W$-invariant form of degree $mh+2$ with positive real part on $\Sig(W)\setminus\{0\}$.

Status: proved. Lean: `MilnorFibres.Folding.fold_new`, `MilnorFibres.Folding.sigma_new`.

The Lean statement, and every difference that a reading found:

`M L J'` is `M_{LJ}`; `cs'`, `cs` are `W'`, `W` as Coxeter groups with the simple roots `a` and `foldSimple a π d J` (the multiple of `g_J` of length `√2`); `IsGram` ties the matrices to the roots, and the bond clause gives the order `m_JL` as the order of the product.
`Sig` is `Σ` with sectors for the real structures `R'`, `R` (`IsRl`). The print supposes that `W` is irreducible for the Coxeter number only; clause 6 proves that it is. `m ≥ 1` (print: `m ≥ 2`). `IsForm ⊤ k P`: `P` is a homogeneous complex polynomial of degree `k` on
`E × E = E_ℂ`. No theorem is cited.

Notes:

- `fold_new` is the whole proposition. `sigma_new` has only its two clauses on the sets `Σ` (the inclusion, and the positive real part for every function `P`).
- The proof that the folded group is a reflection group is from the folding files of `Library/`.

Reader verdicts:

- `MilnorFibres.Folding.fold_new`: SAME, Proposition 8.12: All printed clauses, and m >= 1 is allowed. The set Sigma depends on a real structure with the properties of Section 3.3 of the paper; that it exists (Lemma 3.2) is not a part of this theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Folding.sigma_new`: WEAKER, Proposition 8.12, the clauses on Sigma: Missing against the whole proposition: the reflections, W and its bonds, h = h', and the degree and the invariance of the restricted form. `MilnorFibres.Folding.fold_new` has all of these. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Remark 8.13

Printed text:

> Proposition 8.12 also applies to $F_4$ in $E_6$ and to $H_4$ in $E_8$. We do not know a form as in Theorem 8.1 for $E_6$, $E_7$ or $E_8$ at an odd level $m$ (question (2) in Section 11). The proof of Theorem 7.1 does not need it.

Status: proved. Lean: `MilnorFibres.FoldingExamples.fold_exceptional`.

The Lean statement, and every difference that a reading found:

The theorem is the first sentence. The other two sentences state no theorem.

`FoldsTo MI MJ π d` is the conclusion of Proposition 8.12 for the diagram `MI` with the blocks `π⁻¹(J)` and the numbers `d_i`, with the diagram `MJ` of the group on `U`:
for each root system in a Euclidean space with simple roots `a_i` of the type `MI` (all roots have the squared length `2`), the product of the commuting reflections of a block acts on `U` as a reflection, these reflections generate a finite irreducible reflection group
with the simple roots `g_J`, the products of two of them have the orders `MJ`, and the matrix of the inner products of the `g_J` is that of `MJ`. For all groups with these diagrams and each two-colouring `χ` of `MJ`, the induced colouring of `MI` exists, the two Coxeter numbers are
equal, the image of `Sig` of the small group is in `Sig` of the large group at each level `m ≥ 1`, and a `W`-invariant form of degree `mh + 2` that has a positive real part on the large set restricts to such a form for the small group.
* The nodes have the numbers `0, …, n - 1` in Lean. `F_4` is the matrix with the bonds `3, 4, 3`, and `H_4` the one with the bonds `3, 3, 5`.
* The other two sentences of the remark, "We do not know a form as in Theorem 8.1 for `E_6`, `E_7` or `E_8` at an odd level `m` (question (2) in Section 11)" and "The proof of Theorem 7.1 does not need it", state no theorem.

Reader verdicts:

- `MilnorFibres.FoldingExamples.fold_exceptional`: SAME as the printed Remark 8.13: all conclusions of 8.12 for F_4 in E_6 and H_4 in E_8, for m >= 1 (printed m >= 2); the other two sentences of the remark make no claim. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 9.1

Printed text:

> *The quotient by $W$.* If we divide both sides of Theorem 1.1 by $W$, we get a $\mu_D$-homotopy equivalence between the generalized cluster complex of Fomin and Reading, with its rotation, and a fibre in the space $\VC/W\cong\C^n$. Indeed, two faces of $\Delta$ with the same $m$-labels are $\{[b;ul_b]\}$ and $\{[b;u'l_b]\}$, so $u'u^{-1}$ maps one to the other, and $|\Delta|/W$ is the realization of the complex of $m$-clusters. If $P=\bar P(p_1,\dots,p_n)$ with basic invariants $p_i$, then $\{P=1\}/W=\{\bar P=1\}\subset\C^n$. By Proposition 9.2 below the number of spheres is $\prod_i(mh+2-d_i)/d_i=\prod_i((m-1)h+d_i)/d_i$, where $d_i$ are the degrees and the equality holds because $d_i\mapsto h+2-d_i$ permutes them. This is the number of $(m-1)$-clusters [Fomin and Reading 2005].
>
> *The quotient by the rotation.* We can also divide by $\mu_D$. The map $x\mapsto\C x$ induces a homeomorphism of $\{Q=1\}/\mu_D$ onto the complement of the hypersurface $\{Q=0\}$ in $\PP(\VC)$. Indeed, if $Q(z)\ne0$, then $Q(tz)=1$ for exactly $D$ numbers $t$, which form an orbit of $\mu_D$, and near each $z$ we can choose $t$ as a continuous function of $z$. So by Theorem 1.1, for $m\ge2$ and each good form $Q$, the quotient of $|\CPF^{(m)}(W)|$ by the group that the rotation $R$ generates is $W$-homotopy equivalent to this complement. Example 1.3 shows this for $\mathfrak S_3$ and $m=2$, where the hypersurface consists of $8$ points of the sphere.

Status: proved relative to a cited hypothesis. Lean: `MilnorFibres.QuotientByW.quotient_equivalence`, `MilnorFibres.QuotientByW.face_translate`, `MilnorFibres.QuotientByW.complex_mod_W`, `MilnorFibres.QuotientFibre.fibre_mod_W`, `MilnorFibres.QuotientFibre.number_of_spheres`, `MilnorFibres.QuotientFibre.product_eq`, `MilnorFibres.QuotientFibre.degrees_symmetric`, `MilnorFibres.ClusterCount.number_of_lower_clusters`, `MilnorFibres.ClusterCount.number_of_clusters`, `MilnorFibres.SpheresAndClusters.spheres_are_clusters`, `MilnorFibres.SpheresAndClusters.matrix_group`, `MilnorFibres.FibreByInvariants.fibre_quotient`, `PROJQ.projective_complement`, `PROJQ.homeo`, `PROJQ.rotation_quotient`, `PROJQ.complement_equivalence`, `PROJQ.example_s3`.

Hypotheses: none, but number_of_spheres and spheres_are_clusters: Milnor 1968, Theorem 6.5 and Section 9 (MilnorBouquet) and Milnor and Orlik 1970, Theorem 1 (MilnorOrlik).

The Lean statement, and every difference that a reading found:

`quotient_equivalence`: `W` irreducible, `m ≥ 2`, `D = m h + 2`: a good form exists, and for each good form `Q` and each sign `b` there is an action of `μ_D` on the realization of the complex `Clus χ m` in which
`exp(2πi/D)` acts by the rotation `rotL` of the labels (`b = true`) or by its inverse (`b = false`), such that this complex is `μ_D`-homotopy equivalent to `{Q = 1}/W`. `Clus χ m` has the `m`-labels
(root, colour) as vertices, and its faces are the sets of pairwise compatible labels (`P1OF.gammaP`, the generalized cluster complex in the library). `complex_mod_W`: `|Δ|/W` is homeomorphic to its
realization by the sums of coordinates, and the rotation goes to the rotation. `face_translate`: faces with the same labels are translates. `X/W` is `QW`, the orbit space of `W × 1` with the quotient topology.

`fibre_mod_W`: for a finite subgroup `W` of `GL_n(C)` with basic invariants `p` of positive degrees and `P = P̄(p)`: `{P = 1}/W ≅ {P̄ = 1}`, by the map `(p_i)`. `product_eq`, `number_of_spheres`: `{P = 1}/W` is homotopy
equivalent to a wedge of `μ` spheres of dimension `n-1`, `μ = ∏ (mh+2-d_i)/d_i = ∏ ((m-1)h+d_i)/d_i`. `degrees_symmetric`: `d_i ↦ h+2-d_i` permutes the degrees of each irreducible finite Coxeter group.
CITED HYPOTHESES: `MilnorBouquet`, `MilnorOrlik` in `number_of_spheres` (Proposition 9.2 cites them). DIFFERENCE: here `W` is a group of complex matrices, generated by reflections in `number_of_spheres`, where the
symmetry is a hypothesis; in `QuotientByW` and `degrees_symmetric` `W` has a Coxeter system. That the image of a Coxeter group in `GL_n(C)` is such a group is the theorem `SpheresAndClusters.matrix_group`.

`number_of_lower_clusters`, `number_of_clusters`: `number_of_clusters`: `W` irreducible, `m ≥ 1`, any system of basic invariants with the degrees `d_i`: `#(m-clusters) ∏ d_i = ∏ (m h + d_i)`. `number_of_lower_clusters`: for `m ≥ 2` the number of the `(m-1)`-clusters is
`∏ ((m-1)h + d_i)/d_i`. This is PROVED here; the text cites it from Fomin and Reading. An `m`-cluster is a face with `n` labels (`P1OF.IsCl`). The invariants are real polynomials on `V` (`PaperII.BasicInvariants`).
In the second theorem `d_i > 0` is a hypothesis; it holds for basic invariants.

`spheres_are_clusters`: `W` irreducible, `m ≥ 2`, `h = χ.order`. A good form of degree `mh+2` exists. For each good form `Q` the quotient `{Q = 1}/W` (`QW`, the quotient by `W × 1`) is homotopy equivalent to
the wedge of `N` spheres of dimension `n-1`, where `N` is the number of the `(m-1)`-clusters (`P1OF.IsCl χ (m-1)`). The complex of the `m`-clusters (`R (Clus χ m)`) has the same type. Basic invariants of `W`
exist, and for each system of them the degrees are positive, `d_i ↦ h+2-d_i` permutes them, and `N` is each of the two printed products.
`matrix_group`: the link between the Coxeter group and the matrix group, steps 1 to 3, for each system of basic invariants of a finite Coxeter group.
CITED HYPOTHESES of `spheres_are_clusters`: `MilnorBouquet` (Milnor 1968, Theorem 6.5 with Section 9) and `MilnorOrlik` (Milnor and Orlik 1970, Theorem 1). The printed proof of Proposition 9.2 cites the same two
theorems. `matrix_group` has no hypothesis of this kind.
NOT IN THIS FILE: the equivalence for the action of `μ_D` on the quotients, and the orbits of the faces; these are the theorems of `QuotientByW`.

`FibreByInvariants.fibre_quotient`: `W` is a finite Coxeter group with its simple generators, `V_ℂ = B → ℂ` in the coordinates of the simple roots, `f` any system of basic invariants with the generators `p_i` (`f.generators i`, read as complex polynomials) and the degrees `d_i`. `hQ.Lev` is `{Q = 1}`, `QW cs D hQ.Lev` its quotient by `W` with the quotient topology and the action of
`μ_D`. The theorem names the homeomorphism (the class of `z` goes to `(p_1(z), …, p_n(z))`), and it states the equivariance for `μ_D`. The earlier `matrix_group` states that a homeomorphism exists. `Q̄` is unique, because the `p_i` are algebraically independent; the theorem holds for each `Q̄` with `Q = Q̄(p_1, …, p_n)`, and one exists.

`PROJQ.projective_complement`: For an irreducible finite Coxeter system with a bicolouring, `m >= 2`, a good form `Q` of degree `D = m h + 2` and each of the two signs `b`: there is the action `a` of `W x mu_D` on the vertices of the complex in which `e^{2 pi i/D}` acts by the rotation or by its inverse (`IsRot`), and `|Delta|/mu_D` (`QM`, orbits of `1 x mu_D`, quotient topology) is `W`-homotopy equivalent to `PC Q`. Here `PC Q` is the space of the lines `C z` with `Q(z) != 0` with the quotient topology, and `w` in `W` maps `C z` to `C (w z)`; this formula is a part of the statement. The quotient topology on the set of these lines is the topology of an open subset of the projective space, because the set of the `z` with `Q(z) != 0` is open and stable under scalars.

DIFFERENCES. The homeomorphism of `{Q = 1}/mu_D` with the complement is not a part of this statement; it is `PROJQ.homeo`, with the class of `x` going to the line `C x`. `mu_D` acts on the complex through the group that `R` generates.

`rotation_quotient`: the homeomorphism onto the complement as a subspace of the projective space, the `D` solutions `t` of `Q(tz) = 1` and the continuous choice of `t`. `complement_equivalence`: the quotient of the complex and the complement. `example_s3`: the last sentence, on Example 1.3.

Reader verdicts:

- `MilnorFibres.QuotientByW.quotient_equivalence`: SAME as the printed statement 9.1: m >= 2, irreducible W, each good form, both directions of the rotation; no cited hypothesis; it also says that good forms exist. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotientByW.face_translate`: SAME as the printed statement 9.1: two faces with the same m-labels differ by an element of W; the action of W x mu_D on the vertices is given data, as in the print. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotientByW.complex_mod_W`: SAME as the printed statement 9.1: |Delta|/W is the realization of the complex of the m-clusters, with an explicit homeomorphism that carries the rotation; the action is given data, as in the print. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotientFibre.fibre_mod_W`: STRONGER than the printed statement 9.1: {P=1}/W = {Pbar=1} for each finite subgroup of GL_n(C) with basic invariants; the print has the real reflection group. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotientFibre.number_of_spheres`: STRONGER than the printed statement 9.1: both products and the dimension n-1, for each finite complex reflection group with symmetric degrees; relative to the theorems of Milnor and Milnor-Orlik, which the printed proof (9.2) cites too. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotientFibre.product_eq`: STRONGER than the printed statement 9.1: the printed equality of the two products, for any positive integers d_i with the symmetry. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.QuotientFibre.degrees_symmetric`: SAME as the printed statement 9.1: d_i -> h+2-d_i permutes the degrees; irreducible W. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ClusterCount.number_of_lower_clusters`: SAME as the printed statement 9.1: the number of the (m-1)-clusters is the second product, m >= 2; a cluster is counted as a face with n labels, as in the print. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ClusterCount.number_of_clusters`: SAME as the printed statement 9.1: supporting: `number_of_lower_clusters` at the level m instead of m-1, m >= 1, with the denominators cleared. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.SpheresAndClusters.spheres_are_clusters`: WEAKER than the printed statement 9.1: Number of spheres, both products, d_i -> h+2-d_i and the count of (m-1)-clusters are all there. Missing: the mu_D-homotopy equivalence of cluster complex and {P=1}/W (only one common wedge type is given), and |Delta|/W = cluster complex. Conditional on two cited theorems (Milnor 1968; Milnor-Orlik 1970), which the paper cites too. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.SpheresAndClusters.matrix_group`: WEAKER than the printed statement 9.1: {P=1}/W and {Pbar=1} are homeomorphic, but the map is not named: missing that it is induced by (p_1,...,p_n), and that it respects mu_D. Wider than the paper: any D, reducible W allowed. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FibreByInvariants.fibre_quotient`: WEAKER than the printed statement 9.1: Gives {P=1}/W = {Pbar=1} with the mu_D action. Missing: the equivalence with the generalized cluster complex, |Delta|/W as the complex of the m-clusters, the number of spheres. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PROJQ.projective_complement`: WEAKER, Remark 9.1, the quotient by the rotation: Missing: {Q=1}/mu_D is homeomorphic to the complement by x -> Cx; exactly D numbers t with Q(tz)=1, one mu_D-orbit; the example of S_3. Given in full: the W-homotopy equivalence of |CPF^(m)|/<R> with the complement, m >= 2, each good Q. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PROJQ.homeo`: SAME, Remark 9.1, the homeomorphism of the quotient by the rotation: {Q=1}/mu_D is homeomorphic to the complement of {Q=0} in the projective space by x -> Cx; the complement is written as the quotient of {Q not 0} by the nonzero scalars, and a second reading says WEAKER for this reason; `PROJQ.rotation_quotient` has the subspace of the projective space. The other sentences of the remark are not in this theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PROJQ.rotation_quotient`: STRONGER, Remark 9.1, the quotient by the rotation: The homeomorphism onto the subspace {Q not 0} of the projective space, exactly D solutions in one mu_D orbit, and the continuous local choice; also for reducible W and every degree D not 0. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PROJQ.complement_equivalence`: SAME, Remark 9.1, the quotient of the complex: The W-homotopy equivalence with the complement for m >= 2, each good form and both signs of the rotation. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PROJQ.example_s3`: SAME, Remark 9.1, the example of S_3: h = 3, D = 8, exactly 8 points, and the equivalence, for each good form of degree 8. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 9.2

Printed text:

> Let $W\subset\GL_n(\C)$ be a finite irreducible complex reflection group with the degrees $d_1,\dots,d_n$, and let $F$ be a $W$-invariant form of degree $N\geq2$ whose only critical point is $0$.
> \begin{enumerate}
> \item Let $w\in W$, $z^N=1$ and $d=\dim\ker(w-z)$. The set of the $x$ with $F(x)=1$ and $wx=zx$ is homotopy equivalent to a wedge of $(N-1)^d$ spheres of dimension $d-1$, and it is empty for $d=0$.
> \item The quotient $\{F=1\}/W$ is homotopy equivalent to a wedge of $\prod_i(N-d_i)/d_i$ spheres of dimension $n-1$. It is contractible if and only if $N$ is one of the degrees.
> \end{enumerate}

Status: proved relative to a cited hypothesis. Lean: `PLZ4.prop_crg`, `PLZ4.prop_crg_irr`.

Hypotheses: part (1) none; part (2): Milnor 1968, Theorem 6.5 and Section 9 (MilnorBouquet) and Milnor and Orlik 1970, Theorem 1 (MilnorOrlik).

The Lean statement, and every difference that a reading found:

`prop_crg` is for each finite group `W ⊂ GL_n(ℂ)` that is generated by complex reflections (`IsReflGroup`), `prop_crg_irr` for the irreducible ones, as printed. `IsDegrees W d`: the `d_i` are the degrees of basic invariants. `IsCritForm W N F`: `F` is a `W`-invariant form of degree `N` whose only critical point is `0`. `IsWedge X d r`: `X` is empty for `d = 0` and homotopy equivalent to a wedge of `r` spheres of dimension `d - 1` for `d ≥ 1`. The number of the spheres in (2) is a natural number that is equal to the printed product.
CITED HYPOTHESES (named, never axioms), for part (2) only; the printed proof cites the same two theorems. `MilnorBouquet`: J. Milnor, Singular points of complex hypersurfaces, 1968, Theorem 6.5 and Section 9. `MilnorOrlik`: J. Milnor and P. Orlik, Isolated singularities defined by weighted homogeneous polynomials, 1970, Theorem 1. Part (1) has no such hypothesis.

Reader verdicts:

- `PLZ4.prop_crg`: STRONGER than the printed statement 9.2(1): Part (1) with no premise and without irreducibility. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ4.prop_crg`: WEAKER than the printed statement 9.2(2): Missing: part (2) without the two theorems of Milnor and of Milnor and Orlik, which the paper cites; they are hypotheses. The conclusion is the printed one. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ4.prop_crg_irr`: SAME as the printed statement 9.2(1): Part (1) for irreducible W, no premise. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ4.prop_crg_irr`: WEAKER than the printed statement 9.2(2): Part (2) rests on the same two cited hypotheses, the theorems of Milnor and of Milnor and Orlik. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Remark 9.3

Printed text:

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

Status: proved. Lean: `MilnorFibres.LevelOneFree.level_one`, `MilnorFibres.LevelOneRankTwo.level_one_positive`, `MilnorFibres.LevelOneSteps.rank_two_steps`, `MilnorFibres.LevelOneFan.good_level_one`, `MilnorFibres.LevelOneFan.fan_level`, `MilnorFibres.LevelOneFan.fixed_level_one`, `MilnorFibres.PuncturedSurface.good_forms_level_one`, `MilnorFibres.LevelOnePlaces.places`, `MilnorFibres.EmbeddedRetract.embedded_retract`, `MilnorFibres.EmbeddedRetract.rank_two`, `MilnorFibres.EmbeddedRetract.first_part`, `MilnorFibres.RotationArcs.self_cone`, `MilnorFibres.RotationArcs.arc`.

The first part is stated for the homeomorphism `Ψ` of Theorem 3.5 and for every homeomorphism that commutes with `W` and `ζ` and maps rays to rays; `level_one` (1) is for every such homeomorphism, and `K1.Z3Per.thm_period` says that the `Ψ` of Theorem 3.5 is one.

The Lean statement, and every difference that a reading found:

`level_one`: `Main χ` is the conclusion of Theorem 1.1 at `m = 1`: a good form of degree `h + 2` exists, and for each good form `Q` of this degree and both signs `s` of the rotation the complex `CPF^(1)(W)` is `W × μ_D`-homotopy equivalent
to `{Q = 1}`. `level_one`: (1) the conditional theorem, with `Ψ` a homeomorphism of `V_C` that commutes with `W` and `ζ = exp(πi/(h+2))` and maps each open ray from `0` onto an open ray, and an invariant form
of degree `h + 2` with positive real part on `Ψ(C_1)` without `0`; (2) `Main χ` for rank at most two. `W` is finite and irreducible. `C_1` is `LEVONE.Cone χ 1`. There is NO cited hypothesis.
`red_all_free` and `unitProof_LEVELONER_free` are the texts of `red_all` and `unitProof_LEVELONER` of the library with the two hypotheses `CRGFIB.MilnorBouquet` and `CRGFIB.MilnorOrlik` removed and
`lvl_wedge` replaced by `lvl_wedge_free` (without the cited theorems, `Library/MilnorTools/FermatFibBouquet.lean`). Nothing else is changed.

`level_one_positive`: for `h ≥ 3`, integers `t, t'` with `t' - t = 1` or `h + 1`, and `a, b ≥ 0`: the printed formula for `Re f(a ζ^t e_t + b ζ^t' e_t')`, `c_0 = c_(h+2) = 2`, `c_j = c_(h+2-j)`, `c_j ≥ 0`,
`Re f ≥ 2a^(h+2) + 2b^(h+2)`, and `Re f > 0` if `(a,b) ≠ (0,0)`. A point is given by its coordinates `(z₁, z₂)`; `ev h t` is `e_t`, `ze h` is `ζ`, `c h j` is `c_j` (the binomial number with `j - 1` is `0` for
`j = 0`). `h ≥ 3` holds for each irreducible group of rank two. The sentence that each point of `C_1` has this form up to `W` is not stated here; the theorem for rank two is `LevelOneFree.level_one`.

`rank_two_steps`: for each irreducible `W` of rank two with a colouring `χ` there are the nodes `k, j` of the two colours, the vectors `e_t`, and the forms `z_1, z_2` as printed; `h ≥ 3`; `f` is a good form of degree `h+2`;
each point of `C_1 \ {0}` (`LEVONE.Cone χ 1`) has the printed form up to `W`; and `f` has the two printed values. `eta χ 1` is `ζ = exp(πi/(h+2))`; `rv v` is a vector `v ∈ V` as a point of `V_ℂ`;
`LINEZ.gC cs w` is the action of `w` on `V_ℂ`. The values hold for all real `a, b`. The order of the form is written `1 * h + 2`.
The vectors `e_0, e_1` ARE the fundamental weights; the print has positive multiples of them. The next steps of the remark, the formula for `Re f` and the bound, are the theorem
`LevelOneRankTwo.level_one_positive`, and the conclusion is `LevelOneFree.level_one`. No cited hypothesis.

`good_level_one`: a good form of degree `h+2` exists for each irreducible `W`.
`fan_level`: all clauses of Theorem 2.1, for every `m ≥ 1`, so for `m = 1`. `V_ℂ` is the real space of the pairs `(x, y) = x + iy`; `ray χ m false v` is `ρ_1(v)` and `ray χ m true v` is `ρ_2(v)`; `rotL θ` is the
multiplication by `exp(iθ)`; `cj` is conjugation; `cpfL cs χ m` is `Δ`; `S12 χ m false` is `S_1` and `S12 χ m true` is `S_2`. The map `fuR` is the INVERSE of the printed rotation `R`: so `ζρ_2(v) = ρ_1(Rv)` is stated as
`ζρ_2(fuR v) = ρ_1(v)`, and `S_2 = R⁻¹S_1` is `S_2 = fuR S_1`.
`fixed_level_one`: Theorem 2.2 for `m = 1`, for each subgroup `H` of `W × μ_D`: finitely many affine subspaces of dimension at most `s-1` cover the fixed set, this is the clause on the dimension; the fixed set is homotopy
equivalent to a wedge of `(D-1)^s` spheres of dimension `s-1`; it is empty for `s = 0`. `IsRot` says that the action of `W × μ_D` is the one of the paper.
No cited hypothesis.

`good_forms_level_one`: `surface`: for a Coxeter system of type `A_2` a real good form of degree 8 exists, and for EACH good form `Q` of degree 8: `{Q = 1}` is homeomorphic to `{P = 1}` by the coordinates of the two nodes; the curve
`P(x_0, x_1) - x_2^8` is homogeneous of degree 8 and its only singular point in `ℂ³` is `0`, so the plane curve is smooth; `(8-1)(8-2)/2 = 21`; the curve has 8 points with `x_2 = 0`; `49 = 2·21 + 8 - 1`, and `{Q = 1}` is
homotopy equivalent to a wedge of 49 circles.
LIMIT: `surface` does not state the genus; it states all that the formula "a smooth plane curve of degree `d` has genus `(d-1)(d-2)/2`" needs. `GenusOfSurface.genus_twentyone` states the genus 21, read as `H_1` free of the rank 42, and has no cited hypothesis: the rank `(d-1)(d-2)` is proved in `PlaneCurveHomology.curve_homology`.
`good_forms_level_one`: for each irreducible `W` a good form of degree `h+2` with real coefficients exists; this is Theorem 5.1 for `m = 1`. No cited hypothesis.

`LevelOnePlaces.places`: `W` is any irreducible Coxeter group with two nodes, `h = χ.order ≥ 3`, `m = 1`. `IsPl χ x` says that `x = (t, i)` is a place, `lv χ x = l_x`, `Cp χ st 1 x y` says that the labels of `x` and `y` are compatible, `st` is `i ↦ i*`. `L` is the function `z_1` on `V`; it is a bijection, so `e t` is THE vector with `z_1(e_t) = e^(πit/h)`.
In these coordinates the positive multiples of the print are `1`: `ω_k = e_0`, `ω_j = e_1` and `l_x = e_t`. The coordinate of the print may differ by a positive factor; then the multiple is this factor or its inverse.

The paragraph on a retraction at level one, for every `m ≥ 1` (the print has `m = 1`), with `C_1` the set `LEVONE.Cone χ m`:
`embedded_retract`: let an invariant form of the degree `D` have positive real part on `C_1` without `0`. (3): for each good form `P` with this property the set of the points `P(x)^(-1/D) x`, `x ∈ C_1` not `0`, is closed in `{P = 1}`, and `{P = 1}` retracts onto it by a strong deformation through `W × μ_D`-maps. (4): for each good form `Q` and both signs of the rotation there is a closed equivariant embedding of the complex into `{Q = 1}` whose image is such a retract.
`rank_two`: (4) for `m = 1` and rank at most two, without the hypothesis on a form.
`first_part`: the displayed formula for `ϱ_0`, `|β| ≤ π/D`. `arc`: the formula for `e^(iβ) x` and its first part for `0 ≤ β ≤ π/D`. `self_cone`: the vectors `ρ_1(v), ρ_2(v)`, `v ∈ A`, span a cone of the fan for each face `A`; so the pairs `(A,A)` occur.
The proof of `self_cone` uses `xi_fan` of the same file; the entry of (F1) in Appendix A has its text. No cited hypothesis.

Reader verdicts:

- `MilnorFibres.LevelOneFree.level_one`: WEAKER than the printed statement 9.3: The two main claims of the remark are given as printed (conditional claim for every rank; m=1 and n<=2 with no hypothesis), but two sentences are absent: good forms of degree h+2 exist also for n>=3, and the fan theorem and the fixed-complex theorem hold for m=1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneRankTwo.level_one_positive`: SAME as the printed statement 9.3: the displayed formula for Re f(x), the c_j, their symmetry and sign, and the lower bound, for h >= 3 and t'-t = 1 or h+1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneSteps.rank_two_steps`: WEAKER than the printed statement 9.3: Gives the good form, e_t, the normal form up to W and both values of f. Missing: l_x is a positive multiple of e_t; compatible if and only if t'-t is 1 or h+1; the expansion of Re f with the c_j; c_j>=0; Re f>=2a^(h+2)+2b^(h+2)>0; the equivalence for n=2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneFan.good_level_one`: SAME as the printed statement 9.3: Good forms of degree h+2 exist. Follows from `good_forms_level_one`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneFan.fan_level`: STRONGER than the printed statement 9.3: All parts of Theorem 2.1 (complete simplicial fan, different rays, faces, stability, the three formulas, S_1 and S_2=R^-1 S_1), for every m>=1, so also m=1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneFan.fixed_level_one`: SAME as the printed statement 9.3: Theorem 2.2 at m=1: dimension at most s-1, wedge of (D-1)^s spheres of dimension s-1, empty for s=0; the generator acts as R. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PuncturedSurface.good_forms_level_one`: STRONGER than the printed statement 9.3: The remark prints 'good forms exist'; `good_forms_level_one` adds real coefficients, so it is all of Theorem 5.1 at m=1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOnePlaces.places`: WEAKER, Remark 9.3, n = 2: Only the vectors e_t and the compatible places. Missing: the criterion for m = 1, the positive real part of f, and Theorem 1.1 for m = 1, n <= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `MilnorFibres.LevelOneFan.fan_level`: STRONGER than its part of the printed statement 9.3: every clause of Theorem 2.1 for all m >= 1, so for m = 1; it adds that no two rays are proportional. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneRankTwo.level_one_positive`: SAME as its part of the printed statement 9.3: the formula for Re f(x) and the c_j, c_0 = c_(h+2) = 2, the symmetry, c_j >= 0, the lower bound and the positivity, in both cases of t'-t. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneFree.level_one`: SAME as its part of the printed statement 9.3: the same hypothesis on Psi and on the invariant form and the same conclusion; it has no hypothesis for n <= 2. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneFan.good_level_one`: SAME as its part of the printed statement 9.3: good forms exist for m = 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOnePlaces.places`: SAME as its part of the printed statement 9.3: the vectors e_t, the weights at e_0 and e_1, l_x = e_t, and compatible if and only if t'-t is 1 or h+1 for t < t' <= t+h+1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneSteps.rank_two_steps`: SAME as its part of the printed statement 9.3: the good form, z_2 = conj z_1 on V, the form of the points of the cone up to W, and both values f(x). The positivity on the cone needs `level_one_positive` also. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LevelOneFan.fixed_level_one`: SAME as its part of the printed statement 9.3: Theorem 2.2 for m = 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PuncturedSurface.good_forms_level_one`: STRONGER than its part of the printed statement 9.3: a good form of degree h+2 with real coefficients. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.EmbeddedRetract.embedded_retract`: STRONGER than its part of the printed statement 9.3, a retraction at level one: both parts of the first two sentences, (3) and (4) of Theorem 4.1 with Psi = id, for every m >= 1; the form with positive real part is a hypothesis, as printed. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.EmbeddedRetract.rank_two`: SAME as its part of the printed statement 9.3, a retraction at level one: the sentence on n <= 2, for each good form of degree h+2 and both signs of the rotation. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.EmbeddedRetract.first_part`: STRONGER than its part of the printed statement 9.3, a retraction at level one: the displayed formula for |beta| <= pi/D, for every m >= 1. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.RotationArcs.self_cone`: STRONGER than its part of the printed statement 9.3, a retraction at level one: the pairs (A,A) occur, for each face A and every m >= 1. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.RotationArcs.arc`: WEAKER than the printed statement 9.3, a retraction at level one: the formula for beta >= 0, with both coefficients and their signs. Missing: beta < 0, which `MilnorFibres.EmbeddedRetract.first_part` has. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.


## Proposition 9.4

Printed text:

> Let $m=1$, and let $W$ be of type $B_n$ with $n\ge79$ or of type $D_n$ with $n\ge80$. Then no $W$-invariant form of degree $h+2$ has positive real part on $C_1\setminus\{0\}$. So for these groups the hypothesis of Remark 9.3 does not hold with $\Psi=\id$.

Status: proved. Lean: `LVONEID.no_form`.

In `ShortProofs/LevelOneIdentity.lean`:

```lean
theorem no_form :
    (∀ n : ℕ, 79 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (CoxeterMatrix.B n) W) (χ : F16.Bicolouring cs),
      ¬ ∃ f : MvPolynomial (Fin n) ℂ, LEVONE.IsInv cs (χ.order + 2) f ∧ ∀ z : Fin n → ℂ, z ∈ LEVONE.Cone χ 1 → z ≠ 0 → 0 < (eval z f).re) ∧
    (∀ n : ℕ, 80 ≤ n → ∀ (W : Type) [Group W] [Finite W] (cs : CoxeterSystem (TYPED.coxD n) W) (χ : F16.Bicolouring cs),
      ¬ ∃ f : MvPolynomial (Fin n) ℂ, LEVONE.IsInv cs (χ.order + 2) f ∧ ∀ z : Fin n → ℂ, z ∈ LEVONE.Cone χ 1 → z ≠ 0 → 0 < (eval z f).re)
```

Differences and notes:

- Reader: SAME as the first sentence. The Lean statement was read without its proof and compared with the printed text. The second sentence is not in the Lean statement; it follows at once, because for `Ψ = id` the set `K` is `C_1` without `0`.
- `LEVONE.Cone χ 1` is `C_1`, for the colouring `χ`. The statement is for both colourings. The coefficients of the form are complex. `TYPED.coxD n` is the Coxeter matrix of the diagram `D_n`.
- The Lean proof gets `e_(k+r+1) = -e_k` from the mesh relations at the last nodes of the diagram; the print gets it from `l_(x[1]) = -l_x`. There is no case check over a group, and no published theorem is a hypothesis.
- The smaller ranks are not treated.

## Theorem 9.5

Printed text:

> Let $W$ be of type $A_n$ $(n\geq1)$, $B_n$ $(n\ge2)$, $D_n$ $(n\ge4)$, $H_3$ or $I_2(k)$ $(k\ge3)$, with any two-colouring. Let $Q$ be a good form of degree $h+2$, and let $e^{2\pi\ii/(h+2)}$ act on $\CPF^{(1)}(W)$ as $R$ or as $R^{-1}$. Then $|\CPF^{(1)}(W)|$ and $\{Q=1\}$ are $W\times\mu_{h+2}$-homotopy equivalent.

Status: proved. Lean: `K1.LevelOneForms.level_one_types`.

In `ShortProofs/LevelOneTypes.lean`:

```lean
theorem level_one_types (hM : F16.IsIrreducible M) (χ : Bicolouring cs) (hT : PLZ1S.OddType B (THMRED.gramOf M)) :
    (∃ R, IsRl cs χ 1 R ∧ (∀ R', IsRl cs χ 1 R' → R' = R) ∧
      ∃ P : MvPolynomial B ℂ, P.IsHomogeneous (1 * χ.order + 2) ∧ (∀ (w : W) z, eval (LINEZ.gC cs w z) P = eval z P) ∧
        ∀ x ∈ Sig cs χ 1 R, x ≠ 0 → 0 < (eval x P).re) ∧
    MilnorFibres.LevelOneFree.Main χ
```

Differences and notes:

- Reader: SAME, as Theorem 8.1 at `m = 1` together with this theorem. The Lean statement was read without its proof and compared with the printed text.
- The first part of the Lean statement is Theorem 8.1 at `m = 1`, with the existence and uniqueness of the real structure. The second part, `MilnorFibres.LevelOneFree.Main χ`, says that a good form of degree `h + 2` exists, and that the complex and `{Q = 1}` are equivariantly homotopy equivalent for each good form `Q` and both signs of the rotation.
- The types are given by their Gram matrices with the standard numbering of the nodes. No published theorem is a hypothesis.
- That the complex is a deformation retract of the Milnor fibre is not stated, and the types `E_6`, `E_7`, `E_8`, `F_4` and `H_4` are not treated.

## Theorem 10.1

Printed text:

> Let $m\ge1$, $D=mh+2$ and $G=W\times\mu_D$. Let $d\ge4$, and suppose that $d\ge n+3$, or that $-1\notin W$ and $d\ge2n$. For each number $N$ there are a $d$-polytope $P$ with more than $N$ vertices and an isomorphism $s\colon G\to\Aut(P)$ with the following properties.
> \begin{enumerate}
> \item For each good form $Q$ of degree $D$ there is a homeomorphism $\Theta\colon\M(P)\to\{Q=1\}$ with $\Theta(s(g)c)=g\,\Theta(c)$ for all $g\in G$ and $c\in\M(P)$. It induces a homeomorphism $\M_0(P)\to\{Q=1\}/G$.
> \item Let $m\ge2$, let $G$ act on $\M(P)$ through $s$, and let $e^{2\pi\ii/D}$ act on $\CPF^{(m)}(W)$ as $R$ or as $R^{-1}$. Then $\M(P)$ and $|\CPF^{(m)}(W)|$ are $G$-homotopy equivalent.
> \end{enumerate}

Status: proved. Lean: `CONN.main`, `CONN.all_levels`.

The Lean statement, and every difference that a reading found:

`main`: `cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `DimOK cs d` is the hypothesis on `d`: `d ≥ n + 3`, or `-1 ∉ W` and `d ≥ 2n`.
`CONN.main` is both parts for `m ≥ 2`; `CONN.all_levels` (`KeptFacets.lean`) is part (1) for each `m ≥ 1`. The polytope and `s` are chosen before the form `Q`. `Θ₀` is the map that `Θ` induces on the quotients. `MILROT.CpfEquiv χ m a _ Y`: the realization of the complex with the action `a` and `Y` are `W × μ_D`-homotopy equivalent. `IsRot χ m b a`: `W` acts as in the paper and `e^{2πi/D}` as the rotation or as its inverse, for the two values of `b`. The Lean theorem also says that a good form exists. No published theorem is a hypothesis. Part (2) uses Theorem 1.1, whose proof goes by the types of `W` for odd `m`.

`all_levels`: As in `ShapeFibres.lean`, for each `m ≥ 1`.

Reader verdicts:

- `CONN.main`: WEAKER than the printed statement 10.1: The parts (1) and (2) for one polytope, m >= 2. Missing: part (1) at m = 1, which `CONN.all_levels` gives. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONN.all_levels`: WEAKER than the printed statement 10.1: Part (1) complete for m >= 1. Missing: part (2). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Text after Theorem 10.1

Printed text:

> If $-1\in W$, then $D$ is even and $(-1,-1)\in G$ acts on $\VC$ as the identity. Then $s(-1,-1)$ is an automorphism of $P$ other than $1$ that fixes each class of realizations.

Status: proved. Lean: `MilnorFibres.TrivialActions.minus_one_fixes`.

The Lean statement, and every difference that a reading found:

`minus_one_fixes`: `W` irreducible, `m ≥ 1`, `w` acts as `-1`. Then `D = m h + 2` is even, there is `ζ` in `μ_D` with `ζ = -1`, `(w,ζ)` is the identity on `V_C`, and for each polytope `v` with an isomorphism
`s : W × μ_D ≅ Aut(P)` and equivariant homeomorphisms of the classes with all good fibres (the conclusion of Theorem 10.1), `s(w,ζ) ≠ 1` and it fixes each class. `parabolic_trivial`: `x : ParP` is a polytope
as in Corollary 10.3 for a flat `X ≠ 0`; the four clauses are the four claims of the text. EXTRA CONDITION: `X ≠ 0`; for `X = 0` the fibre on `X_C` is empty, so there is no polytope. The first printed sentence
("the group ... contained in the face lattices") is a summary of the corollary and is not stated.

Reader verdicts:

- `MilnorFibres.TrivialActions.minus_one_fixes`: STRONGER than the claim after Theorem 10.1: D even, (-1,-1) acts as the identity, s(-1,-1) is not 1 and fixes each class; for each list of points with the property 10.1(1), not only a polytope. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Theorem 10.2

Printed text:

> Let $P$ be a polytope of dimension $d_0\ge4$ such that $G=\Aut(P)$ is isomorphic to a subgroup of $O(d_0)$. Let $\mathcal H$ be the set of the subgroups $H\ne1$ of $G$ with $\M(P)^H\ne\emptyset$, and let $N$ be a number. For $H\in\mathcal H$ let $\ell(H)$ be the largest length $s$ of a chain $1=H_0\subsetneq H_1\subsetneq\dots\subsetneq H_s=H$ of subgroups. For all $H\in\mathcal H$ there are polytopes $P_H$ of dimension $d_0+\ell(H)\le d_0+\lfloor\log_2|H|\rfloor$ with more than $N$ vertices, isomorphisms $s_H\colon N_G(H)\to\Aut(P_H)$ and closed embeddings $\rho_H\colon\M(P_H)\to\M(P)$ with the image $\M(P)^H$, such that the following holds.
>
> (1) $\rho_H(s_H(u)c)=u\,\rho_H(c)$ for $u\in N_G(H)$ and $c\in\M(P_H)$.
>
> (2) For each $g\in G$ the polytope $P_H$ has a marked face of the type of $P$ with the restriction map $c\mapsto g^{-1}\rho_H(c)$.
>
> (3) For each $K\in\mathcal H$ and each $g\in G$ such that $gKg^{-1}$ is a proper subgroup of $H$, the polytope $P_H$ has a marked face of the type of $P_K$ whose restriction map $r$ satisfies $\rho_K(r(c))=g^{-1}\rho_H(c)$.
>
> (4) The vertex lists of all these marked faces of $P_H$ are pairwise disjoint, and $s_H(u)$ carries the marked face that belongs to $g$ in (2) or to $(K,g)$ in (3) to the one that belongs to $ug$ or to $(K,ug)$.

Status: proved. Lean: `CONN.subgroup_diagram`, `CONN.nodes`, `CONN.Small.marked_small`, `CONN.Small.Family.marked_three`.

The Lean statement, and every difference that a reading found:

`subgroup_diagram`: The hypothesis is the printed one: `Aut(P)` is isomorphic to a subgroup of `O(r)`, `r = d_0`; `r ≥ 3` is enough. The conclusion is that of `CONN.nodes` and is explained in `FixedSetDiagram.lean`.

`nodes`: `q` is the polytope `P`, `r = d_0` its dimension; here `r ≥ 3` is enough. `Sb q` is the set of the subgroups `K ≠ 1` of `Aut(P)` that fix a class. `Nod N K` is a polytope `P_K` of dimension `r + |K| - 1` with more than `N` vertices, the isomorphism `s : N(K) → Aut(P_K)`, and the closed embedding `res` with the image `M(P)^K` and `res(s(g)c) = g res(c)`: this is part (1).
`Fcs` has the parts (2) to (4): the marked faces `e0 g` of the type of `P` with the restriction maps `c ↦ g⁻¹ res(c)`; the marked faces `e H a` of the type of `P_H` with `res_H ∘ ρ = a⁻¹ res_K`; all these vertex lists are pairwise disjoint, and `s(n)` carries the face of `g` to that of `ng`.
`CONN.nodes` has as hypothesis that `Aut(P)` is a group of isometries without reflections in each dimension above `r`. `CONN.subgroup_diagram` (`KeptFacets.lean`) has the printed hypothesis that `Aut(P)` is isomorphic to a subgroup of `O(d_0)`. No published theorem is a hypothesis.

`Small.marked_small` has the printed dimension `d_0 + ℓ(H)`; the other two theorems have the larger dimension `d_0 + |H| - 1`. `marked_small` is Theorem 10.2. `q` is a polytope in dimension `r = d_0 >= 4` whose group of automorphisms embeds in `O(r)`; `Sb q` is the type of the subgroups `K != 1` of this group with `M(q)^K` not empty; `Nod N δ K` is a polytope in dimension `r + δ K` with more than `N` vertices, with the shape space `M(q)^K` (closed embedding `res` with this image) and the group `N(K)`, equivariantly; `Fcs` lists the marked faces with their restriction maps, their disjointness and the action of `N(K)` on them, as in `CONN.subgroup_diagram`. Here `δ K = len K`, the largest length of a strict chain from `1` to `K`. The second part says `1 <= l(K)` and `d_0 + l(K) <= d_0 + floor(log_2 |K|)`.
`parabolic_small` is Corollary 10.3: the statement of `CONN.parabolic` with one more clause, `dim P_X = d_0 + codim X` for each `X`.

`Small.Family.marked_three` has the same statement for `d_0 ≥ 3`.

DIFFERENCES. `Sb q` is the printed set of the subgroups `H != 1` with `M(P)^H` not empty. The hypotheses are those of `CONN.subgroup_diagram` and `CONN.parabolic`.

Reader verdicts:

- `CONN.subgroup_diagram`: STRONGER than the printed statement 10.2: All of (1) to (4) with the larger dimension d_0 + |H| - 1; P may have the dimension 3 also. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONN.nodes`: STRONGER than the printed statement 10.2: The conclusion of `CONN.subgroup_diagram`, with the larger dimension d_0 + |H| - 1, under a weaker hypothesis on the embedding of the group (any larger dimension, no reflections). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONN.Small.marked_small`: SAME, Theorem 10.2: The same hypotheses, the same index set, the parts (1) to (4) complete, the dimension d_0 + l(H), and d_0 + l(H) <= d_0 + floor(log_2 |H|). Extra: a regularity clause and l(H) >= 1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONN.Small.Family.marked_three`: STRONGER, Theorem 10.2: All of the printed theorem, and from d_0 = 3 on (printed: d_0 >= 4). It adds a clause on the regularity of the closed embeddings. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `CONN.subgroup_diagram`: WEAKER than the printed statement 10.2: parts (1) to (4), also for a polytope of dimension 3, but the dimension of P_H is d_0 + |H| - 1 and not the printed d_0 + l(H), and the two numbers differ in general. This is a correction of the line above. `CONN.Small.marked_small` has the printed dimension. This is a later reading, against the present printed text; the proof was not read.
- `CONN.nodes`: WEAKER than the printed statement 10.2: as `CONN.subgroup_diagram`, with another hypothesis on the group: the dimension d_0 + l(H) is missing. This is a correction of the line above. `CONN.Small.marked_small` has the printed dimension. This is a later reading, against the present printed text; the proof was not read.


## Text after Theorem 10.2

Printed text:

> Theorem 10.2 applies to the polytopes of Theorem 10.1 of dimension $d_0=d$. For them $\M(P_H)$ is homeomorphic to the set $\{Q=1\}^H$ of the fixed points of $H$ in the Milnor fibre, and for $m\ge2$ it is homotopy equivalent to $|\CPF^{(m)}(W)|^H$.

Status: proved. Lean: `CONN.fibre_diagram`, `CONN.Small.fixed_shapes`.

`fibre_diagram` does not say that `M(P_H)` is homeomorphic to `{Q = 1}^H`; `fixed_shapes` says it, and also the homotopy equivalence for `m ≥ 2`.

The Lean statement, and every difference that a reading found:

`cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `q` is any polytope of dimension `d_1 ≥ 4` with an isomorphism `s₁ : W × μ_D → Aut(q)`, and `X` is any space with an action that is `W × μ_D`-homotopy equivalent to `M(q)`. By Theorem 10.1 the Milnor fibre and, for `m ≥ 2`, the complex are such spaces. `Sb`, `Nod` and `Fcs` are explained in `FixedSetDiagram.lean`.

Reader verdicts:

- `CONN.fibre_diagram`: WEAKER, the text after Theorem 10.2: The homotopy equivalence with the fixed complex is there. Missing in the statement: M(P_H) is homeomorphic to {Q=1}^H; this follows from the embedding in this theorem and the homeomorphism of Theorem 10.1. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONN.Small.fixed_shapes`: SAME, the text after Theorem 10.2: M(P_H) is homeomorphic to {Q=1}^H for each good Q, and for m >= 2 homotopy equivalent to the fixed set of the complex. It is stated for the polytopes P and P_H that it constructs. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Text after Theorem 10.2: the second marked face

Printed text:

> If $K\ne1$ is a proper subgroup of $H$, then $P_H$ has a marked face of the type of $P_K$, and $P_K$ has one of the type of $P$. This gives a face of $P_H$ of the type of $P$, but by (4) it is not one of the faces in (2), although for a suitable $g$ the restriction maps are the same.

Status: proved. Lean: `MilnorFibres.MarkedFaceText.second_face`, `MilnorFibres.MarkedFaceText.second_face_one`, `MilnorFibres.MarkedFaceText.res_comp`.

The Lean statement, and every difference that a reading found:

`Sb q`, `Nod`, `Fcs` are the data of Theorem 10.2 (`CONN.nodes`, `CONN.subgroup_diagram`): `Fcs N H (fun H _ => x H) (x H)` holds the marked faces of the polytope of `H`. In Lean `K` is the smaller subgroup and `a` an automorphism with `a K a⁻¹ ≤ H`; the text is the case `a = 1` (`second_face_one`, for each proper subgroup `K ≠ 1` of `H`).
`second_face`: the composite list is a marked face of the type of `P` with a restriction map; the map is equal to that of the face `e0 (a g)` of (2); and its vertex set is not that of any face `e0 g'` of (2), and is even disjoint from it. Hypotheses: `P` is a polytope with a finite vertex list.

Reader verdicts:

- `MilnorFibres.MarkedFaceText.second_face`: STRONGER, the text after Theorem 10.2: For every pair (K,a) and every g, not one face; same restriction map as a listed face and disjoint from all listed faces; the polytopes of Theorem 10.2 are the hypothesis, as in the text. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.MarkedFaceText.second_face_one`: SAME, the text after Theorem 10.2: For K < H the face of the type of P through P_K is none of the faces in (2), and one of those has the same restriction map; the polytopes of Theorem 10.2 are the hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.MarkedFaceText.res_comp`: WEAKER, the text after Theorem 10.2 (one step): One step only: a face of a face has the composite restriction map. Missing: the comparison with the listed faces, which `second_face` and `second_face_one` give. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Corollary 10.3

Printed text:

> Let $P$ be a polytope of dimension $d$ as in Theorem 10.1 for a level $m\ge2$, and identify $\M(P)$ with the Milnor fibre $\{Q=1\}$ of a good form $Q$. For each nonzero proper flat $X\subset V$ let $W_X$ be its pointwise stabiliser in $W$. There are polytopes $P_X$ of dimension $d+\codim X$ with the following properties.
>
> (1) The group $\Aut(P_X)$ is isomorphic to $N_W(W_X)\times\mu_D$, and $\M(P_X)$ is equivariantly homeomorphic to the Milnor fibre $\{Q|_{X_\C}=1\}$ and homotopy equivalent to $|\CPF^{(m)}(W)|^{W_X}$.
>
> (2) $P_X$ has a marked face of the type of $P$ whose restriction map is the inclusion $\{Q|_{X_\C}=1\}\subset\{Q=1\}$.
>
> (3) If $X'$ is a proper flat with $X\subsetneq X'$, then $P_X$ has a marked face of the type of $P_{X'}$ whose restriction map is the inclusion $\{Q|_{X_\C}=1\}\subset\{Q|_{X'_\C}=1\}$.

Status: proved. Lean: `CONN.parabolic`, `CONN.Small.parabolic_small`.

The Lean statement, and every difference that a reading found:

`cs` is the Coxeter system of the finite irreducible group `W`, `B` the set of its simple reflections, `B → ℂ` is `V_ℂ` in the basis of the simple roots, `n = card B`, `h = χ.order` for the two-colouring `χ`. `MILROT.GG cs D` is `W × μ_D` with `(w,ζ)z = ζ·wz`. `MILROT.IsGood cs D Q`: `Q` is homogeneous of degree `D`, `W`-invariant, and `0` is its only critical point. `hQ.Lev` is `{Q = 1}` with its topology and action.
`IsPolytope v`: `v` is the list of the vertices of a `d`-polytope. `Cls v` is `M(P)` and `Cls0 v` is `M_0(P)`, with the quotient topologies; `combAut v` is `Aut(P)`, which acts on `Cls v` by the change of names. `P` is any polytope of dimension `d_1 ≥ 4` (with the hypothesis of Theorem 10.1 on the dimension) with an isomorphism `s₁ : W × μ_D → Aut(P)` and an equivariant homeomorphism `Θ : M(P) → {Q = 1}`, `D = mh + 2`, `m ≥ 2`; Theorem 10.1 gives such polytopes. `Fl cs` is the set of the intersections `X ≠ 0, V` of mirrors, `WX` the pointwise stabilizer, `ParP` the polytope `P_X` with `Aut(P_X) = N_W(W_X) × μ_D` and the equivariant homeomorphism `Φ_X : M(P_X) → {Q|X_ℂ = 1}`.
The three clauses are the homotopy equivalence with the fixed set in the complex, for both signs of the rotation, and the two kinds of marked faces, whose restriction maps are the inclusions in the coordinates `Θ` and `Φ_X`. No published theorem is a hypothesis; the homotopy equivalence uses Theorem 1.1.

`Small.parabolic_small` is the statement of `CONN.parabolic` with the printed dimension `d + codim X` of `P_X`.

Reader verdicts:

- `CONN.parabolic`: SAME as the printed statement 10.3: All three parts, for each polytope with the data of 10.1, but with no statement on the dimension; `CONN.Small.parabolic_small` has the dimension. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `CONN.Small.parabolic_small`: SAME, Corollary 10.3: The parts (1) to (3) complete, for each flat X other than 0 and V, in the dimension d + codim X; P and its identification with the Milnor fibre are hypotheses, as in the corollary (they come from Theorem 10.1). Extra: more than N vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `CONN.parabolic`: WEAKER than the printed statement 10.3: parts (1) to (3) without the dimension d + codim X of P_X, which `CONN.Small.parabolic_small` has. This is a later reading, against the present printed text; the proof was not read.
- `CONN.Small.parabolic_small`: SAME as the printed statement 10.3: parts (1) to (3) with the dimension d + codim X, for each nonzero proper flat; also more than N vertices. This is a later reading, against the present printed text; the proof was not read.


## Text after Corollary 10.3

Printed text:

> The subgroup $W_X$ acts trivially on $\M(P_X)$. The elements $(w,z)$ of the group that act trivially are those for which $w$ is the scalar $z^{-1}$ on $X$, so $z=\pm1$, and $W_X\times1$ has index one or two in this subgroup.

Status: proved. Lean: `MilnorFibres.TrivialActions.parabolic_trivial`.

The Lean statement, and every difference that a reading found:

`minus_one_fixes`: `W` irreducible, `m ≥ 1`, `w` acts as `-1`. Then `D = m h + 2` is even, there is `ζ` in `μ_D` with `ζ = -1`, `(w,ζ)` is the identity on `V_C`, and for each polytope `v` with an isomorphism
`s : W × μ_D ≅ Aut(P)` and equivariant homeomorphisms of the classes with all good fibres (the conclusion of Theorem 10.1), `s(w,ζ) ≠ 1` and it fixes each class. `parabolic_trivial`: `x : ParP` is a polytope
as in Corollary 10.3 for a flat `X ≠ 0`; the four clauses are the four claims of the text. EXTRA CONDITION: `X ≠ 0`; for `X = 0` the fibre on `X_C` is empty, so there is no polytope. The first printed sentence
("the group ... contained in the face lattices") is a summary of the corollary and is not stated.

Reader verdicts:

- `MilnorFibres.TrivialActions.parabolic_trivial`: STRONGER than the claim after Corollary 10.3: all printed clauses, with W_X x 1 contained in the subgroup that acts trivially and index 1 or 2; X = V and each degree D >= 1 allowed; P_X is given data, as from 10.3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Example 10.4

Printed text:

> Let $W=\mathfrak S_3$ and $m=2$ as in Example 1.3. Then $n=2$, $-1\notin W$ and $D=8$. By Theorem 10.1 there is a $4$-polytope $P$ with exactly $48$ automorphisms, $\Aut(P)\cong\mathfrak S_3\times\mu_8$, whose shape space $\M(P)$ is the surface of genus $21$ with $8$ punctures (Example 1.3), up to homeomorphism. The graph $\CPF^{(2)}(\mathfrak S_3)$ is equivariantly homotopy equivalent to it. The space $\M_0(P)$ is an open annulus: with the coordinate $t$ of Example 1.3 it is the quotient by $\mathfrak S_3$ of the sphere without the $8$ zeros of the form, which are two orbits, and the quotient of the sphere is a sphere.
>
> A subgroup $H\ne1$ has fixed points in the surface only if it is generated by $(r,1)$ or $(r,-1)$ for a reflection $r$. Indeed $(w,z)$ fixes a point other than $0$ if and only if $z^{-1}$ is an eigenvalue of $w$, the eigenvalues of the rotations of order three are not in $\mu_8$, and the product of two different reflections is such a rotation. For each of the six subgroups the fixed space is a line, on which the form is a multiple of the eighth power of a coordinate. So there are $8$ fixed points. The normaliser is $\{1,r\}\times\mu_8$ with $16$ elements, and it permutes the $8$ points transitively. Hence Theorem 10.2 gives a $5$-polytope $P_H$ with a facet of the type of $P$, with exactly $16$ automorphisms, and with exactly $8$ classes of realizations with names and one class without names. The restriction to the facet takes the $8$ classes to the $8$ points of the surface that $H$ fixes.

Status: proved. Lean: `MilnorFibres.TypeATwo.example_shapes`, `MilnorFibres.SphereQuotient.annulus_over_sphere`, `MilnorFibres.PuncturedSurface.surface`, `MilnorFibres.GenusOfSurface.genus_twentyone`, `MilnorFibres.ShapeQuotientSphere.shape_quotient`, `MilnorFibres.ClosedSurface.closed_surface`, `MilnorFibres.OnePolytope.one_polytope`, `MilnorFibres.TypeATwo.isRefl_iff`, `MilnorFibres.TypeATwo.rf_rf`, `MilnorFibres.TypeATwo.product_of_two_reflections`, `MilnorFibres.TypeATwo.fix_type`.

Hypotheses: none

The Lean statement, and every difference that a reading found:

`example_shapes`: `W` is any group with a Coxeter system of type `A_2` (two nodes `a, b`, `M a b = 3`), so `|W| = 6`; `-1` is not in `W`; `D = 2h + 2 = 8`. For each `N` there is a 4-polytope with more than `N` vertices and the
clauses of the text in their order (see the comments in `Statement`): 48 automorphisms, `Aut(P) ≅ W × μ_8`, `M(P) ≅ {Q = 1}` equivariantly for each good form `Q`, the equivalence with the complex, `M_0(P)` is an open annulus
`{1 < |s| < 2}`, the six subgroups, the line and the eighth power, 8 fixed points, the normalizer with 16 elements and its transitive action, and the 5-polytope with a facet of the type of `P`, 16 automorphisms, 8 classes
with names, one class without names, and the restriction map. NOT RESTATED: that `{Q = 1}` is the surface of genus 21 with 8 punctures (this is Example 1.3). The way to the annulus over the sphere
`P^1/S_3` is a step of the proof, not a clause.

`annulus_over_sphere`: for a Coxeter system of type `A_2` with the nodes `a, b`: the action `sphereAct` of `W` on `ℂ ∪ {∞}` (`OnePoint ℂ`) agrees with the action on `V_ℂ` through `z ↦ z_1/z_2`; `T` gives the coordinates
`(z_1, z_2)`; `Q0 a b` is a good form of degree 8, its zeros are the set `Zer` of 8 points, and `Zer` is the union of two disjoint orbits; sphere`/W` is homeomorphic to `ℂ ∪ {∞}`, and this is homeomorphic to the unit
sphere in `ℝ³`; `{Q0 = 1}/(W × μ_8)` is homeomorphic to the quotient by `W` of the sphere without `Zer`, by the map `z ↦ z_1/z_2`; this quotient is homeomorphic to the open annulus `Ann`.
LINK: `M_0(P)` is `{Q = 1}/(W × μ_8)`, by the theorem `TypeATwo.example_shapes` of the file `ShapesOfSThree`. This file uses the form `Q0` of Example 1.3. No cited hypothesis.

`surface`: for a Coxeter system of type `A_2` a real good form of degree 8 exists, and for EACH good form `Q` of degree 8: `{Q = 1}` is homeomorphic to `{P = 1}` by the coordinates of the two nodes; the curve
`P(x_0, x_1) - x_2^8` is homogeneous of degree 8 and its only singular point in `ℂ³` is `0`, so the plane curve is smooth; `(8-1)(8-2)/2 = 21`; the curve has 8 points with `x_2 = 0`; `49 = 2·21 + 8 - 1`, and `{Q = 1}` is
homotopy equivalent to a wedge of 49 circles.
LIMIT: `surface` does not state the genus; it states all that the formula "a smooth plane curve of degree `d` has genus `(d-1)(d-2)/2`" needs. `GenusOfSurface.genus_twentyone` states the genus 21, read as `H_1` free of the rank 42, and has no cited hypothesis: the rank `(d-1)(d-2)` is proved in `PlaneCurveHomology.curve_homology`.
`good_forms_level_one`: for each irreducible `W` a good form of degree `h+2` with real coefficients exists; this is Theorem 5.1 for `m = 1`. No cited hypothesis.

`genus_twentyone`: let `cs` be a Coxeter system of type `A_2` (two nodes, `m_ab = 3`), so `W = S_3`. A good form of degree 8 exists, and for EACH good form `Q` of degree 8 there is a topological embedding `j` of `{Q = 1}` in the complex
projective plane (Mathlib: `ℙ ℂ (Fin 3 → ℂ)` with the quotient topology), `j(z) = [z_a : z_b : 1]`, such that the closure of the image is the zero set of the form `P(x_0, x_1) - x_2^8`, which is homogeneous of degree 8 and has no singular
point; the closure is compact and connected and has the genus 21; and `{Q = 1}` is the closure without its points on the line `x_2 = 0`, which are 8 points. `P` is `Q` with the variables of the two nodes named `0` and `1`.
`HasGenus T g`: the first singular homology of `T` with integral coefficients (Mathlib) is free of the rank `2g`. For a closed connected orientable surface this is the genus (Hatcher, Algebraic Topology, Example 2.36: `H_1(M_g) = ℤ^(2g)`).
No cited theorem: `H_1` of the curve `P(x_0, x_1) = x_2^d`, for a form `P` of degree `d ≥ 2` whose only critical point is `0`, is free of the rank `(d-1)(d-2)` by `PlaneCurveHomology.curve_homology`. The paper cites the degree-genus formula: N. Hitchin, Algebraic Curves (Oxford, B3b course 2009), Theorem 23, the genus is `(d-1)(d-2)/2`.
`F` is smooth if its partial derivatives have no common zero but `0`; for a form of degree `d ≥ 1` this is the condition of the source, by the formula of Euler.
LIMITS. Lean does not state that the curve is a closed orientable surface, as a manifold statement; it states smooth, compact, connected and the rank of `H_1`. `M(P)` for the polytope `P` is stated as `{Q = 1}` in the module `ShapesOfSThree` (`MilnorFibres.TypeATwo.example_shapes`).
All steps of the proof are proved in Lean.

`ShapeQuotientSphere.shape_quotient`: `W` is any group with a Coxeter system with two nodes `a`, `b` and `M a b = 3`, so `W ≅ S_3`. `combAut v` is the group of the automorphisms of the face lattice of the polytope with the vertex list `v`; `Cls v` is `M(P)`, `Cls0 v` is `M_0(P)`, `cl w` and `cl0 w` are the classes of a realization `w`. `T hB hab z` is the pair `(z_1, z_2)`,
`Zer` the set of the 8 zeros in `ℂ ∪ {∞}`, `SQ hB hab cs Zerᶜ` the quotient by `W` of the sphere without `Zer`, `Ann` the open annulus. One theorem now has the polytope, its 48 automorphisms and the homeomorphism of `M_0(P)` itself with this quotient, given by the coordinate `t`. That the zeros are two orbits and that the quotient of the sphere is a sphere
is `MilnorFibres.SphereQuotient.annulus_over_sphere`, for the same objects.

`ClosedSurface.closed_surface`: see Example 1.3.

`OnePolytope.one_polytope`: ONE polytope `P` with all clauses of the example, for each lower bound `N` of the number of its vertices: 48 automorphisms, `Aut(P) ≅ W × μ_8`, `M(P) ≅ {Q = 1}` equivariantly for each good form `Q`, the closed surface of genus 21 without 8 points, the equivalence with the complex, `M_0(P)` as the quotient by `W` of the sphere without the 8 zeros by the coordinate `t`, the open annulus, the two orbits, the sphere as the quotient, the six subgroups, the 8 fixed points, the normalizer, and `P_H` with its restriction map. No clause has a cited hypothesis.
The printed reasons for the fixed points, in the coordinates `T` of the module TypeATwo: `isRefl_iff`: the reflections are the elements that act as `(z_1, z_2) ↦ (ξ z_2, ξ⁻¹ z_1)`, `ξ³ = 1`; `rf_rf`: the product of the reflections with `ξ` and `η` acts as the rotation `(ξη⁻¹ z_1, ξ⁻¹η z_2)`; `fix_type`: if `ζ⁸ = 1` and `(w, ζ)` fixes a point other than `0`, then `(w, ζ) = 1` or `w` is a reflection and `ζ = ±1`. So no rotation of order three has an eigenvalue in `μ_8`. That `(w, ζ)` fixes `x` if and only if `w x = ζ⁻¹ x` is the definition of the action and has no theorem of its own.

`product_of_two_reflections`: the product `r r'` of two different reflections of `W` has the order three, and in the coordinates `T` it acts as the rotation `(z_1, z_2) ↦ (ε z_1, ε⁻¹ z_2)` with `ε³ = 1`, `ε ≠ 1`. A reflection is a conjugate of a simple reflection. No cited hypothesis.

Coverage of the printed text by all theorems of this entry: all results of the example have a theorem, for one polytope. Of the printed reasons, "the product of two different reflections is such a rotation" is `product_of_two_reflections`, and `fix_type` gives that no rotation of order three has an eigenvalue in `μ_8`. That each point of the line is fixed, and the clause on a subgroup $H$, which the readings of `fix_type` name as missing there, are in `example_shapes` and `one_polytope`. The genus 21 is proved here; the paper cites the formula for the genus in Example 1.3.

Reader verdicts:

- `MilnorFibres.TypeATwo.example_shapes`: WEAKER than the printed statement 10.4: missing: the surface has genus 21 with 8 punctures; the annulus as the quotient by S_3 of the sphere without the 8 zeros (two orbits), and that the quotient of the sphere is a sphere. The other results are there. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.SphereQuotient.annulus_over_sphere`: WEAKER than the printed statement 10.4: The annulus, the coordinate t, the 8 zeros in two orbits and the sphere quotient are all there for {Q0=1}/G, Q0 a multiple of the form of Example 1.3. Missing: M_0(P) itself, that is its homeomorphism to {Q0=1}/G. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PuncturedSurface.surface`: WEAKER than the printed statement 10.4: Gives a nonsingular plane curve of degree 8, 8 zeros and a wedge of 49 circles. Missing: genus 21 (only a numeral equation) and that the fibre is the curve minus 8 points; the polytope P and M(P) do not occur. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GenusOfSurface.genus_twentyone`: WEAKER than the printed statement 10.4: Gives only the clause "genus 21 with 8 punctures", for {Q=1}, with genus read as H_1 free of rank 42; absent: the polytope P and M(P), Aut(P), the graph equivalence, the annulus M_0(P), and the whole second paragraph. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.ShapeQuotientSphere.shape_quotient`: WEAKER than the printed statement 10.4: Gives the 4-polytope, 48 automorphisms, M(P) = the fibre, M_0(P) = open annulus with coordinate t. Missing: genus 21 and 8 punctures, the whole second paragraph (the six subgroups, 8 fixed points, the 5-polytope with 16 automorphisms and 8 classes). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ClosedSurface.closed_surface`: WEAKER than the printed statement 10.4: Only "genus 21 with 8 punctures". Missing: all statements on polytopes, the annulus, the subgroups H. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.OnePolytope.one_polytope`: WEAKER than Example 10.4. All results are there. Missing: the three printed reasons for the fixed points. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. The reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.TypeATwo.isRefl_iff`: see the entry of Example 1.3.
- `MilnorFibres.TypeATwo.rf_rf`: WEAKER than the printed statement 10.4: Given: if w, w' act as reflections with xi, eta, then ww' acts as (x, y) -> (xi/eta x, eta/xi y). Missing: for two different reflections this rotation has the order three (xi/eta is a cube root of 1 and not 1). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.TypeATwo.product_of_two_reflections`: SAME as the clause "the product of two different reflections is such a rotation" (order three) of 10.4. It also gives the diagonal form (e, 1/e) with e^3 = 1 and e not 1. The clause on the eigenvalues and mu_8 is not stated in it, but it follows at once. The Lean statement and its definitions were read alone, without the proof, and then compared with the printed text.
- `MilnorFibres.TypeATwo.fix_type`: WEAKER than the printed statement 10.4: Given: if zeta^8 = 1 and (w, zeta) fixes z not 0, then (w, zeta) = (1, 1), or w acts as a reflection, zeta = 1 or -1 and z is on the line z_1 = zeta xi z_2; so no rotation of order three has an eigenvalue in mu_8. Missing: the converse (each point of the line is fixed), the statement for a subgroup H, and the rest of the example. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Second reading, by a separate AI reader, against the printed text:

- `MilnorFibres.PuncturedSurface.surface`: WEAKER than its part of the printed statement 10.4. Missing: that the fibre is a surface of genus 21 with 8 punctures; 21 is arithmetic only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.SphereQuotient.annulus_over_sphere`: SAME as its part of the printed statement 10.4: the 8 zeros are two orbits, the quotient of the sphere is a sphere, and without the zeros it is an open annulus, by the coordinate t, for the form of Example 1.3. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ClosedSurface.closed_surface`: SAME as its part of the printed statement 10.4: a compact connected oriented surface with H_1 of rank 42, without 8 points. It is relative to the cited degree-genus formula. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. Note of 30 December 2026: the reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.TypeATwo.example_shapes`: SAME as its part of the printed statement 10.4: all clauses on P, M(P), the complex, the annulus, the subgroups, the fixed points, the normalizer and P_H. The genus and the description of M_0(P) by t are not in it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.GenusOfSurface.genus_twentyone`: WEAKER than its part of the printed statement 10.4. Missing: that the closure is a surface; `closed_surface` has this. It is relative to the cited degree-genus formula. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text. Note of 30 December 2026: the reading was of the earlier statement, which had the degree-genus formula as a hypothesis; the case that is needed is now proved, and the rest of the statement did not change.
- `MilnorFibres.ShapeQuotientSphere.shape_quotient`: SAME as its part of the printed statement 10.4: M_0(P) is the quotient by S_3 of the sphere without the 8 zeros, by the coordinate t, and an open annulus. Its polytope is not said to be that of `example_shapes`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Proposition 10.5

Printed text:

> Let $P$ be a polytope with a marked facet $e$ of the type of $F$, and let $A$ be a subgroup of $\Aut(P)$ that preserves the set of the vertices of $e$. Then there is an injective homomorphism $\beta\colon A\to\Aut(F)$ such that $a\in A$ takes the vertex $i$ of the list $e$ to its vertex $\beta(a)i$, and $\res_e(ac)=\beta(a)\res_e(c)$ for all $c\in\M(P)$.

Status: proved. Lean: `CONN.kept`.

The Lean statement, and every difference that a reading found:

`v` is a polytope of dimension `r + 1` and `q` is the type `F` of dimension `r`, so the marked face is a facet. `IsRes q v e res`: in each realization of `v` the list `e` is the list of the vertices of a face that is projectively a realization of `q`, and `res` takes the class of the realization to the class of this face. `A` is a subgroup of `Aut(P)` that carries each vertex of `e` to a vertex of `e`.

Reader verdicts:

- `CONN.kept`: SAME as the printed statement 10.5: The injective homomorphism with both formulas; facet = one dimension less. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Text after Proposition 10.5

Printed text:

> Let $K$ be the subgroup of $N_G(H)$ that acts trivially on $\M(P)^H$. Suppose that a polytope has the shape space $\M(P)^H$ with the group $N_G(H)/K$, and that this group preserves a marked facet of the type of $P$ whose restriction map is the inclusion into $\M(P)$. Then $\beta$ takes each element of $N_G(H)/K$ to an element of $G$ that acts on $\M(P)^H$ in the same way, so the action of $N_G(H)/K$ must lift to a homomorphism to $G$.

Status: proved. Lean: `MilnorFibres.MarkedFaceText.lift_quotient`, `MilnorFibres.MarkedFaceText.lift_action`.

The Lean statement, and every difference that a reading found:

`v` is a polytope of dimension `r + 1`, so the marked face `e` of the type of the `r`-polytope `q` is a facet. `N` is any group (in the text `N_G(H)/K`) that acts on the fixed set `F` of `H` in `M(q)`, `s : N ≃* Aut(v)` and `θ` is a homeomorphism of the shape space `M(v)` with `F` that is equivariant. `kept` says that each automorphism keeps the vertex set of `e`.
"Whose restriction map is the inclusion": `res c` is the point `θ c` of `M(q)`. The conclusion is a homomorphism `β : N → Aut(q)` with `β(n) x = n x` for each `x` in `F`; it is also injective. `lift_quotient` is the printed case `N = N_G(H)/K`, with the action on `F` induced from `N_G(H)`: there is a homomorphism `β` with `β(class of n) x = n x` for each `n` in `N_G(H)` and `x` in `F`.

Reader verdicts:

- `MilnorFibres.MarkedFaceText.lift_quotient`: SAME, the text after Proposition 10.5: A polytope with shape space Fix(H), group N(H)/K and a kept facet gives a homomorphism N(H)/K -> G that acts on Fix(H) in the same way; the data are hypotheses in the text too. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.MarkedFaceText.lift_action`: STRONGER, the text after Proposition 10.5 (the general statement): Any group N' and any set of classes; also gives the formula on the vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Example 10.6

Printed text:

> There are a $4$-polytope $P$ with $\Aut(P)$ cyclic of order four and a subgroup $H$ of order two with $\M(P)^H\ne\emptyset$ such that no polytope has the properties just described. Let a generator $g$ of the cyclic group $C_4$ act on the unit sphere $S^3$ of $\C^2$ by $(z,w)\mapsto(-z,\ii w)$. In real coordinates $S^3$ is a basic set and the action is by polynomial maps with rational coefficients. The group $C_4$ embeds in $O(3)$ as a group of rotations. Hence [Projective realization spaces of unlabeled polytopes and equivariant universality, Theorem C] gives a $4$-polytope $P$ with $\Aut(P)\cong C_4$ and an equivariant homeomorphism $\M(P)\to S^3$. Let $H$ be generated by $g^2$, which acts by $(z,w)\mapsto(z,-w)$. Then $\M(P)^H$ is the circle $w=0$, on which $g$ acts by $z\mapsto-z$. So $K=H$, and $N_G(H)/K$ has order two and acts on the circle without fixed points. If there were a polytope as above, then $\beta$ would take the generator of $N_G(H)/K$ to an element of $C_4$ of order at most two. This element is $1$ or $g^2$, and it acts trivially on the circle. This is a contradiction.

Status: proved. Lean: `CONN.Quot4.effective_quotient`, `MilnorFibres.KeptExample.example_c4`.

The Lean statement, and every difference that a reading found:

For each `N` there are a polytope `v` in dimension `4` with more than `N` vertices, whose group of combinatorial automorphisms is isomorphic to `C_4`, and a subgroup `H` of order `2` with `M(P)^H` not empty, such that no polytope `u` in dimension `5` has the property `Kept H u`: there are a subgroup `A` of the automorphisms of `u`, an isomorphism `α` of `N(H)/K` with `A`, a homeomorphism `Φ` of the shape space of `u` with `M(P)^H` that carries the action of `A` to the action of `N(H)/K`, and a marked face `e` of the type of `v` that `A` keeps, whose restriction map (`IsRes`) is `Φ` followed by the inclusion into `M(P)`.

DIFFERENCES. (1) A polytope with a facet of the type of a `4`-polytope has dimension `5`; so the dimension of `u` is `5`. (2) `N(H)/K` may be a subgroup `A` of the whole group of `u`; for the whole group take `A = Aut(u)`. So Lean excludes more than the paper. (3) Shape spaces are compared by homeomorphisms only. This also excludes more.

`example_c4`: `Sph` is the unit sphere in the real coordinates `z = x₀ + i x₁`, `w = x₂ + i x₃`, and `gen` is the map `(-x₀, -x₁, -x₃, x₂)`. `Cls q` is the shape space with names, `combAut q` the group of the automorphisms of the face lattice, `FixS H` the fixed set, `Kr H` the subgroup `K` of the normalizer.
The theorem gives `P = q` in dimension 4, a generator `γ` of its group, the order four, the homeomorphism with the sphere and its rule for `γ`, the subgroup `H` generated by `γ²` with its order two; the fixed set is not empty; `Θ` takes it onto the circle `w = 0`; `K` is `H` (as a subgroup of the normalizer) and `N(H)/K` has order two; the class of `γ` moves each point of the fixed set;
and there is no polytope `v` of dimension 5 with a finite vertex list, an isomorphism `s` of `N(H)/K` with its group, an equivariant homeomorphism `θ` of its shape space with the fixed set, and a marked facet `e` of the type of `P` that is kept by the group and has the inclusion as restriction map. (A marked facet of the type of a 4-polytope is in a 5-polytope.) No cited hypothesis: Theorem C is the theorem of the library.

Reader verdicts:

- `CONN.Quot4.effective_quotient`: STRONGER, Example 10.6: It gives the 4-polytope with the group C_4 and H of order 2, and excludes each 5-polytope with the listed properties; a polytope with a facet of the type of P has dimension 5, so no case is missing. Stronger: the group may be any subgroup of the automorphism group, and P has more than N vertices. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.KeptExample.example_c4`: SAME, Example 10.6: The 4-polytope with the cyclic group of order 4, the action on S^3, H of order 2, K = H, the free action on the circle, and no 5-polytope with the described properties. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 11, item (1): a form with positive real part and convex combinations of evaluations

Printed text:

> This is a problem of separation in a space of finite dimension: by compactness such a form exists if and only if no finite convex combination of the evaluations $P\mapsto\Re P(x)$, $x\in C_1$, $|x|=1$, vanishes on all invariant forms of this degree.

Status: proved. Lean: `MilnorFibres.PositiveFormTest.positive_form_iff`.

Differences and notes:

`positive_form_iff`: `C` is a closed set of `ℂ^B` that is stable under positive scaling (in the paper `C_1`), `N` a continuous function that is positive outside `0` and homogeneous of degree one (in the paper the norm), `G` a set of linear maps (in the paper `W`), and the forms are the homogeneous polynomials of degree `D` that are invariant under `G`. No cited theorem. The numerical experiment and the questions of this item are not claims.

Reader verdicts:

- `MilnorFibres.PositiveFormTest.positive_form_iff`: STRONGER, Section 11, item (1): The printed equivalence for any closed cone, any set of linear maps, any degree and any norm-like function; C_1 with m = 1 is a case. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 11, item (5): the character bounds the number of the free summands

Printed text:

> The character of the homology gives an upper bound, the largest $r$ such that $\Q[\Gamma]^r$ is a direct summand of the homology over $\Q$.

Status: proved. Lean: `MilnorFibres.FreeSummands.character_bound`.

Differences and notes:

`character_bound`: `H` is a finitely generated abelian group with an action of a finite group `Γ`. The numbers `r` for which `ℚ[Γ]^r` is a direct summand of `ℚ ⊗ H` have a maximum `r_0`; each `r` for which `ℤ[Γ]^r` is a direct summand of `H` is at most `r_0`; and `r_0` depends only on the character. No cited theorem.

Reader verdicts:

- `MilnorFibres.FreeSummands.character_bound`: STRONGER, Section 11, item (5): The rational number exists, bounds the integral one and depends only on the character, for each finite group and each finitely generated module. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 11, item (7): the inverse images of the cells for S_3 and m = 2

Printed text:

> Already for $r=1$ these inverse images are in general smaller than the faces of the complex: for $\mathfrak S_3$ and $m=2$ they give $48$ vertices and $96$ edges on the graph $Z_1$, and $\CPF^{(2)}(\mathfrak S_3)$ has $24$ and $72$.

Status: proved. Lean: `MilnorFibres.CellCount.cells`, `MilnorFibres.CountsForSThree.counts`, `MilnorFibres.PlaceLink.complex_counts`, `MilnorFibres.RankTwoFlat.flat_eq`.

Differences and notes:

`cells`: `q`, `V` and the reflections are those of Example 1.3 in coordinates, and `SV` is the unit circle of `V`. It has 6 points on mirrors and 6 open arcs between them. The inverse image of the 6 points under `q` has 48 points, and the inverse image of each arc is homeomorphic over the arc to 16 copies of it, so there are 96 edges. No cited theorem.

`counts`: the four printed numbers in one theorem: 48 points and `6 · 16 = 96` open arcs over the cells of `S(V)`, 24 vertices and 72 edges of the complex defined by places. The explicit map has the properties of Theorem 1.2, and `Z_1` is the set of the points with `q(z) ∈ V` and `⟨q(z), q(z)⟩ = 1`.
`complex_counts`: 24 and 72 for the complex of the other theorems; see Example 1.3.
`flat_eq`: each map `q` with the properties of Proposition 6.1 for `S_3` and `m = 2` is, in the coordinates `(z_1, z_2)`, a real multiple `r ≠ 0` of the explicit map. As `q` is homogeneous and the mirrors are cones, the factor `r` only rescales `Z_1` and its cells. No cited theorem.

Coverage of the printed text by all theorems of this entry: all clauses have a theorem: the numbers in `counts`, for a map with the properties of Theorem 1.2 for $m=2$, and the link of the explicit map with each map `q` of Proposition 6.1 in `flat_eq`. That such a map exists is Proposition 6.1. `counts` says that there are coordinates $(z_1,z_2)$ with its properties, and `flat_eq` names them `T`. In the proof of `counts` they are the same map; no theorem states this.

Reader verdicts:

- `MilnorFibres.CellCount.cells`: WEAKER, Section 11, item (7): Given: 48 points and 6 x 16 = 96 open arcs over the cells of S(V). Missing: the second half of the printed count, 24 vertices and 72 edges of CPF^(2)(S_3); that the explicit q is the map of Theorem 1.2 is not stated. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.CountsForSThree.counts`: WEAKER than the sentence of Section 11, item (7). The four numbers agree. Missing: that the explicit map p is the map q of Proposition 6.1; only the properties of Theorem 1.2 are stated for it. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.PlaceLink.complex_counts`: see the entry of Example 1.3.
- `MilnorFibres.RankTwoFlat.flat_eq`: WEAKER than the sentence of Section 11, item (7): Given: every q of level 2 (`IsQ`) is, in the coordinates (z_1, z_2), one nonzero real number times the explicit map of Example 1.3. Missing: all four printed numbers (48, 96, 24, 72); that such a q exists is a hypothesis. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Section 11, item (8): the quadric and the cotangent bundle of the sphere

Printed text:

> The quadric $\{\ip yy=1\}$ is diffeomorphic to the cotangent bundle of the sphere, and $S(V)$ is its zero section.

Status: proved. Lean: `MilnorFibres.QuadricCotangent.quadric_cotangent`.

Differences and notes:

`quadric_cotangent`: `V` is a real inner product space of finite dimension, and `a + ib` is the pair `(a, b)`. The cotangent bundle is the set of the pairs `(u, λ)` with `|u| = 1` and a linear form `λ` with `λ(u) = 0`. The two maps are restrictions of smooth maps on open sets and are inverse to each other; `S(V)` goes to the zero section; the maps commute with the isometries of `V`. No cited theorem.

Reader verdicts:

- `MilnorFibres.QuadricCotangent.quadric_cotangent`: STRONGER, Section 11, item (8): Mutually inverse smooth maps between the quadric and the cotangent bundle of the sphere, the sphere goes to the zero section; the equivariance under all isometries is extra. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 11, item (9): the good forms with real coefficients

Printed text:

> More generally, the good forms with real coefficients are the complement of a real hypersurface in a vector space [...].

Status: proved. Lean: `MilnorFibres.RealGoodForms.good_forms_hypersurface`, `MilnorFibres.RealHypersurface.hypersurface`.

Differences and notes:

`good_forms_hypersurface`: for each finite irreducible `W` and `m ≥ 1` there is one real polynomial `R ≠ 0` on the space of the real invariant forms of degree `D` such that a form is good if and only if `R` is not `0` at it. "Real hypersurface" is read as the zero set of `R`; its dimension is not stated. `hypersurface` is the same for any finite family of real forms of one degree with one member whose only critical point is `0`. No cited theorem.

Reader verdicts:

- `MilnorFibres.RealGoodForms.good_forms_hypersurface`: SAME, Section 11, item (9): Good if and only if R is not 0, with one nonzero real polynomial R on the space of the real invariant forms of degree D; "real hypersurface" is read as the zero set of R. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.RealHypersurface.hypersurface`: STRONGER, Section 11, item (9), the general form: For any finite family of real forms of one degree; its hypothesis that one member has the only critical point 0 is Theorem 5.1 in the case of the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Section 11, item (11): no invariant symmetric form if the group is not real

Printed text:

> But if $W$ is irreducible and not real, there is no invariant symmetric bilinear form other than $0$, so the form $\ip qq$ has no direct analogue. [...].

Status: proved. Lean: `MilnorFibres.NoSymmetricForm.no_symmetric_form`.

Differences and notes:

`no_symmetric_form`: a finite group with an irreducible complex representation. "Real" says that in some basis all matrices of the group have real entries. If the representation is not real, each invariant symmetric bilinear form is `0`. No cited theorem.

Reader verdicts:

- `MilnorFibres.NoSymmetricForm.no_symmetric_form`: STRONGER, Section 11, item (11): For every finite group with an irreducible complex representation that is not real, not only for reflection groups. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

## Appendix A, the paragraph before the fact (F1)

Printed text:

> For places $x$ and $y$ put $\bk yx=\ip{d_y}{l_x}$. The following facts hold at every level, and we prove them after the list of the relations. For places
> \begin{equation}
> \begin{aligned}
> \bk yx&\ge0\ \text{ if }0\le t_y-t_x\le h-1,&\quad \bk yx&=\delta_{xy}\ \text{ if }t_x=t_y,\\
> \bk yx&\le0\ \text{ if }1\le t_x-t_y\le h+1,&\bk yx&\ge0\ \text{ if }h+1\le t_x-t_y\le2h+1,
> \end{aligned}
> \end{equation}
> and $\ip{d_x}{\gamma l_y}=-\bk yx$. Two different $m$-labels are compatible if and only if $\bk yx=0$ for lifts with $0\le t_x-t_y\le D-1$. The roots $d_a$ of the lifts $a$ of an $m$-cluster in a window of $D$ consecutive times are independent, and so are the $l_a$. Among $2h$ consecutive times each root is $d_x$ for exactly one place $x$. The times $0,\dots,h-1$ give the positive roots, and for $1\le t\le h$ the roots $c_0d_x$ with $t_x=t$ run through the positive roots once.

Status: proved. Lean: `PLZ5.sign_rules`, `PLZ5.pair_gamma`, `PLZ5.compat_iff`, `PLZ5.window_independent`, `PLZ5.root_clock`, `PLZ5.positive_times`, `PLZ5.positive_times_shifted`.

The Lean statement, and every difference that a reading found:

`sign_rules`: the four rules in this order, for all places `x` and `y`. No difference. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

`pair_gamma`: the same equation for all places `x` and `y`. No difference. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

`compat_iff`: `Cp χ st m a b` is compatibility of the labels of `a` and `b` (the bracket is `0` for ALL lifts `x` of `a`, `y` of `b` in the range). Three clauses: lifts in the range exist; for EACH ONE choice `x`, `y` in the range, compatible `↔ ⟨y|x⟩ = 0`; the relation is symmetric, so either label may give `x`. Differences: the labels need not be different (stronger; for one label both sides are false). `D = Lp χ m = mh + 2`, `st` is `i ↦ i*` (hypothesis `hst`: `w_0 α_i = -α_(i*)`), `SL χ st m a x` says that `x` is a lift of the label of `a`. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

`window_independent`: the two families over the lifts in the window `[s, s + D - 1]`, for every `s`. No difference. `IsCl χ st m C` says that `C` is an `m`-cluster, given as the set of all its lifts; `D = Lp χ m = mh + 2`. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

`root_clock`: for every `s` and every root `β` there is exactly one place `x` with `s ≤ t_x ≤ s + 2h - 1` and `d_x = β`; also each `d_x` is a root (more than the print). `roots cs` is the set of the `w α_i`, all of square length 2. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

`positive_times`: `x ↦ d_x` is a bijection from the places with `0 ≤ t_x ≤ h - 1` onto the set of the positive roots. Stronger than the print only in that each occurs once, which is the sentence before. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

`positive_times_shifted`: `x ↦ c_0 d_x` is a bijection from the places with `1 ≤ t_x ≤ h` onto the set of the positive roots. No difference. Objects: `χ` is the colouring, `I_0` is the colour `false`, `c_0 = χ.prod false`, `γ = χ.prod false * χ.prod true`, `h = χ.order` (the order of the Coxeter element), `IsPl χ x` says that `x = (t, i)` is a place, `t_x = x.1`, `d_x = dv χ x`, `l_x = lv χ x`, `⟨y|x⟩ = bk χ y x = ⟨d_y, l_x⟩`, `ip M` is the form with `⟨α, α⟩ = 2`.

Reader verdicts:

- `PLZ5.sign_rules`: SAME as the paragraph before (F1) in Appendix A: The four ranges and signs agree term by term, with the last range from h+1 to 2h+1; <y|x> = <d_y, l_x> in both. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.pair_gamma`: SAME as the paragraph before (F1) in Appendix A: Same identity for all places x, y; gamma = c_0 c_1 is prod false * prod true. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.compat_iff`: SAME as the paragraph before (F1) in Appendix A: One pair of lifts in the range decides; adds that such a pair exists and symmetry, for m >= 1. Hypothesis hst fixes st as i -> i* through F_h = w_0, a fact of the setting that `compat_iff` does not prove. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.window_independent`: STRONGER than the paragraph before (F1) in Appendix A: Gives both independence claims for every window; also allows m = 0 and any index map st, so the paper's case st = * is included without a hypothesis on st. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.root_clock`: SAME as the paragraph before (F1) in Appendix A: Exactly one place in each window s..s+2h-1, for every integer s; also says that each d_x is a root. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.positive_times`: SAME as the paragraph before (F1) in Appendix A: x -> d_x is a bijection from the places of these times onto the positive roots; 'once' follows in the paper from the sentence before. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `PLZ5.positive_times_shifted`: SAME as the paragraph before (F1) in Appendix A: x -> c_0 d_x is a bijection from the places of these times onto the positive roots; c_0 is prod false. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Appendix A, fact (F1)

Printed text:

> Call an ordered pair $(A,B)$ of facets \emph{linked} if the following holds for all $v\in A$ and $v'\in B$. Let $x$ and $x'$ be lifts of the labels of $v$ and $v'$ with $0\le t_{x'}-t_x\le D-1$. Then there is $w\in W$ with $v=[x;wl_x]$ and $v'=[x';wl_{x'}]$, and $t_{x'}-t_x\le h$ or $\bk x{x'}=0$. This does not depend on $x$: if we shift both places, we replace $w$ by $w\gamma^{-1}$. The cones $\tau(A,B)$ spanned by $\rho_1(A)$ and $\rho_2(B)$, for the linked pairs $(A,B)$, are the maximal cones of the fan $\cM$. The pairs $(A,A)$ are linked. We have
> \[
> w\,\tau(A,B)=\tau(wA,wB),\qquad\zeta\,\tau(A,B)=\tau(RB,A),\qquad\overline{\tau(A,B)}=\tau(S_1A,S_2B).
> \]

Status: proved. Lean: `MilnorFibres.LinkedFanAllLevels.linked_fan_all` (every `m ≥ 1`), `MilnorFibres.LinkedLifts.linked_lifts` (the remark "This does not depend on $x$", every `m ≥ 1`), `PLZ5.linked_fan` (`m ≥ 2`).

The Lean statement, and every difference that a reading found:

`Linked A A'` is the explicit condition of the library on the lifts of the labels of the two facets. `tau A A'` is `τ(A,A')`, the cone spanned by `ρ_1(A)` and `ρ_2(A')`. `Fanm` is the fan of the source of the paper: that paper defines the doubled fan as these cones with all their faces. `VIII11J.IsCSFan` says: a finite set of simplicial cones with all
faces, two cones meet in a common face, the union is the space; `maxC` is the set of the maximal cones. Clause 2 is the first printed sentence. Clause 3 says more: for two facets, "linked" is the same as "the cone is a maximal cone of the fan", so this property fixes the relation and there is no other choice. Clause 4 is `(A,A)`. Clause 5 is
the three symmetries (`Wa w`, `Rm`, `S1`, `S2` are the maps of the vertices; `ze` is `ζ`, `cjL` the conjugation). `W` is any finite irreducible Coxeter group, `m ≥ 2`, either two-colouring. DIFFERENCE. The paper cites the sentence on the maximal cones from the paper on the doubled cluster fan. Here it is proved for the fan as defined above; that the source of the paper uses the same definition is read, not proved in Lean.

`linked_fan_all` (`ShortProofs/LinkedFanAllLevels.lean`) has the conclusions of `linked_fan`, word for word, with `1 ≤ m` in the place of `2 ≤ m`: the maximal cones, the cone determines the pair, `(A,A)` is linked, and the three formulas.

`linked_lifts` (`ShortProofs/LinkedLifts.lean`), every `m ≥ 1`. `IsLift v x` says that the place `x` is a lift of the label of the vertex `v`, and `LinkAt v v' x x'` is the printed condition for the given lifts `x`, `x'`. The theorem says: (1) if we shift both places by `k` windows and replace `w` by `wγ^(-k)`, then the vertex, the difference of the times and `⟨x|x'⟩` stay; `k = 1` is the printed sentence. (2) The condition is the same for all lifts `x`, `x'` of the two labels with `0 ≤ t_x' - t_x ≤ D - 1`. (3) A vertex of a facet has a lift `x`, and for each `x` there is exactly one `x'` in this range. (4) The relation `Linked A A'` of `linked_fan_all` is the printed definition for all lifts in the range, and it is the same as the definition with one choice of the lifts. `Lp χ m` is `D`, `shk χ st m k` is the shift by `k` windows, `lv χ x` is `l_x`, `bk χ x x'` is `⟨x|x'⟩`. No difference from the print.

A second description of the fan for every `m ≥ 1`, in `ShortProofs/RotationArcs.lean`:

```lean
theorem xi_fan (hM : F16.IsIrreducible M) (χ : Bicolouring cs) {m : ℕ} (hm : 1 ≤ m) {vt : ℤ × (B →₀ ℝ) → (B →₀ ℝ) → FussVtx B} (hV : FUSSFAN.Mdl cs χ m vt) :
    FANONE.IsFan cs χ m (FUSSFAN.Xi cs χ m vt)
```

This is the text of the source file with the variables of its section written in front; it is not a print of Lean. `vt x y` is the vertex `[x; y]`; `FUSSFAN.Mdl` lists the properties of this description of the vertices, and the library theorem `FUSSFAN.mdl_ex` says that one exists. `FUSSFAN.Pr` says that a pair of facets, each with `n` vertices, is linked. `FUSSFAN.LK` is the condition on two vertices; it asks for one choice of the lifts `x`, `x'` and of `w`, and the print has the condition for the lifts `x`, `x'` as given; `linked_lifts` shows that the two agree for `Linked`. `FUSSFAN.Xi` has all subsets of the sets `ρ_1(A) ∪ ρ_2(B)` for the linked pairs. `FANONE.IsFan` says that these sets span the cones of a complete simplicial fan in `V_ℂ`, and that the cones of each copy are the faces of `Δ`.
`xi_fan` does not state that the cones `τ(A,B)` are the maximal ones, that a cone determines its pair, and the three formulas; `linked_fan_all` has them.
`xi_fan` is not in the column `lean` of `CLAIMS.tsv`, so `check.sh` does not list its axioms by name. The theorem `MilnorFibres.RotationArcs.self_cone` of Remark 9.3 is in that column, and its proof uses `xi_fan`. So the axioms of `xi_fan` are among the three that `AXIOMS.txt` has for `self_cone`.
No separate reader has read `xi_fan`.

Reader verdicts:

- `PLZ5.linked_fan`: STRONGER than the cited fact (F1) of Appendix A: Linked pairs give exactly the maximal cones of a complete simplicial fan, (A,A) is linked, and the three printed symmetries hold. More: the cone determines the pair. That the cited paper's fan is this fan (these cones with their faces) is a reading of the definition, not a Lean statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.LinkedFanAllLevels.linked_fan_all`: FAITHFUL ON A SMALLER SCOPE, every `m ≥ 1`: all of (F1) but the remark that "linked" does not depend on the lift `x`. The Lean relation asks for some lifts `x`, `x'`, the print for chosen ones, and the two agree by that remark. (`MilnorFibres.LinkedLifts.linked_lifts`, which was added later, proves the remark and that the two agree.) The fan is defined in Lean as the set of the faces of these cones; if the paper defines it in another way, the equality of the two is not in the statement. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.

Reading for the release `milnor-fibres-v1.3`, by a separate AI reader, among altered and reworded statements (`AuditExtra/readers/release-1.3`):

- `MilnorFibres.LinkedLifts.linked_lifts`: MATCH, (F1): the definition of "linked", and that it does not depend on the lifts. It says more: the shift by every `k`. The reader had the printed passage, the Lean statement and its definitions, and not the proof.


## Appendix A, fact (F2)

Printed text:

> Let $(A,B)$ be linked, and let $y_v$ be the vector of a vertex $v$ for a chosen lift. The two matrices below expand the roots of one of the two facets in those of the other, and in each of them we sum over the first index. For a lift $b$ of a vertex of $B$ we have $d_b=\sum_aG_{ab}d_a$ and $y_b=\sum_aG_{ab}y_a$ over the lifts $a$ of vertices of $A$ with $t_b-h\le t_a\le t_b$. The matrix $G=G^{(A,B)}$ is invertible. For $H=H^{(A,B)}=G^{-1}$ we have $d_a=\sum_bH_{ba}d_b$ and $y_a=\sum_bH_{ba}y_b$ over the lifts $b$ with $t_a\le t_b\le t_a+h$. Each row of $H$ has one sign.

Status: proved. Lean: `MilnorFibres.FanFactsAllLevels.linked_matrices_all` (every `m ≥ 1`), `PLZ5.linked_matrices` (`m ≥ 2`).

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring `χ`, and `m ≥ 2` in `linked_matrices`; `linked_matrices_all` (`ShortProofs/FanFactsAllLevels.lean`) has the same conclusions, word for word, for every `m ≥ 1`, as in the appendix. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A label is given by its lifts, the places `(t, i)`; `shk k` is the `k`-th power of the shift by `D = mh + 2` (`Lp` is `D`), and `SL b x` says that `x` and `b` are lifts of one label. `C` and `D` in the Lean text are the sets of all lifts of the labels of `A` and of `B`. `Fct C y f A`: `A` is a facet over the `m`-cluster `C`; `y a` is the vector of the vertex `[a; y_a]` for the lift `a`, for all lifts at once. `Fcs` is the set of the facets. `Linked` is the relation of (F1); `linked_fan` proves that it is the relation "the cone is a maximal cone of the doubled fan". `dv` is `d`, `lv` is `l`. `Hw C s` is the set of the lifts `x ∈ C` with `s ≤ t_x ≤ s + h`. `MatG C D G` says that `G` is the matrix `G^(A,B)`: the printed relation for the `d` over the lifts `a` with `t_b - h ≤ t_a ≤ t_b`, and the entry `0` for two labels with no such lifts. `MatH` is the same for `H`, with `t_a ≤ t_b ≤ t_a + h`. The theorem: the vectors `y` exist for each linked pair, and for each choice of them: `G` and `H` exist; the four printed relations; for each list `x` of the labels of `A` and `z` of the labels of `B` the square matrices (`Gm`, `Km`) of the entries have the products `G H = 1` and `H G = 1`; each row of `H` is `≥ 0` (`RowNN`) or `≤ 0` (`RowNP`); the entries do not depend on the lifts of the two labels, and they are unique.
DIFFERENCE. The print does not say what the entry of two labels is if no lift is in the range; here it is `0`, the only reading for which the relations are matrix relations. The clauses on the lifts and on the uniqueness are more than the print. No theorem is cited.

Reader verdicts:

- `PLZ5.linked_matrices`: SAME as the fact (F2) of Appendix A: For every linked pair of facets: G and H exist, both formulas for d and for y hold over the printed time windows, G and H are inverse on both sides, and each row of H has one sign; the uniqueness and shift invariance of the entries are also stated and are implicit in the paper. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FanFactsAllLevels.linked_matrices_all`: FAITHFUL, every `m ≥ 1`: both windows, both expansions of the roots and of the vectors with the sum over the first index, `G` and `H` inverse to each other, one weak sign for each row of `H`; also the existence and the uniqueness of the entries. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.


## Appendix A, fact (F3)

Printed text:

> Let $b$ be a lift of an $m$-label of an $m$-cluster $C$, and let $N$ be the set of the other $m$-labels of $C$. There is a \emph{next complement} $b_1$ of $N$ with $t_b<t_{b_1}\le t_b+h$ such that $N$ and $b_1$ form an $m$-cluster, no other complement of $N$ has a time in $[t_b,t_{b_1})$, and
> \begin{equation}
> d_b+d_{b_1}=\sum_ec_ed_e,\qquad c_e\ge0,
> \end{equation}
> where $e$ runs through the lifts of $N$ with $t_b<t_e<t_{b_1}$. We call $b$ the \emph{previous complement} of $b_1$. For a facet over $C$ with the vectors $y$, there is a facet over the $m$-cluster of $N$ and $b_1$ that has the same vertices over $N$ and the vertex $[b_1;\sum c_ey_e-y_b]$.

Status: proved. Lean: `MilnorFibres.FanFactsAllLevels.next_complement_all` (every `m ≥ 1`), `SignRule.next_facet` (the last sentence, every `m ≥ 1`), `PLZ5.next_complement` and `MilnorFibres.FacetDescriptions.next_facet` (`m ≥ 2`).

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring `χ`, and `m ≥ 2` in `next_complement`; `next_complement_all` (`ShortProofs/FanFactsAllLevels.lean`) has the same conclusions, word for word, for every `m ≥ 1`, as in the appendix. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A label is given by its lifts, the places `(t, i)`; `shk k` is the `k`-th power of the shift by `D = mh + 2` (`Lp` is `D`), and `SL b x` says that `x` and `b` are lifts of one label. `C` and `D` in the Lean text are the sets of all lifts of the labels of `A` and of `B`. `Fct C y f A`: `A` is a facet over the `m`-cluster `C`; `y a` is the vector of the vertex `[a; y_a]` for the lift `a`, for all lifts at once. `Fcs` is the set of the facets. `Linked` is the relation of (F1); `linked_fan` proves that it is the relation "the cone is a maximal cone of the doubled fan". `dv` is `d`, `lv` is `l`. `Rem C b` is `N`, the set of the lifts of the labels of `C` other than that of `b`. `Compl N q`: `q` is a place, and `N` with the label of `q` is an `m`-cluster. `NextCompl N b b₁` has the printed properties of the next complement: `t_b < t_(b₁) ≤ t_b + h`, both are complements, and each complement of `N` with a time in `[t_b, t_(b₁))` is `b`. `ExRel N b b₁ c` is the relation (eq:next): `c_e ≥ 0`, `d_b + d_(b₁) = ∑ c_e d_e`, and `c_e ≠ 0` only for `e ∈ N` with `t_b < t_e < t_(b₁)`. The theorem: there is exactly one next complement and exactly one previous complement of `b`; the numbers `c_e` exist and are unique; for each facet `A` over `C` there is a facet `E` over `N` and `b₁` with `E = (A ∖ {[b; y_b]}) ∪ {[b₁; ∑ c_e y_e - y_b]}`.
DIFFERENCE. The print says "the new vertex" and does not say which facet over the new cluster is meant. Two such facets contain the `n - 1` old vertices, in general, and a reflection exchanges them. Here the facet is fixed in two ways: it has the same element of `W` as `A` in the window from `t_b`, and it is the only facet other than `A` that contains the old vertices and is linked with `A`. The uniqueness of `b₁`, `b₀` and `c_e` is more than the print. No theorem is cited.

`FacetDescriptions.next_facet`: `Fcs χ st m` is the set of the facets, `Fct χ st m C y f A` the description: `C` is an `m`-cluster (all lifts), `A` is the set of the classes of `(b, y b)`, `y` changes by `(-1)^m` under the shift, and in the window from `s` the vectors are `f(s) l_b`. The theorem `described` says that a set is a facet if and only if it has a description. `next_facet` is then
(F3) with "each facet `A`" in place of "each set `A` with a description"; `PLZ5.next_complement` is the same fact for a set with a description. The other clauses are those of `PLZ5.next_complement`.

The sentences above on differences, and the verdicts on the two theorems for `m ≥ 2`, compare with a form of the statement whose last sentence is "For a facet over $C$ the new vertex has the vector $\sum c_ey_e-y_b$." No reader compared these theorems with the printed form.

Reader verdicts:

- `PLZ5.next_complement`: STRONGER than the fact (F3) of Appendix A: Next complement with the printed bound, no complement between, relation (next) with c >= 0 over the printed e, and the vector of the new vertex; it adds uniqueness of b_1 and of c, existence and uniqueness of the previous complement, and that the new facet is linked and unique. Condition: "a facet over C" is read as a set with a description Fct; that each facet has one is said in Section 2 of the paper and not in this theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FacetDescriptions.next_facet`: STRONGER, A.2 (F3): Next complement, the bound h, the relation and the new vector as printed; also uniqueness and that the two facets are linked. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `SignRule.next_facet`: SAME as the last sentence, for every `m ≥ 1`. The Lean statement was read without its proof and compared with the printed text.
- `MilnorFibres.FanFactsAllLevels.next_complement_all`: FAITHFUL, every `m ≥ 1`: the times, the cluster of `N` and `b_1`, no other complement between, the relation with `c_e ≥ 0`, and the new facet with the printed vertex, compared with the printed text above; also uniqueness and the previous complement. The reader had the quoted sentence and the Lean statement with its definitions, and not the proof.

In `ShortProofs/SignRule.lean`:

```lean
theorem next_facet (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (A : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hA : Fct χ st m C y f A) (b b₁ : ℤ × B) (hb : b ∈ C)
    (c : (ℤ × B) →₀ ℝ) (hn : NextCompl χ st m (Rem χ st m C b) b b₁) (hc : ExRel χ (Rem χ st m C b) b b₁ c) :
    ∃ y₁ f₁ E, Fct χ st m (Add χ st m (Rem χ st m C b) b₁) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m C b, y₁ e = y e) ∧ y₁ b₁ = (c.sum fun e r => r • y e) - y b
```

The Lean proof takes the facet from `SignRule.linked_flip` for the linked pair `(A,A)`; the print has a direct proof.


## Appendix A, fact (F4)

Printed text:

> Let $(A,B)$ be linked, $b\in B$ and $N=B\setminus\{b\}$. There is exactly one facet $B'\ne B$ with $N\subset B'$ that is linked with $A$. We write $b$ also for a lift of the vertex $b$. If the row $b$ of $H$ is $\ge0$, let $b^*$ be the next complement of $b$, and if it is $\le0$, let $b^*$ be the previous one. Then
> \begin{equation}
> B'=N\cup\{[b^*;y_{b^*}]\},\qquad y_{b^*}=\sum_ec_ey_e-y_b ,
> \end{equation}
> with the $c_e$ of (A.4) for the pair of $b$ and $b^*$. The column $b^*$ of $G^{(A,B')}$ is the negative of the column $b$ of $G^{(A,B)}$ plus $\sum c_e$ times the column $e$, and the other columns agree.

Status: proved. Lean: `SignRule.linked_flip`, `SignRule.sign_rule` for every `m ≥ 1`; `PLZ5.linked_flip` for `m ≥ 2`. The lemmas of the proof: `SignRule.wall_place` (Lemma A.2), `SignRule.coefficient_sign` (Lemma A.3), `SignRule.kernel` (Lemma A.4), and `SignRule.near_next` for the sentence on the complements near `b`.

`SignRule.linked_flip` has the text of `PLZ5.linked_flip` with `1 ≤ m` in the place of `2 ≤ m`. The explanations of the next paragraph hold for it too.

The Lean statement for `m ≥ 2`, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring `χ`, and `m ≥ 2`; the appendix is for `m ≥ 1`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A label is given by its lifts, the places `(t, i)`; `shk k` is the `k`-th power of the shift by `D = mh + 2` (`Lp` is `D`), and `SL b x` says that `x` and `b` are lifts of one label. `C` and `D` in the Lean text are the sets of all lifts of the labels of `A` and of `B`. `Fct C y f A`: `A` is a facet over the `m`-cluster `C`; `y a` is the vector of the vertex `[a; y_a]` for the lift `a`, for all lifts at once. `Fcs` is the set of the facets. `Linked` is the relation of (F1); `linked_fan` proves that it is the relation "the cone is a maximal cone of the doubled fan". `dv` is `d`, `lv` is `l`. `MatG C D G` and `MatH C D H` say that `G`, `H` are the matrices of (F2) (`linked_matrices`: they exist and are unique). `RowNN H b` and `RowNP H b`: the row of `b` is `≥ 0`, or `≤ 0`. `Rem D b` is the set `N` of the lifts of the labels of `B` other than that of `b`. `q` is `b*`, `E` is `B'`. `NextCompl` and `ExRel` are the next complement and the relation (eq:next) of (F3); in the second case `b*` is the previous complement of `b`, and the relation is the one for `b*` and `b`. The theorem: the row has exactly one of the two signs; `E = (B ∖ {b}) ∪ {b*}` is a facet, `E ≠ B`, `E` is linked with `A`; each facet other than `B` that is linked with `A` and contains `B ∖ {b}` is `E`; `b*` is the next complement of `b` if the row is `≥ 0` and the previous one if it is `≤ 0`; the vector of `b*` is `∑ c_e y_e - y_b`; for the matrix `G₁` of `(A,E)` the columns of `N` are those of `G`, and the column `b*` is minus the column `b` plus `∑ c_e` times the column `e`. The entry in the column of a lift `x` and the row of the label of `a` is read at the lift `lif (t_x - D + 1) a`, the lift of `a` with `t_x - D + 1 ≤ t_a ≤ t_x`.
DIFFERENCE. The columns that do not change, the vector of `b*` and "not both signs" are more than the print of this fact. No theorem is cited.

The sentences above on differences, and the verdict on `PLZ5.linked_flip`, compare with a form of (F4) that does not state the vector of $b^*$ and the unchanged columns. No reader compared this theorem with the printed form.

Reader verdicts:

- `PLZ5.linked_flip`: SAME as the fact (F4) of Appendix A: Exactly one other linked facet, next or previous complement by the sign of the row b of H, and the printed column rule for G; the descriptions and the matrices that it assumes, and the matrix of the new pair, come from `PLZ5.linked_matrices`, so the two theorems together give all of F4. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

In `ShortProofs/SignRule.lean`:

```lean
theorem linked_flip (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (A A' : Set (Set ((ℤ × B) × (B →₀ ℝ)))) (hl : Linked χ st m A A')
    (C : Set (ℤ × B)) (y : ℤ × B → B →₀ ℝ) (f : ℤ → W) (hA : Fct χ st m C y f A) (D : Set (ℤ × B)) (y' : ℤ × B → B →₀ ℝ) (f' : ℤ → W) (hA' : Fct χ st m D y' f' A')
    (G H : ℤ × B → ℤ × B → ℝ) (hG : MatG χ m C D G) (hH : MatH χ m C D H) (b : ℤ × B) (hb : b ∈ D) :
    (RowNN χ m C H b ∨ RowNP χ m C H b) ∧ ¬ (RowNN χ m C H b ∧ RowNP χ m C H b) ∧
    ∃ (q : ℤ × B) (c : (ℤ × B) →₀ ℝ) (y₁ : ℤ × B → B →₀ ℝ) (f₁ : ℤ → W) (E : Set (Set ((ℤ × B) × (B →₀ ℝ)))),
      (RowNN χ m C H b → NextCompl χ st m (Rem χ st m D b) b q ∧ ExRel χ (Rem χ st m D b) b q c) ∧
      (RowNP χ m C H b → NextCompl χ st m (Rem χ st m D b) q b ∧ ExRel χ (Rem χ st m D b) q b c) ∧
      Fct χ st m (Add χ st m (Rem χ st m D b) q) y₁ f₁ E ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ q = (c.sum fun e r => r • y' e) - y' b ∧
      E ∈ Fcs χ st m ∧ E = (A' \ {cl χ st m b (y' b)}) ∪ {cl χ st m q (y₁ q)} ∧ E ≠ A' ∧ Linked χ st m A E ∧
      (∀ E' ∈ Fcs χ st m, Linked χ st m A E' → E' ≠ A' → A' \ {cl χ st m b (y' b)} ⊆ E' → E' = E) ∧
      ∀ G₁, MatG χ m C (Add χ st m (Rem χ st m D b) q) G₁ →
        (∀ e ∈ Rem χ st m D b, ∀ a ∈ C, G₁ (lif χ st m (e.1 - Lp χ m + 1) a) e = G (lif χ st m (e.1 - Lp χ m + 1) a) e) ∧
        ∀ a ∈ C, G₁ (lif χ st m (q.1 - Lp χ m + 1) a) q = -G (lif χ st m (b.1 - Lp χ m + 1) a) b + c.sum fun e r => r * G (lif χ st m (e.1 - Lp χ m + 1) a) e
theorem sign_rule (hA : Fct χ st m C y f A) (hA' : Fct χ st m D y' f' A') (h : Linked χ st m A A') (hH : MatH χ m C D H) (hb : b ∈ D)
    (hF : E ∈ Fcs χ st m) (hl : Linked χ st m A E) (h2 : E ≠ A') (h3 : A' \ {cl χ st m b (y' b)} ⊆ E) :
    ∃ b' y₁ f₁ c, Fct χ st m (Add χ st m (Rem χ st m D b) b') y₁ f₁ E ∧ (∀ e ∈ Rem χ st m D b, y₁ e = y' e) ∧ y₁ b' = (c.sum fun e r => r • y' e) - y' b ∧
      ((RowNN χ m C H b ∧ NextCompl χ st m (Rem χ st m D b) b b' ∧ ExRel χ (Rem χ st m D b) b b' c) ∨
        (RowNP χ m C H b ∧ NextCompl χ st m (Rem χ st m D b) b' b ∧ ExRel χ (Rem χ st m D b) b' b c))
theorem wall_place (hD : IsCl χ st m D) (hb : b ∈ Wn χ m D s) (u : ℤ) :
    ∃ x, IsPl χ x ∧ u ≤ x.1 ∧ x.1 ≤ u + χ.order - 1 ∧ (∀ e ∈ Wn χ m D s, e ≠ b → bk χ e x = 0) ∧ bk χ b x ≠ 0
theorem coefficient_sign (cs : CoxeterSystem M W) (hM : IsIrreducible M) (χ : Bicolouring cs) (m : ℕ) (hm : 1 ≤ m) (st : B → B)
    (hst : ∀ i, F16.CoxeterSystem.geometricRepresentation cs (Fw χ χ.order) (simpleRoot i) = -simpleRoot (st i))
    (N : Set (ℤ × B)) (b b₁ : ℤ × B) (hN : IsPC χ st m N) (hb : b ∉ N) (hn : NextCompl χ st m N b b₁)
    (a : ℤ × B) (ha : IsPl χ a) (h1 : a.1 ≤ b.1) (h2 : b₁.1 ≤ a.1 + χ.order + 1) :
    (∀ k : ℤ × B → ℝ, dv χ a = ∑ e ∈ Wn χ m (Add χ st m N b) a.1, k e • dv χ e → 0 ≤ k b) ∧
    (∀ k : ℤ × B → ℝ, dv χ a = ∑ e ∈ Wn χ m (Add χ st m N b₁) a.1, k e • dv χ e → k b₁ ≤ 0)
theorem near_next (hD : IsCl χ st m D) (hb : b ∈ D) (hn : IsNext χ st m (Rem χ st m D b) b b₁ c g) (hq : IsCl χ st m (Add χ st m (Rem χ st m D b) q)) (h0 : b.1 ≤ q.1) (h1 : q.1 ≤ b.1 + χ.order + 1) :
    q = b ∨ q = b₁
theorem kernel (hA : Fct χ st m C y f A) {s : ℤ} (w : ℤ × B →₀ ℝ) (hs : ∀ p, w p ≠ 0 → p ∈ C ∧ s ≤ p.1 ∧ p.1 ≤ s + 2 * Lp χ m - 1)
    (h1 : Finsupp.linearCombination ℝ (dv χ) w = 0) (h2 : Finsupp.linearCombination ℝ y w = 0) : w = 0
```

- Reader: `SignRule.linked_flip` SAME as (F4). `SignRule.sign_rule` SAME as the part on the sign and the vector; the existence of `B'` and the columns are in `linked_flip`. `SignRule.wall_place`, `SignRule.coefficient_sign` and `SignRule.kernel` SAME as Lemmas A.2, A.3 and A.4 of the proof, and `SignRule.near_next` SAME as the sentence on the complements near `b`. The Lean statement was read without its proof and compared with the printed text.
- `wall_place`, `near_next`, `sign_rule` and `kernel` are in a section with these variables: `W` finite and irreducible with the two-colouring `χ`, `1 ≤ m`, and `st` with `F_h α_i = -α_(st i)`.
- The printed lemma on one sign is on "the expansion"; Lean says it for each family of coefficients, and by independence there is one.
- Existence and uniqueness of `B'` come in print from the complete fan (F1), and in Lean from the library theorem `K1.FIVEFLIPS.flip2`. That each row of `H` has one sign is an input from the fact (F2).

## Lemma A.1

Printed text:

> In the situation above there is an admissible coordinate $P=(P_c)$ at $z$ whose differential at $z$ is $\pr_{V'}$ and such that $f'\mapsto f'\circ P$ is an isomorphism from the local system of the flat functions of $W'$ onto the flat functions of $W$ near $z$ that vanish on $Y_\C$. The isomorphism commutes with $\Br(W')$.

Status: proved. Lean: `MilnorFibres.PeriodAppendix.normal_coordinate`.

The Lean statement, and every difference that a reading found:

- `W` is a finite irreducible Coxeter group of any rank, `m ≥ 1` (the paper: `m ≥ 2`), with any two-colouring; the two-colouring is a part of the definition of a flat function in the library and does not matter. No cited theorem.
- `z` is any point of `V_ℂ`; `Y` is the smallest flat with `z ∈ Y_ℂ`, and `YC z` is `Y_ℂ`. "On no mirror that does not contain `Y`" says the same. The paper excludes `Y = V`; here it is allowed and trivial.
- `normal_pt` is the lemma at `z`. `g` and `P` name the group: `W_Y = g⁻¹ (∏_c W_(P c)) g`, where the `P c` are the irreducible components of the diagram without `N`. `V_c` is written with the coordinates of the simple roots `g⁻¹ α_i`, `i ∈ P c`, of `W_c`, so a map to `V'_ℂ` is a family of
  maps to `ℂ^(P c)`. `x ↦ prL (P c) (g x)` is the orthogonal projection to `V_c` in these coordinates. `normal` is the same lemma at `g z`, where `W_Y` is standard.
- "Near `z`" is one ball of radius `R`, but the clauses on the equivariance and on `u_b` hold in some neighbourhood of `z`. The equivariance is for all `w` with `w z = z`, that is for `W_Y`; `u c` is the part of `g w g⁻¹` in `W_(P c)`.
- A flat function of the product group `W'` is a sum of flat functions `f'_c` of the components; the paper uses it in the same way.
- The isomorphism of the local systems is stated for the stalk at each point `x` of each sector `S` at `z`, near `z`: the image is in the flat functions, the unique flat function on `S` with this germ vanishes on `Y_ℂ` near `z` (`Zr`: its limits along `S` at the points of `Y_ℂ` near `z` are
  `0`), the map is injective, and it is onto. Each regular point near `z` is in a sector (`Z3Sec.sec_at` in the library).
- "Commutes with `Br(W')`": it commutes with the continuation along each path of regular points in the ball (last clause), and with the action of `W'` by the equivariance; a loop of `Br(W')` is such a path from `x` to `w x`.
DIFFERENCES. `m = 1` and `Y = V` are allowed (stronger). The isomorphism of local systems is stated for the germs at the points of each sector and for the continuations along paths. The paper fixes a flat `Y` and a general point `z` of it; here `Y` is the smallest flat of a given `z`, which is the same.

Reader verdicts:

- `MilnorFibres.PeriodAppendix.normal_coordinate`: STRONGER than the printed statement A.1: All of the print: admissible coordinate at z with differential pr_V', isomorphism onto the flat functions that vanish on the flat, compatible with continuation along paths and with W'. More: m = 1 and Y = V are allowed. Equivariance is stated for each w that fixes z together with a matching family u; that u exists is a standard fact and is not said in the theorem. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.


## Lemma A.2

Printed text:

> Let $C$ be an $m$-cluster, and let $b$ be one of its lifts in a window of $D$ consecutive times. In each interval of $h$ consecutive times there is a place $x$ such that $\bk bx\ne0$ and $\bk ex=0$ for all other lifts $e$ of $C$ in the window.

Status: proved. Lean: `SignRule.wall_place`, for every `m ≥ 1`. The Lean text is in the entry of (F4).

`D` is the `m`-cluster as the set of all its lifts, `Wn χ m D s` the set of its lifts in the window of `D` times from `s`, and `u` the start of the interval of `h` times.

- Reader: `SignRule.wall_place` SAME as the printed lemma. The Lean statement was read without its proof and compared with the printed text.


## Lemma A.3

Printed text:

> Let $N$ be the set of all but one of the $m$-labels of an $m$-cluster, let $p$ be a complement of $N$ and $p_1$ the next complement. Let $a$ be a place with $t_a\le t_p$ and $t_{p_1}\le t_a+h+1$. We expand $d_a$ in roots of lifts in the window $[t_a,t_a+D-1]$. In the expansion over $N$ and $p$ the coefficient of $d_p$ is $\ge0$. In the expansion over $N$ and $p_1$ the coefficient of $d_{p_1}$ is $\le0$.

Status: proved. Lean: `SignRule.coefficient_sign`, for every `m ≥ 1`. The Lean text is in the entry of (F4).

`N` is the set of the lifts of all but one label, `b` is the printed `p` and `b₁` is `p_1`. Lean says it for each family of coefficients in the window, and by independence there is one.

- Reader: `SignRule.coefficient_sign` SAME as the printed lemma. The Lean statement was read without its proof and compared with the printed text.


## Lemma A.4

Printed text:

> Let $A$ be a facet over the $m$-cluster $C$, with the vectors $y_p$ for the lifts $p$ of $C$. Let $w_p$ be numbers for the lifts $p$ of $C$ with times in an interval of $2D$ consecutive integers. If $\sum w_pd_p=0$ and $\sum w_py_p=0$, then all $w_p$ are $0$.

Status: proved. Lean: `SignRule.kernel`, for every `m ≥ 1`. The Lean text is in the entry of (F4).

`Lp χ m` is `D`, and the interval has the times `s, …, s + 2D - 1`.

- Reader: `SignRule.kernel` SAME as the printed lemma. The Lean statement was read without its proof and compared with the printed text.


## Lemma A.5

Printed text:

> For a facet $A$ the cones $G^{(A,B)}(\R_{\ge0}^B)$, over the facets $B$ linked with $A$, are the maximal cones of a complete simplicial fan in $\R^A$. For a facet $B$ the cones $H^{(A,B)}(\R_{\ge0}^A)$, over the facets $A$ linked with $B$, are the maximal cones of a complete simplicial fan in $\R^B$.

Status: proved. Lean: `MilnorFibres.PeriodAppendix.local_fans`. For every `m ≥ 1`: `AllLevels.local_fans`.

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring, and `m ≥ 2`. There is no other hypothesis and no cited theorem. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)`; it exists and is unique (`star_node`). A facet is a set of vertices, a
vertex is the class of the pairs (place, vector) that name it (`Fcs`). `LK A A'` says that `A` and `A'` are facets and are linked; `A'` is the `B` of the print. `CG A A'` is the set of the vectors `G^(A,A') φ` with `φ ≥ 0`, and `CH A A'` is the set of the vectors `H^(A,A') ψ`
with `ψ ≥ 0`. `local_matrices` ties the entries `gV`, `hV` to the relations of (F2): `d_b = ∑_a G_ab d_a` over the lifts `a` with `0 ≤ t_b - t_a ≤ D - 1` and `d_a = ∑_b H_ba d_b` in the same way, and `G H = 1`, `H G = 1`. The print takes the lifts with
`0 ≤ t_b - t_a ≤ h` only; the lifts in a window of `D` times are independent, so the relation is the same and the entries for the other lifts are `0`. "Complete simplicial fan" (`VIII11J.IsCSFan`): a finite set of simplicial cones, with each face of each cone, in which
two cones meet in a common face, and whose union is the space. `MaxOfFan S`: the faces of the cones in `S` are a complete simplicial fan, and `S` is the set of its maximal cones.
DIFFERENCE. One clause more than in the print: different linked facets have different cones. "Linked" is the relation of the fan by `PLZ5.linked_fan`.

Reader verdicts:

- `MilnorFibres.PeriodAppendix.local_fans`: STRONGER than the printed statement A.5: Both complete simplicial fans with the printed cones as the maximal cones. More: different linked facets give different cones. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.local_fans` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.local_fans`: STRONGER than the print: both complete simplicial fans with exactly the printed maximal cones; added is that different linked facets give different cones.


## Lemma A.6

Printed text:

> \begin{enumerate}
> \item $x$ is compatible with $a$ if and only if $c_0d_x\in V'$.
> \item There is a bijection $x\mapsto x'$ from the $m$-labels compatible with $a$ to the disjoint union of the $m$-labels of the $W_c$ such that $d'_{x'}=s_id_x$ and $x'$ is in the block with the same number. It maps $(0,i')$ to $(0,i')$.
> \item $l'_{x'}=\pr_{V'}l_x$ and $\bk{x'}{y'}=\bk xy$. The labels $x,y$ are compatible if and only if $x',y'$ are, where labels of different components are compatible.
> \item Let $C\ni a$ be an $m$-cluster, $b\in C$, $b\ne a$, and let $b_1$ be the next complement of $b$. Then $b_1'$ is the next complement of $b'$ in $(C\setminus\{a\})'$, with the same $c_e$ for $e\ne a$, and $c_e=0$ if $e'$ and $b'$ are in different components.
> \item $[x;y]\mapsto[x';\pr_{V'}y]$ is a $W'$-equivariant isomorphism from the link of $v_i$ onto the complex of $W'$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.WindowStars.star_new`, `MilnorFibres.PeriodAppendix.star_lemma`.

The Lean statement, and every difference that a reading found:

The colour `false` is `I_0`; `P c` are the node sets of the components of the diagram without `i`; `em` is the inclusion of the span of their simple roots; `W` is any finite irreducible Coxeter group, `m ≥ 1` (print: `m ≥ 2`).
(1) is `ST1`. (2): the bijection is given by its inverse `κ_c`, one to one on labels (`LABELS.inj`, `LABELS.dis`), onto the labels compatible with `a` (`LABELS.sur`); `DV` is `d'_{x'} = s_i d_x`; the blocks are `LABELS.bl` and `BLK`, with `(0,i') ↦ (0,i')`. (3): `LABELS.lv` (`l_x = l'_{x'} + τ ω_i`), `LABELS.bk`, `BKX`, `LABELS.cp`, `LABELS.cr`.
(4) is `NEXT`: from a next step in the component `c` with the numbers `c_e` to the next step in `W` with the same numbers, and `0` at the other components. Each cluster with `a` is `CStar C'` for exactly one family `C'` (`CLUSTERS`), and each label has exactly one next complement, so this is the statement of the paper. `WALLS` is the same for facets.
(5) is `FACETS`: the facets with `v_i` are the joins of facets of the components, by the vertex map `[x'; y'] ↦ [κ x'; y' + τ ω_i]`, the inverse of the map of the paper; its last clause is the equivariance. `ST1`, `DV`, `BKX` are for `i ∈ I_0`, as in the lemma; the other clauses hold for both colours. No theorem is cited.

DIFFERENCE TO THE PROOF AS PRINTED: `L` is applied in dual form: the coordinates of the window basis `c₀ d_x` that vanish on `c₀ d_(sh a)` are applied to the relation, in place of `L` itself. For a node of the other colour the same step has the direction `α_i`.

Notes:

- The bijection of the labels, the clusters, the facets and the walls come from `Library/`.

One more theorem:

`star_lemma`: `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `m ≥ 1`. `P` is the list of the components of the diagram without `i`. `κ c` is the inverse of `x ↦ x'` on the lifts of the labels, and `τ c x'` is the coefficient of `ω_i` in `l_x`. `ST1` is (1). `LABELS`, `DV`, `BLK` are (2) and (3): the bijection of the labels compatible with `a` with the labels of the components, `d'_(x') = s_i d_x`, the blocks, `(0,i') ↦ (0,i')`, `l_x = l'_(x') + τ ω_i` (the projection formula), the equal brackets, and `x, y` compatible if and only if `x', y'` are, with labels of different components compatible.
`BKX`: brackets of different components are `0`. `CLUSTERS`: the `m`-clusters with `a` correspond one to one to the families of `m`-clusters of the components. `NEXT` with `WALLS` is (4). `FACETS` is (5): the map of the facets is a bijection that commutes with `W'`.
DIFFERENCES. `m = 1` is allowed, and all parts that make sense are given also for a node of the other colour (stronger). The clauses with `c_0` (`ST1`, `DV`, `BKX`) are for `i ∈ I_0`, as in the print. No theorem is cited.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodAppendix.star_lemma`: STRONGER than the printed statement A.6: Parts (1) to (5) are all there for i in I_0 as printed (bijection given by its inverse kappa; blocks, projection formula, brackets, next complement with the same c_e, equivariant link isomorphism). More: m = 1, i in I_1 for the parts that make sense there, converse of the wall statement. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.WindowStars.star_new`: STRONGER than the printed statement A.6: parts (1) to (5), the same clauses as in `star_lemma`; the bijection is given by its inverse. More: m = 1, and i in I_1 for the parts without c_0. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.


## Lemma A.7

Printed text:

> Let $m\ge1$. Each $m$-cluster has $n$ elements, and no $n+1$ different $m$-labels are pairwise compatible.

Status: proved. Lean: `MilnorFibres.SmallFacts.cluster_card` for the first claim, `VIII11M.card_le` for the second.

`cluster_card`: see the entry of Section 2.2 on clusters and coordinates. `m ≥ 1`. The second claim is not a clause of it. `VIII11M.card_le` (`Library/MilnorTools/RhoSimple.lean`) says that a set of pairwise compatible places in one window of length `D` has at most `n = Fintype.card B` elements; a label has exactly one lift in such a window. The Lean proof of `cluster_card` uses it. No cited hypothesis.

The reader verdict on `cluster_card` is in the entry of Section 2.2; it is on the sentence "It has $n$ elements" there. No separate reader has read `VIII11M.card_le` or compared the two with the text of Lemma A.7.


## Lemma A.8

Printed text:

> Let $A$ be a facet and $v\in A$. There is a root $b_v$ with $\ip{b_v}{y_e}=0$ for all $e\in A\setminus\{v\}$ and $\ip{b_v}{y_v}\ne0$. The roots $b_v$, $v\in A$, are independent.

Status: proved. Lean: `MilnorFibres.PeriodAppendix.wall_roots`. For every `m ≥ 1`: `AllLevels.wall_roots`.

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. A facet is a set `A` with `A ∈ Fcs`. A vertex is a class of pairs (place, vector); its vector is defined up to a sign. `IsRoot b`: `b = u α_i`. `WallVec A v b`: `b` is orthogonal to the vectors of the vertices of `A` other than `v`, and not to that of `v`. The first clause is the first two printed sentences.
DIFFERENCES. The independence is stated for each family of vectors with the property, not only for roots (stronger). The proof differs from the print, which uses the star of a vertex and an induction. No theorem is cited.

Reader verdicts:

- `MilnorFibres.PeriodAppendix.wall_roots`: STRONGER than the printed statement A.8: A root b_v exists for each v; independence holds for each choice of vectors with the property, not only for roots. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.wall_roots` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.wall_roots`: SAME as the print: a root of the wall exists for each `v ∈ A`, and the vectors of the walls are linearly independent.


## Lemma A.9

Printed text:

> If $A$ is at $z$, $a\in A\setminus\supp\psi(z)$ and $\Im Q^A(z)_a=0$, then $z$ is on the mirror of the root $b_a$ of Lemma A.8. If $z$ is on a mirror, there are such $A$ and $a$. The same holds for the facets $B$ with $z\in\St'(B)$, $b\in B\setminus\supp\varphi(z)$ and $\Re Q_{(B)}(z)_b$.

Status: proved. Lean: `MilnorFibres.PeriodAppendix.mirror_criterion`. For every `m ≥ 1`: `AllLevels.mirror_criterion`.

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `Stc A` is `St(A)` and `Std A'` is `St'(A')`; "`A` is at `z`" is `z ∈ Stc A`. `QU A` is `Q^A`, `QL A'` is `Q_(A')`, `psiV z` is `ψ(z)`, `phiV z` is `φ(z)`; "`a` is not in the support" is `psiV z a = 0`. `OnM b z` says `⟨b, p⟩ = 0 = ⟨b, q⟩`, that is, `z` is on the mirror of `b`. Clause 1 is the first printed sentence, clause 2 the second, clauses 3 and 4 the last one.
DIFFERENCE. The conclusion holds for each vector `b_a` with the property of Lemma A.8, and such a root exists; the print fixes one root (stronger). No theorem is cited.

Reader verdicts:

- `MilnorFibres.PeriodAppendix.mirror_criterion`: STRONGER than the printed statement A.9: Both directions for the stars St(A) and the same two for St'(B). More: each vector with the wall property vanishes at z, not only the root of A.8. 'There are such A and a' is an existence claim in the print too. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.mirror_criterion` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.mirror_criterion`: SAME as the print: all four parts.


## Lemma A.10

Printed text:

> Let $z_0\in\cM^\circ$ and let $A_*$ be a facet at $z_0$. Near $z_0$ there is exactly one continuous map $Q$ with $Q=Q^{A_*}$ on $\St(A_*)$ and $Q=T_AQ^A$ on $\St(A)$, with a real invertible matrix $T_A$, for each facet $A$ at $z_0$. It is a homeomorphism from a neighbourhood of $z_0$ onto an open set of $\C^n$. Its real part depends only on the $\psi$-part of $z$ and its imaginary part only on the $\varphi$-part.

Status: proved. Lean: `MilnorFibres.FlatCoordinates.flatchart_new`, `MilnorFibres.PeriodAppendix.flat_chart`. For every `m ≥ 1`: `AllLevels.flat_chart`, `LV1.MilnorFibres.FlatCoordinates.flatchart_new`.

The Lean statement, and every difference that a reading found:

For every finite irreducible Coxeter system, each two-colouring, `m ≥ 2`, and each `z₀` on no mirror (`FLAT4`): (a) each facet `A` with `z₀ ∈ St(A)` is linked with each facet `A'` of the second family at `z₀`. (b) For each facet `As` at `z₀` there are real matrices `T_A` with `T_A G^(A,A') = G^(As,A')`, each with a two-sided inverse, and a homeomorphism `e` from an open set with `z₀` in it onto an open set of `ℂ^As` with `e = Q^As` on `St(As)` and `e = T_A Q^A` on `St(A)`;
equal `ψ` gives equal real parts, equal `φ` gives equal imaginary parts. (c) Each map `Q'` with `Q' = Q^As` on `St(As)` and `Q' = T' Q^A` on `St(A)` near `z₀`, with some real matrix `T'` for each `A`, is `e` near `z₀`.
Differences, all to the stronger side: `Q'` is not supposed to be continuous and `T'` is not supposed to be invertible; three clauses more: the permutation `i ↦ i*` exists and is unique, there is a point on no mirror, and an inner point of a star is on no mirror. No theorem is cited.

Notes:

- The Lean statement is a little stronger than the printed one.

One more theorem:

`flat_chart`: `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `OnMir z`: `z` is on a mirror. `As` is `A_*`. `T A` is the matrix `T_A`, with the two-sided inverse `S`. `e` is a homeomorphism of an open set with `z₀` in it onto an open set of `ℂ^As`, equal to `Q^As` on `St(As)` and to `T_A Q^A` on `St(A)`, for each facet `A` at `z₀`; the closed stars at `z₀` cover its source. Equal `ψ` gives equal real parts, equal `φ` equal imaginary parts. The last clause is
"exactly one": each map with the printed form near `z₀` is `e` near `z₀`. The first clause is the remark before the lemma: an inner point of a star is on no mirror.
DIFFERENCE. In the uniqueness the other map is not supposed to be continuous and its matrices are not supposed to be invertible (stronger). No theorem is cited.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodAppendix.flat_chart`: STRONGER than the printed statement A.10: Existence, uniqueness, real invertible T_A, homeomorphism onto an open set, real and imaginary parts as printed. More: uniqueness without continuity of the other map; inner points of a star are on no mirror. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.FlatCoordinates.flatchart_new`: STRONGER than the printed statement A.10: all clauses; in the uniqueness the other map need not be continuous. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.flat_chart`, `LV1.MilnorFibres.FlatCoordinates.flatchart_new` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.flat_chart`: STRONGER than the print: the uniqueness needs less of the second map; added is that a point with all `ψ_a > 0` is on no mirror.

No separate reader has read `LV1.MilnorFibres.FlatCoordinates.flatchart_new`.


## Section A.6: shears, rotations and translations

Printed text:

> *Shears and rotations.* [...] For $t\in\R$ let $\sigma'_t(z)$ be the point of $\St(A)$, for $A$ at $z$, with $Q^A(\sigma'_tz)=Q^A(z)+\ii t\Re Q^A(z)$. In a change (A.11) at $a$ we have $\psi_a=0$, so the coordinate at $a$ does not change under $\sigma_t'$, and (A.11) is real linear. By (A.12) the definition does not depend on $A$. Let $\sigma_t=\zeta^{-1}\sigma'_{-t}\zeta$. By (A.14) it is $Q_{(B)}\mapsto Q_{(B)}+t\Im Q_{(B)}$. Both are one-parameter groups of homeomorphisms of $\cM$. They commute with $W$, so a point and its image have the same stabiliser, and each mirror is preserved. For $|t|<\pi$ put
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

Status: proved. Lean, for every `m ≥ 1`: `MilnorFibres.SymmetriesAllLevels.shear_product_all`, `MilnorFibres.SymmetriesAllLevels.shears_keep_all`, `MilnorFibres.SymmetriesAllLevels.rotation_group_all`, `MilnorFibres.SymmetriesAllLevels.rotation_continued_all`, `MilnorFibres.SymmetriesAllLevels.continued_chart_all`, `MilnorFibres.SymmetriesAllLevels.translations_all`, `MilnorFibres.SymmetriesAllLevels.translation_affine_all`. Lean, for `m ≥ 2`: `MilnorFibres.ShearProduct.shear_product`, `MilnorFibres.Translations.translations`, `MilnorFibres.ShearMirrors.shears_keep`, `MilnorFibres.ShearMirrors.rotation_group`, `MilnorFibres.FlatSymmetries.translation_affine`, `MilnorFibres.FlatSymmetries.rotation_continued`, `MilnorFibres.ChartContinuation.continued_chart`.

The Lean statement, and every difference that a reading found:

`𝓜` is written as the pairs (real part, imaginary part) of vectors of `V`; `Stc A` is `St(A)`, `Std B` is `St'(B)`, `QU A z` is `Q^A(z)`, `QL B z` is `Q_(B)(z)`, `ze` is the multiplication by `ζ`. The theorem gives the family `S = σ'` of homeomorphisms with the printed formula for each facet `A` at `z` (so the definition does not
depend on `A`), its uniqueness, the group law and the continuity in `(t, z)`; the family `Sd = σ` with `ζσ_t = σ'_(-t)ζ`, where `ζ` is injective, so `σ_t = ζ⁻¹σ'_(-t)ζ`, and the formula with `Q_(B)`; and for each `t` with `|t| < π` and each `z ∈ 𝓜` the printed product formula for `ϱ_t`, where `ϱ` is any family with `IsRot`. By `rotation`
(Lemma A.11) there is exactly one such family; `IsRot` lists that it is a one-parameter group of homeomorphisms, keeps the mirrors, commutes with `W` and the scaling, the rule for the complex conjugation, (rotstar) and `ϱ_(π/2) = ζ`. `W` is any finite irreducible Coxeter group and `m ≥ 2`.
That `ϱ_t` is holomorphic on `𝓜°` and that each shear keeps the mirrors is in the next theorems.

The space of the fan is `V × V`, `z = r + i j`. `Stc χ st m A` is `St(A)`, "`A` is at `z`" is `z ∈ Stc χ st m A`, `QU χ st m A z a` is `Q^A(z)_a`, `psiV` is `ψ`; `Wa cs w` is the action of `w` on the vertices and `FUSSRAY.wL cs w` its action on `V × V`; `OnM M b z` says that `z` is on the mirror of the root `b`. `u` is a function on all vertices that is `0` outside `A₀`. `Tr χ st m A₀ u` is the open set of the text. `A₀` is any finite set of vertices; if it is not a face, the set `Tr` is empty.
`translations`: `Tr A₀ u` is open, and there is a partial homeomorphism `τ` with the open source `Tr A₀ u` and the open target `Tr A₀ (-u)` (so the text's "onto an open set" is made explicit) such that for each `z` in the source: (1) `A₀ ⊂ A` for each facet `A` at `z`; (2) the facets at `τ z` are the facets at `z`, and `Q^A(τ z) = Q^A(z) + u` for each of them; (3) `τ z` is the only point with this formula for one facet at `z`; (4) `τ z` is on the mirror of `b` if and only if `z` is, for each root `b`; (5) for `w` in `W` that fixes each vertex of `A₀`, `w z` is in the source and `τ (w z) = w (τ z)`; (6) `τ` is affine in the flat functions: near `z`, in each star the coordinates `Q^A(τ z)` are the coordinates `Q^A(z)` plus the constant `u` (2); `EXTENDM.Aff` is the form of this in the library, from which `EXTENDM.aff_ch` gives the affine rule in flat charts. The proof does not use the shears. `W` finite and irreducible, `m ≥ 2`. No cited theorem.

The mirrors and the group of rotations (`shears_keep`, `rotation_group`): `𝓜` is written as the pairs (real part, imaginary part) of vectors of `V`. `Stc A` is `St(A)`, `QU A z` is `Q^A(z)`, `ze` is the multiplication by `ζ`, `OnM M b z` says that `z` is on the mirror of the root `b`, `OnMir cs z` that it is on some mirror, `wL cs w` is the action of `w`.
`shears_keep`: `S` is any family of homeomorphisms with the printed property of `σ'`, `Sd` any family with `ζ σ_t = σ'_(-t) ζ`; both commute with `W` and keep each mirror. That such families exist, are unique and are continuous one-parameter groups is `ShearProduct.shear_product`; the existence is not repeated here.
`rotation_group`: there is exactly one group `ϱ` with the properties `IsRot` (one-parameter group of homeomorphisms, continuous in `(t, z)`, (rotstar), commutes with `W` and with the positive scaling, keeps each mirror, the rule for the conjugation, `ϱ_(π/2) = ζ`), and it is holomorphic on the regular part.
`FCh χ st m z₀ c`: `c` is a flat chart at `z₀`, a homeomorphism of a neighbourhood onto an open set of `C^n`, such that on each star `St(A)` the coordinates of `c` and the numbers `Q^A_a` are real linear combinations of one another. These charts give the complex structure of `𝓜°` (Lemma A.10).
"Holomorphic on `𝓜°`" is stated so: `ϱ_t` keeps the regular part, and for each `t` and each regular `z₀` there are flat charts at `z₀` and at `ϱ_t(z₀)` in which `ϱ_t` is near `z₀` a complex linear map. This is more than holomorphic. No other hypothesis; `W` is any finite irreducible Coxeter group and `m ≥ 2`.

The translations are affine, and the rotations multiply the continued chart (`translation_affine`, `rotation_continued`): `𝓜` is written as the pairs of vectors of `V`; `Stc χ st m A` is `St(A)`, `QU χ st m A z` is `Q^A(z)`, `Tr χ st m A₀ u` the open set of the text, `u` a function on all vertices that is `0` outside `A₀`; `OnMir cs z`: `z` is on some mirror. `FCh χ st m z₀ c`: `c` is a flat chart at `z₀`, a homeomorphism of a neighbourhood onto an open set of `C^n` such that on each star the coordinates of `c` and the `Q^A_a` are real linear combinations of one another; this is the property of the map `Q` of Lemma A.10, and the local flat functions are the complex combinations of the coordinates of such a `c`.
`translation_affine`: `τ` is any map with the printed formula on the open set; by `Translations.translations` it exists, is unique there and is a homeomorphism onto an open set. For each regular `z₀` of the open set, `τ z₀` is regular, flat charts exist at both points, and for ALL flat charts `c` at `z₀` and `c'` at `τ z₀` there are ONE complex linear map `L` and one vector `b` with `c'(τ z) = L c(z) + b` for all `z` near `z₀`. So for each flat function `g` near `τ z₀` the function `g ∘ τ` is near `z₀` a flat function plus a constant. Flat functions are defined only near regular points, so this is the full text.
`rotation_continued`: `ro` is the group of rotations (`IsRot`; it exists and is unique by `ShearMirrors.rotation_group`), `z₀` is any regular point, `c s` is for each real `s` a flat chart at `ϱ_s z₀`, and for `s'` near `s` the charts `c s'` and `c s` are equal near `ϱ_(s') z₀`: this is `Q` continued along the path. Then `c_t(ϱ_t z₀) = e^(it) c_0(z₀)` for ALL real `t`, with no bound on `|t|`.
`W` finite irreducible, `m ≥ 2`. No cited theorem.

The continuation exists (`continued_chart`): The definitions are those of the module FlatSymmetries. `continued_chart`: for the group `ro` of the rotations, each regular `z₀` and each flat chart `c₀` at `z₀` there is a family `c s`, `s` real, of flat charts at `ϱ_s z₀` such that `c 0` is `c₀` near `z₀`, for `s'` near `s` the charts `c s'` and `c s` agree near `ϱ_(s')z₀`, and `c_t(ϱ_t z₀) = e^(it) c₀(z₀)` for all real `t`. With `FlatSymmetries.rotation_continued` the last formula holds for each such family. `W` finite irreducible, `m ≥ 2`. No cited theorem.

For every `m ≥ 1`, in `ShortProofs/SymmetriesAllLevels.lean`: `shear_product_all`, `shears_keep_all`, `rotation_group_all`, `rotation_continued_all`, `continued_chart_all`, `translations_all` and `translation_affine_all` are the seven statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`. The notes above hold for them too. The command `port_level` makes the proofs from those for `m ≥ 2`, and the kernel checks them. No cited theorem.

Reader verdicts:

- `MilnorFibres.ShearProduct.shear_product`: WEAKER, Section A.6, shears and rotations: Both shear groups and their formulas agree. Missing: they keep the mirrors; the rotation group exists and has the listed properties (here a flow with them is a premise). The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.Translations.translations`: WEAKER, Section A.6, translations: Domain, homeomorphism, formula, mirrors and W-part match (image set and uniqueness are extra); missing: "affine in the flat functions" as one affine map near a point; the theorem gives an affine map for each pair of facet charts only. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ShearMirrors.shears_keep`: SAME, Section A.6, the shears keep each mirror: Both shears keep each mirror, and they commute with W. The shears are premises; `MilnorFibres.ShearProduct.shear_product` gives their existence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ShearMirrors.rotation_group`: WEAKER, Section A.6, the group of rotations: Missing: Q(rho_t z) = e^(it) Q(z) for every t along the continued chart (`MilnorFibres.FlatSymmetries.rotation_continued` gives it), and the product of shears that defines rho_t (`MilnorFibres.ShearProduct.shear_product` gives it). All other properties are there, and the uniqueness. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatSymmetries.translation_affine`: SAME, Section A.6, translations, "is affine in the flat functions": One complex affine map near each regular point, for all flat charts; tau is any map with Q^A -> Q^A + u, which is the printed definition of tau_u. The other clauses of the sentence are in `MilnorFibres.Translations.translations`. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.FlatSymmetries.rotation_continued`: SAME, Section A.6, rotations, Q(rho_t z) = e^(it) Q(z): The printed formula for every continuation of Q along the orbit and all real t. The group rho is a premise; `MilnorFibres.ShearMirrors.rotation_group` gives its existence. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.
- `MilnorFibres.ChartContinuation.continued_chart`: SAME, Section A.6, rotations, Q is continued along the path: The continuation exists from each flat chart at a regular point, with the formula of `rotation_continued`; the same premise on rho. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

The verdicts above are on the statements for `m ≥ 2`. The next ones are on the theorems of `SymmetriesAllLevels`, for every `m ≥ 1`.

Reading for the release `milnor-fibres-v1.3`, by a separate AI reader, among altered and reworded statements (`AuditExtra/readers/release-1.3`):

- `MilnorFibres.SymmetriesAllLevels.shear_product_all`: MATCH, Section A.6: the two groups of shears and the product formula for the rotations. The rotations are a family with the listed properties. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.SymmetriesAllLevels.shears_keep_all`: MATCH, Section A.6: both shears keep each mirror and commute with `W`. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.SymmetriesAllLevels.rotation_group_all`: MATCH, Section A.6: the group of the rotations with its properties, that it is the only one, and that it is holomorphic. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.SymmetriesAllLevels.rotation_continued_all`: MATCH, Section A.6: the formula `Q(ρ_t z) = e^(it) Q(z)` for each continuation of `Q` along the path, for every real `t`. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.SymmetriesAllLevels.continued_chart_all`: MATCH, Section A.6: the continuation of `Q` along the path exists for each chart at the start. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.SymmetriesAllLevels.translations_all`: MATCH, Section A.6: the whole sentence on the translations; "affine" is stated in the coordinates `Q^A`. It says more: the target is named, and the map is the only one with the formula. The reader had the printed passage, the Lean statement and its definitions, and not the proof.
- `MilnorFibres.SymmetriesAllLevels.translation_affine_all`: MATCH, Section A.6: the clause "is affine in the flat functions", in flat charts. The reader had the printed passage, the Lean statement and its definitions, and not the proof.


## Lemma A.11

Printed text:

> Let $z\in\cM$. There is a facet $A$ at $z$ with $\Im Q^A(z)_x\ge0$ for all $x\in A\setminus\supp\psi(z)$. For small $\eps>0$ let $z_1=\varrho_{-\eps}z$ and $A_\eps=\supp\psi(z_1)$. Then $Q^{A_1}(z_1)_x=0$ for each facet $A_1$ at $z_1$ and each $x\in A_1\setminus A_\eps$. The smallest flat that contains $z$ is spanned by the $y_v$, $v\in A_\eps$, and has dimension $|A_\eps|$. The face $A_\eps$ is empty only for $z=0$.

Status: proved. Lean: `MilnorFibres.PeriodAppendix.tilt_flat`. For every `m ≥ 1`: `AllLevels.tilt_flat`.

The Lean statement, and every difference that a reading found:

`W` is any finite irreducible Coxeter group, with either two-colouring, and `m ≥ 2`. There is no other hypothesis and no cited theorem. `𝓜 = V_ℂ` is written as the pairs `(z.1, z.2)` of the real and the imaginary part, with the topology of a real vector space of
finite dimension. `Stc A` is `St(A)`, `QU A z` is `Q^A(z)`, `psiV z` is `ψ(z)`; "a facet `A` at `z`" is `z ∈ Stc A`. A vertex `v` is a class of pairs (place, vector), whose vectors are `± y_v`, so `SpanY E` is the span of the `y_v`, `v ∈ E`. `FlatOf z` is the real flat of the vectors
that are orthogonal to each root `b` with `b(z) = 0`. It is contained in each flat whose complexification contains `z`, and its own complexification contains `z`. `E` is `A_ε`.
DIFFERENCES. (a) The paper builds `ϱ_t` from shears. Here a group of rotations is a family with the properties `IsRot` listed above; `rotation` proves that there is exactly one such family, and `tilt` holds for it. That the product of shears of the paper has these properties is not
stated here. (b) The paper also says that `ϱ_t` is holomorphic on the regular part. `IsRot` does not list this, and the lemma does not use it. (c) The order of the proofs: the paper proves the lemma before Theorem 3.5 and uses it there. Here `rotation` uses the theorem on the
period map of the library, whose proof does not use this lemma. So there is no circle, but the proof of the paper in this place is not the one that is checked. `tilt` itself takes the group of rotations as given and does not use the period map.
In this theorem the first clause is the existence and the uniqueness of the group `ϱ_t`, and the second clause is the lemma for it.

Reader verdicts:

- `MilnorFibres.PeriodAppendix.tilt_flat`: SAME as the printed statement A.11: All five printed claims, with the weak inequality Im Q >= 0. The rotation group is given as the unique group with the properties that the print proves for rho_t, not as the printed product of shears. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.tilt_flat` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.tilt_flat`: SAME as the print; added is that the rotation group is the only one with the listed properties.


## Lemma A.12

Printed text:

> \begin{enumerate}
> \item Let $k\in I_1$ and $b=(-1,k)$. For $0\le j<m$ the previous complement of $b[-j]$ among the complements of $O\setminus\{v_k\}$ is $b[-j-1]$, and the sum in (A.4) is empty. The previous complement of $b[-m]$ is $\sh^{-1}b$, with $c_e=\Gamma_{ik}$ at $e=\sh^{-1}(0,i)$, $i\in I_0$.
> \item Let $i\in I_0$. The previous complement of $(0,i)$ is $(-2,i)$, with $c_e=\Gamma_{ik}$ at $e=(-1,k)$, $k\in I_1$. For $0\le j<m$ the previous complement of $(-2,i)[-j]$ is $(-2,i)[-j-1]$, with an empty sum, and $(-2,i)[-m]=\sh^{-1}(0,i)$.
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.BaseComplements.base_new`, `MilnorFibres.PeriodAppendix.base_complements`.

The Lean statement, and every difference that a reading found:

A cluster is the set of all lifts of its labels, so `O` is the set of the shifts of the places `(0,i)`, `(-1,k)`, and `O ∖ {v_k}` is `Rem O (-1,k)`. `Prev N b p S e c` says: `p` is the previous complement of `b` for `N`, and `d_p + d_b = ∑ c_i d_(e i)`, `l_p + l_b = ∑ c_i l_(e i)`, `i ∈ S`; the vectors `d_e` of a facet are independent, so the lifts that are not named have the number `0`. `dn`, `up` are `x ↦ x[-1]`, `x ↦ x[1]`; `Γ_ik = -⟨α_i, α_k⟩` is `Gam`; `shk (-1)` is `sh⁻¹`.
Clause 1: `O` is an `m`-cluster. Clause 2 is part (1), clause 3 is part (2) of the lemma, in the order of the print, with `(-2,i)[-m] = sh⁻¹(0,i)` at the end. `W` is any finite irreducible Coxeter group and `m ≥ 1` (print: `m ≥ 2`). The relation is given for the vectors `d` and also for the vectors `l`. No difference in content. No theorem is cited.

One more theorem:

`base_complements`: A cluster is the set of all lifts of its labels, so `O` is the set of the shifts of the places `(0,i)`, `(-1,k)`, and `O ∖ {v_k}` is `Rem O (-1,k)`. `Prev N b p S e c` says: `p` is the previous complement of `b` for `N`, and `d_p + d_b = ∑ c_i d_(e i)`, `l_p + l_b = ∑ c_i l_(e i)`, `i ∈ S`; the vectors `d_e` of a facet are independent, so the lifts that are not named have the number `0`. `dn`, `up` are `x ↦ x[-1]`, `x ↦ x[1]`; `Γ_ik = -⟨α_i, α_k⟩` is `Gam`; `shk (-1)` is `sh⁻¹`.
Clause 1: `O` is an `m`-cluster. Clause 2 is part (1), clause 3 is part (2) of the lemma, in the order of the print, with `(-2,i)[-m] = sh⁻¹(0,i)` at the end. `W` is any finite irreducible Coxeter group and `m ≥ 1` (print: `m ≥ 2`). The relation is given for the vectors `d` and also for the vectors `l`. No difference in content. No theorem is cited.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodAppendix.base_complements`: STRONGER than the printed statement A.12: Both parts with the printed complements and coefficients Gamma_ik. More: m = 1, the same relation for the vectors l, and the base set is an m-cluster. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.BaseComplements.base_new`: STRONGER than the printed statement A.12: both parts, for m >= 1; it also says that O is a cluster. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.


## Proposition A.13

Printed text:

> There is a homeomorphism $\Psi\colon\cM\to\VC$ with $\Psi(0)=0$ and $\Psi(C)=C$ that commutes with $W$, complex conjugation and $\zeta$ and satisfies $\Psi(r^\kappa z)=r\Psi(z)$ for $r>0$ and $\Psi(\varrho_{\kappa t}z)=e^{\ii t}\Psi(z)$ for $t\in\R$. For the functions $q_j$ of Lemma 3.2, scaled suitably, $q_j\circ\Psi=Q_j$ on $C$, with $Q_j$ as in (A.17). The restriction of $\Psi$ to $\cM^\circ$ is a biholomorphic map onto $\Vreg$, and $f\mapsto f\circ\Psi$ is an isomorphism from the local system of the flat functions onto $\cS^{\cM}$ that maps the real flat functions to the real ones. If we join $\inter\St(O)$ with $C$ by the paths of the first line of (A.17), then $\Psi$ carries the loops $T_j$ of (A.16) to the loops $T_j$ of (3.3). If we join it with $\zeta^{-m}C$ by the paths of the second line, then $\Psi$ carries them to the images of the loops $T_j$ of (3.3) under the multiplication by $\zeta^{-m}$.

Status: proved. Lean: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.BaseLoops.full_c_new`, `MilnorFibres.BaseLoops.qc_path_new`, `MilnorFibres.BaseLoops.loopO_new`, `MilnorFibres.BaseLoops.loop_mono_new`, `MilnorFibres.BaseLoops.hf_dj_new`, `MilnorFibres.PeriodAppendix.full_period_map`. Column `second_proof`: `MilnorFibres.PeriodMap.period_of`. For every `m ≥ 1`: `RealForms.full_period_map_real`, `AllLevels.full_period_map`, `LV1.MilnorFibres.BaseLoops.full_loops_new`, `LV1.MilnorFibres.BaseLoops.full_c_new`, `LV1.MilnorFibres.BaseLoops.qc_path_new`, `LV1.MilnorFibres.BaseLoops.loopO_new`, `LV1.MilnorFibres.BaseLoops.loop_mono_new`.

The Lean statement, and every difference that a reading found:

`full_loops_new`: there is a homeomorphism `Ψ` of `𝓜` onto `V_ℂ` with `FullSt` (`Ψ(0) = 0`, `Ψ(C) = C`, `Ψ` commutes with `W`, the conjugation and `ζ`, the two scaling rules, flat charts), there are functions `p_l` with the properties of Lemma 3.2 and the scaling (3.3) (`PNorm`) with `Q_l = q_l ∘ Ψ` on `C`, `q_l = uS l * p_l`; and for each `j`, all `x_l > 0`, `l ≠ j`, all small `δ = x_j > 0` and both lines of (A.17) (`σ = false`, `σ = true`) there is a loop path `γ` of the kind of the paper (`IsLoop`)
such that the image under `Ψ` of the path "back along the joining path, `γ`, `s_j` of the joining path" is homotopic with fixed ends, in the regular part of `V_ℂ`, to the half turn `T_j` at the point of `C`, for the second line multiplied by `ζ^(-m)`.
`full_c_new` is the part without the loops. `qc_path_new`: the two joining paths and the values of the continuations. `loopO_new`, `loop_mono_new`: the loop path and its monodromy. `hf_dj_new`: the half turn is in the convex set with which (3.3) is stated.
Differences: the print scales `Ψ`, here the common factor is in the `p_l` ("scaled suitably"); the print identifies loops up to homotopy with no word on `δ`, here the statement is for all small `δ`; the compared path is one explicit path for each `δ`. `W` is any finite irreducible Coxeter group, `m ≥ 2`, any two-colouring. No published theorem is cited.

DIFFERENCES TO THE PROOF AS PRINTED. Lemma A.17 and Proposition A.16 are quoted from `Library/`, as the text quotes them. The extension of the evaluation over `0` is a part of the Lean statement of Lemma A.17. The Lean statement of Proposition A.16 has one global coordinate; `period_of` uses only the local models. The Lean proofs of these two statements in `Library/` take the period theorem of the library, so the order in Lean differs from the print below them, without a circle.

Notes:

- There is no circle. `PeriodMap.period_of` certifies the printed proof with Proposition A.16 and Lemma A.17 as hypotheses: it uses no period theorem.
- The six theorems above have no such hypothesis. Where they need Proposition A.16 and Lemma A.17, they take them from `Library/`, where their proofs use a period theorem that was proved in another way (`MPO.period`). So for these two statements the order in Lean is not the printed order.
- The Lean statement of Proposition A.16 in `Library/` has one global coordinate on the whole space. The print does not claim this. `period_of` uses the local models only.

One more theorem:

`full_period_map`: `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. The first clause: the rotation group `ϱ_t` of the text before Lemma A.11 exists and is unique (`IsRot`). Then there is a homeomorphism `Ψ` with `FullSt`: `Ψ(0) = 0`, `Ψ(C) = C`, it commutes with `W`, the conjugation and `ζ`, the two scaling rules, and in a flat chart it is given by flat functions of level `m`. `p` are functions with the properties of Lemma 3.2 (`PNorm`), `q_l = uS l * p_l`,
and `Q_l = q_l ∘ Ψ` on `C`. For each node `j`, all `x_l > 0`, `l ≠ j`, all small `δ = x_j > 0` and both lines of (A.17) (`σ = false`, `σ = true`) there is a path `γ` of the kind that defines the loop `T_j` of (A.16), such that the image under `Ψ` of "back along the joining path, `γ`, `s_j` of the joining path" is homotopic with fixed ends, in the regular part of `V_ℂ`, to the half turn that defines `T_j` in (3.3), for the
second line multiplied by `ζ^(-m)`.
DIFFERENCES. "Scaled suitably": the common factor is put into the `p_l`, not into `Ψ`. The loops are compared by one explicit path for all small `δ`; that two paths of this kind are homotopic is not stated. `W` is irreducible; for products the paper takes the product of the maps in the text after the proposition. No theorem is cited.

The sentence on the restriction of `Ψ` to `𝓜°` and on the real flat functions has no verdict of its own in the first list below. In Lean it is in two places: the clause on flat charts of `FullSt` (near each regular point the flat coordinates are a frame of flat functions of `Ψ`), and the clause `perR` of `IsPR` in `K1.Z3Per.thm_period`, for every `m ≥ 1` (these flat functions belong to the real structure `R`). That `Ψ` maps `𝓜°` onto `V^reg` follows because `Ψ` commutes with `W`. `RealForms.full_period_map_real` has the sentence as one clause, for every `m ≥ 1`; see the end of this entry.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodAppendix.full_period_map`: SAME as the printed statement A.13: All printed symmetries and scaling laws, q_j o Psi = Q_j on C with one common scale, and both loop statements (first and second line of (QC)) as homotopies with fixed ends for all small x_j. The loop is given by its defining path; independence of the choice of path is not stated, and the print does not claim it in the proposition. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.BaseLoops.full_loops_new`: SAME as the printed statement A.13: the symmetries, the scaling laws, q_j o Psi = Q_j on C and both statements on the loops. The rotation group is a premise; `MilnorFibres.PeriodAppendix.full_period_map` also has its existence. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.BaseLoops.full_c_new`: WEAKER than the printed statement A.13: all but the loops, which `full_loops_new` and `full_period_map` have. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.BaseLoops.qc_path_new`: WEAKER than the printed statement A.13: one step, the joining paths and the values (A.17) along them; that text is there without loss. `full_loops_new` has the proposition. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.BaseLoops.loopO_new`: WEAKER than the printed statement A.13: one step, the loop path that starts in the star of O and its monodromy. `full_loops_new` has the proposition. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.BaseLoops.loop_mono_new`: WEAKER than the printed statement A.13: one step, the loops for a given period map. `full_loops_new` has the proposition. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.BaseLoops.hf_dj_new`: WEAKER than the printed statement A.13: one step, the half turn stays in the set with which (3.3) is stated. `full_loops_new` has the proposition. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.PeriodMap.period_of`: WEAKER than the printed statement A.13: the map, with Proposition A.16 and Lemma A.17 as hypotheses. Missing: the scaling, the rotation, the functions Q_j and the loops. `full_loops_new` has all of it without these hypotheses. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.

For every `m ≥ 1`: `RealForms.full_period_map_real`, `AllLevels.full_period_map`, `LV1.MilnorFibres.BaseLoops.full_loops_new`, `LV1.MilnorFibres.BaseLoops.full_c_new`, `LV1.MilnorFibres.BaseLoops.qc_path_new`, `LV1.MilnorFibres.BaseLoops.loopO_new`, `LV1.MilnorFibres.BaseLoops.loop_mono_new` (`ShortProofs/RealFlatFunctions.lean`, `ShortProofs/AppendixAllLevels.lean`, `ShortProofs/AllLevelsPaths.lean`, `ShortProofs/AllLevelsLoops.lean`).

`RealForms.full_period_map_real` has all clauses of `AllLevels.full_period_map`, and for the same `Ψ` these: `z` is on no mirror if and only if `Ψ(z)` is regular; each point outside the mirrors has a flat chart; for each flat chart `c` and each point `z` of it, the functions `f ∘ Ψ`, `f` a flat function near `Ψ(z)`, are exactly the complex combinations of the components of `c`, and `f` is a real flat function if and only if `f ∘ Ψ` is a real combination of them.
`R` is the real structure of Section 3 (`IsRl`); it exists and is unique. A flat chart (`FlatCh`) is a map with `c = T_A Q^A` and `Q^A = S_A c` on each `St(A)` with real matrices, so its components are a basis of the real form of the local system. The sentence of the print on the flat functions is therefore one clause here. That `Ψ` is biholomorphic is in Proposition A.16. `W` is irreducible. No cited hypothesis.

The other theorems of this list are the statements above with `1 ≤ m` in the place of `2 ≤ m`.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.full_period_map`: WEAKER than the print: the words "that maps the real flat functions to the real ones" are missing. `RealForms.full_period_map_real` has them.

No separate reader has read `RealForms.full_period_map_real`, `LV1.MilnorFibres.BaseLoops.full_loops_new`, `LV1.MilnorFibres.BaseLoops.full_c_new`, `LV1.MilnorFibres.BaseLoops.qc_path_new`, `LV1.MilnorFibres.BaseLoops.loopO_new`, `LV1.MilnorFibres.BaseLoops.loop_mono_new`.


## Lemma A.14

Printed text:

> \begin{enumerate}
> \item $P_v$ is well defined, continuous and $W'$-equivariant. If $P_v(z)\in\St((A\setminus v)')$, then $z\in\St(A)$. So the fibre over a point $p\in\St((A\setminus v)')$ is the set of the points of $\St(A)$ with $Q^A|_{A\setminus v}=Q^{(A\setminus v)'}(p)$ and $Q^A_v\in\R_{>0}+\ii\R$.
> \item $z$ is on a mirror of $W$ if and only if $P_v(z)$ is on a mirror of $W'$.
> \item $P_v$ induces a homotopy equivalence $\St(v)^\circ/W'\to(\cM')^\circ/W'$, where $^\circ$ means without the mirrors, and carries the loops $T_l$, $l\ne j$, of (A.16) to those of $W'$.
> \item Let $\omega_l'$, $l\neq j$, be the dual basis for $W'$, and let $\zeta'$ be multiplication by $e^{\pi\ii/D_c}$ on each $V_c$. For $x_l>0$ we have $P_v(\sum x_l\omega_l)=\sum_{l\ne j}x_l\omega_l'$ if $j\in I_0$, and $P_v(\zeta^{-m}\sum x_l\omega_l)=\zeta'^{-m}\sum_{l\ne j}x_l\omega'_l$ if $j\in I_1$. At these points $Q_l=Q_l'\circ P_v$ for $l\neq j$, with the branches (A.17).
> \end{enumerate}

Status: proved. Lean: `MilnorFibres.LoopProjection.proj_full_new`, `MilnorFibres.LoopProjection.projW_new`, `MilnorFibres.LoopProjection.loops_exist_new`, `PLZ5.vertex_projection`. For every `m ≥ 1`: `LV1.MilnorFibres.LoopProjection.proj_full_new`, `LV1.MilnorFibres.LoopProjection.projW_new`, `LV1.MilnorFibres.LoopProjection.loops_exist_new`, `LV1.PLZ5.vertex_projection`.

The Lean statement, and every difference that a reading found:

`P` lists the components of `I ∖ {i}`, `i` is the `j` of the paper, `𝓜'` is the product over the components; `v = [v_i; ω_i]`, as in the paper. `projW_new` is `ProjSt`: (1) `P_v` is the one solution of the equations `Q^(A ∖ v)'(P_v(z)) = Q^A(z)|_(A ∖ v)`, continuous, equivariant, with the description of the fibres; (2) `z` is on a mirror if and only if a component of `P_v(z)` is; (3) the map of the quotients by `W'` is a homotopy equivalence; (4) the two points and the values `Q_l = Q'_l ∘ P_v` with the branches `QC` of (A.17), given by their values.
`proj_full_new` adds the loops: `P_v` carries `O` to `O'`, the interior of `St(O)` into that of `St(O')`, and each loop path for `T_l`, `l ≠ j` (`IsLoop`), to a loop path for `T_l` in the component of `l`, constant in the others, on no mirror and with `ψ_v > 0` on the way. `loops_exist_new`: loop paths exist.
`IsLoop l γ`: `γ` starts in the interior of `St(O)`, `Q_l` turns by `(m+1)π`, the other coordinates of the first chart stay, all facets on the way contain `O ∖ {v_l}`, no point is on a mirror, the end is in the interior of `St(s_l O)`. It does not say that two loop paths are homotopic. `W` is irreducible, `m ≥ 2`; the print takes products for reducible groups. No theorem is cited.

DIFFERENCE TO THE PROOF AS PRINTED. In (3) the print combines local sections by a partition of unity and takes the mean over `W'`. Here one coordinate on all fibres, equal to `Q^A_v` up to an imaginary translation on each fibre, is taken from the library (`fibre`); its level `1` is a section, and it is equivariant, so the mean does not change it.

Notes:

- In rank one `loops_exist_new` uses the period theorem of `Library/` (`MPO.period`).

One more theorem:

`vertex_projection`: `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `P` is the list of the connected components of the diagram without the node `i` (the `j` of the paper), `W_c` the group of `P c`, `𝓜'` the product of the spaces of the components, `v = v_i = [(0,i); ω_i]` or its counterpart for the other colour (`LINKM.vt`). The first clause: the star data exist (Lemma A.6). Then the lemma is stated for EACH choice `(κ, τ)` of the star data: there is a map `Pv` with the printed definition (`IsStarProj`), each map with this definition agrees with it on `St(v)` ("well defined"), and it has the properties (1) to (4). `StV` is `St(v) = {ψ_v > 0}`. `Lk c A` is the part of
`(A ∖ v)'` in the component `c`. `ProjSt` is (1): one solution of the equations, continuous, `W'`-equivariant, the lifting of facets and the description of the fibres; (2): `z` is on a mirror if and only if a component of `P_v(z)` is; the first half of (3): the map of the quotients by `W'` is a homotopy equivalence; (4): the two points and the values
`Q_l = Q'_l ∘ P_v` with the branches (A.17), given by their values. The last three clauses are the loops of (3): `O` goes to `O'`, the interior of `St(O)` goes into that of `St(O')`, and each loop path for `T_l` goes to a loop path for `T_l` in the component of `l` and is constant in the other components.
DIFFERENCES. "Carries the loops `T_l` to those of `W'`" is stated for the paths that define the loops (`IsLoop`); that two such paths for one `l` are homotopic is not stated. `W` is irreducible; `W'` is a product. No theorem is cited.

Reader verdicts of this theorem:

- `PLZ5.vertex_projection`: STRONGER than the printed statement A.14: Parts (1) to (4) for each choice of the star data, with the rotated chamber point for j in I_1. More: the map is unique on St(v); each fibre meets each value with positive real part exactly once. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `MilnorFibres.LoopProjection.proj_full_new`: SAME as the printed statement A.14: parts (1) to (4), with the loops. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.LoopProjection.projW_new`: WEAKER than the printed statement A.14: parts (1), (2), (4) and the homotopy equivalence of (3), with the data of Lemma A.6 on the star as hypotheses. Missing: the loops. `proj_full_new` has all of it without these hypotheses. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `MilnorFibres.LoopProjection.loops_exist_new`: WEAKER than the printed statement A.14: one step, loop paths exist. `proj_full_new` has the lemma. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.

For every `m ≥ 1`: `LV1.MilnorFibres.LoopProjection.proj_full_new`, `LV1.MilnorFibres.LoopProjection.projW_new`, `LV1.MilnorFibres.LoopProjection.loops_exist_new`, `LV1.PLZ5.vertex_projection` (`ShortProofs/AllLevelsProjection.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

No separate reader has read `LV1.MilnorFibres.LoopProjection.proj_full_new`, `LV1.MilnorFibres.LoopProjection.projW_new`, `LV1.MilnorFibres.LoopProjection.loops_exist_new`, `LV1.PLZ5.vertex_projection`.


## Lemma A.15

Printed text:

> Let $N_v=\{z\in\St(v):\widetilde P_v(z)\in B'\}$. The function $h=Q_j-g\circ\widetilde P_v$, with the branches given on $C^j$, is single-valued and $W'$-invariant on $N_v^\circ$ and extends continuously to $N_v$.

Status: proved. Lean: `PLZ5.lem_h_ball`, `PLZ5.lem_h`, `PLZ5.height_function`. For every `m ≥ 1`: `LV1.PLZ5.lem_h_ball`, `LV1.PLZ5.lem_h`, `LV1.PLZ5.height_function`.

The Lean statement, and every difference that a reading found:

`lem_h_ball` is the lemma for each finite irreducible `W`, each two-colouring, `m ≥ 2` and each vertex `j = i`; the data are those of `lem_h` and are explained there. There are `B0` and one function `h` such that for each convex open `W'`-invariant neighbourhood `B' ⊆ B0` of 0 (`IsBl`; each small ball of an invariant norm is of this kind) `h` has all properties of `IsLemH` on `N_v = {z ∈ St(v) : P̃_v(z) ∈ B'}`, and each point of `N_v°` is the end of a path in `N_v°` that starts in `C^j` (`Reach`). So `h(z)` is the value of the continuation of `Q_j - g ∘ P̃_v` along each such path, and there is such a path: the function is one-valued on `N_v°`, `W'`-invariant, and `h` is its continuous extension to `N_v`. No cited hypothesis, no computation.

`lem_h`, for each finite irreducible `W`, each two-colouring, `m ≥ 2`, each vertex `j = i`, each list `P` of the components of `I - j`. `Pv` has all properties of Lemma A.14 (`ProjSt`). `Ψ = uM Φ'` and `Ψ' = (uM (Φ c))_c` are the maps of Proposition A.13 (any period maps; they exist), `p`, `p'` the functions of Lemma 3.2 with (3.3) and `Q_l = q_l ∘ Ψ` on `C` (`PNorm`; they exist). `z_v = e ω_j`, `e = 1` for `j ∈ I_0`, `e = ζ^(-m)` for `j ∈ I_1` (`zq`); `chS` is the point `e ∑ x_l ω_l` of `C^j`. `IsPc` is the coordinate `P` with the equation of the text for it; it exists. `s` is each `W'`-equivariant holomorphic section with `s(0) = z_v` (`IsSec`); it exists; the print also asks for values in `z_v + V'_ℂ`, so the statement here is for more sections. `N` is an open `W'`-invariant neighbourhood of 0 in place of the small ball `B'`: all clauses pass to each smaller invariant neighbourhood, so to each small ball. The clauses of `IsLemH`: `h` is continuous on `N_v` with the mirrors (`ext`), `W'`-invariant (`inv`), on `C^j` it is `Q_j - g ∘ P̃_v` with the branches of the print (`ch`; `q_j(e x) = p_j(x)`), and it is one-valued (`one`): along each path in `N_v°` from `C^j` the two branches have continuations `G`, `H`, and `h(γ t) = G_t(γ t) - H_t(P̃_v(γ t))` for each pair of continuations. No cited hypothesis, no computation. (A.20) is not used and not stated here.

One more theorem:

`height_function`: `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. `P` is the list of the connected components of the diagram without the node `i` (the `j` of the paper), `W_c` the group of `P c`, `𝓜'` the product of the spaces of the components, `v = v_i = [(0,i); ω_i]` or its counterpart for the other colour (`LINKM.vt`). The lemma is for EACH choice of the star data and the map `P_v` that they define (`IsStarProj`, unique on `St(v)`). `p` is EACH system of functions with the properties of Lemma 3.2 (`IsWall`: real and positive on the chamber, `0` on the wall, `α_l^(m+1)` times a unit near the wall, the monodromy formula; `q_l = i^m p_l` for the second colour); no scale is
fixed. `Φ c` is each period map of `W_c`; the clause with `FullSt` says that it is, in coordinates, a map `Ψ` with the properties of Proposition A.13 for `W_c` other than the clauses on the loops (these are `full_loops_new`, which gives one such map), so the `Φ c` together are `Ψ'`. `p' c` are the functions of `W_c` with `Q'_l = q'_l ∘ Ψ'`. `IsPc` is the admissible coordinate `P` with `q_l = q'_l ∘ P`; `IsSec` is the section with `s(0) = z_v`; both exist. `IsBl` is a convex open `W'`-invariant neighbourhood of 0;
the balls of an invariant norm are such sets. `IsLemH`: `h` is continuous on `N_v`, `W'`-invariant, equal to `Q_j - g ∘ P̃_v` on `C^j`, and along each path in `N_v°` from `C^j` it is the difference of the two continuations. `Reach`: each point of `N_v°` is the end of such a path. So the function is one-valued on `N_v°`, and `h` is its continuous extension.
DIFFERENCES. "Small ball" is "each small convex open invariant neighbourhood" (stronger). The print asks for a section with values in `z_v + V'_ℂ`; here each equivariant holomorphic section is allowed (stronger). The scale of the `p' c` is fixed by `Ψ'`, as in the print. The proof is not the printed one: it needs no induction and no generators of the braid group. No theorem is cited.

Reader verdicts of this theorem:

- `PLZ5.height_function`: STRONGER than the printed statement A.15: h is one-valued (all continuations along all paths in the region give h, and each regular point is reached), W'-invariant and continuous on N_v. More: each small convex open invariant neighbourhood in place of a ball, each admissible section, each period map of W'. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `PLZ5.lem_h_ball`: SAME as the printed statement A.15: all clauses, for the small balls as printed. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.
- `PLZ5.lem_h`: WEAKER than the printed statement A.15: the function h, its invariance and its values along the paths. Missing: that each regular point of N_v is the end of such a path; `PLZ5.lem_h_ball` and `PLZ5.height_function` have this. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.

For every `m ≥ 1`: `LV1.PLZ5.lem_h_ball`, `LV1.PLZ5.lem_h`, `LV1.PLZ5.height_function` (`ShortProofs/AllLevelsProjection.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

No separate reader has read `LV1.PLZ5.lem_h_ball`, `LV1.PLZ5.lem_h`, `LV1.PLZ5.height_function`.


## Proposition A.16

Printed text:

> $\cM\setminus\{0\}$ has exactly one structure of a complex manifold that extends that of $\cM^\circ$. The group $W$, the maps $\varrho_t$ and $\zeta$ act on it by holomorphic maps, and complex conjugation by an antiholomorphic map. Each $z\in\cM\setminus\{0\}$ has a neighbourhood that is isomorphic, together with the action of $W_z$ and the affine structure of the regular part, to a neighbourhood of a point of $\VC$ whose stabiliser is conjugate to $W_z$.

Status: proved. Lean: `PLZ5.mfd`, `MilnorFibres.PeriodAppendix.complex_structure`. For every `m ≥ 1`: `AllLevels.complex_structure`, `LV1.PLZ5.mfd`.

The Lean statement, and every difference that a reading found:

A structure of a complex manifold on `𝓜 ∖ {0}` is a maximal atlas of homeomorphisms `c` from open subsets of `𝓜 ∖ {0}` onto open subsets of `ℂ^B` with holomorphic changes of charts (`IsCx`). Holomorphic means complex `C¹` on an open set (`ContDiffOn ℂ 1`), which is
the same as holomorphic. "Extends that of `𝓜°`" means that the flat charts of the regular part are in the atlas (`FlatCh`: on each star `St(A)` in its source `c = T_A Q^A` with a real invertible `T_A`, as in Lemma A.10; `flat_ex` in the file shows that they cover the regular part).
`ϱ_t` is `ro`, a family with the properties `PLZ5.IsRot` of the rotation; they determine it (`PLZ5.IsRot.uniq`), and `PLZ5.rt_rot` gives one. The statement on the local model is proved in a stronger form: one isomorphism `u` of all of `𝓜` onto `V_ℂ` (in coordinates) that commutes with `W`; the stabiliser of `u(z)` is `W_z` itself. The paper proves the proposition by
induction before the period theorem and uses it there; here the order is reversed: the proposition is deduced from the period theorem, which has a proof in `Library/` that does not use it. Hypotheses: every finite irreducible `W`, each two-colouring, `m ≥ 2`; no cited hypothesis.

One more theorem:

`complex_structure`: A structure of a complex manifold on `𝓜 ∖ {0}` is a maximal atlas of homeomorphisms `c` from open subsets of `𝓜 ∖ {0}` onto open subsets of `ℂ^B` with holomorphic changes of charts (`IsCx`). Holomorphic means complex `C¹` on an open set (`ContDiffOn ℂ 1`), which is
the same as holomorphic. "Extends that of `𝓜°`" means that the flat charts of the regular part are in the atlas (`FlatCh`: on each star `St(A)` in its source `c = T_A Q^A` with a real invertible `T_A`, as in Lemma A.10; by Lemma A.10 they cover the regular part).
`ϱ_t` is the rotation of `PLZ5.rotation`. The statement on the local model is proved in a stronger form: one isomorphism `u` of all of `𝓜` onto `V_ℂ` (in coordinates) that commutes with `W`; the stabiliser of `u(z)` is `W_z` itself. The paper proves the proposition by
induction before the period theorem and uses it there; here the order is reversed: the proposition is deduced from the period theorem, whose proof here does not use it. Hypotheses: every finite irreducible `W`, each two-colouring, `m ≥ 2`; no cited hypothesis.
In this theorem the first clause is the existence and the uniqueness of the group `ϱ_t`; `ϱ_t` is holomorphic for this group. DIFFERENCE. One global isomorphism in place of the local ones, with equal stabilisers in place of conjugate ones (stronger).

Reader verdicts of this theorem:

- `MilnorFibres.PeriodAppendix.complex_structure`: STRONGER than the printed statement A.16: Existence and uniqueness of the complex structure, holomorphic W, rho_t and zeta, antiholomorphic conjugation. More: one global W-equivariant isomorphism with V_C minus 0 that respects the flat charts, which gives the printed local one with equal stabilisers. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `PLZ5.mfd`: STRONGER than the printed statement A.16: all clauses, with one global isomorphism in place of the local ones. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.complex_structure`, `LV1.PLZ5.mfd` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.complex_structure`: STRONGER than the print: the local models are given by one global `W`-equivariant coordinate.

No separate reader has read `LV1.PLZ5.mfd`.


## Lemma A.17

Printed text:

> $\mathcal B(X)$ is isomorphic to $\PP^{k-1}$, and $\cO(1)$ is the hyperplane bundle.

Status: proved. Lean: `PLZ5.Pk`, `MilnorFibres.PeriodAppendix.quotient_projective`. For every `m ≥ 1`: `AllLevels.quotient_projective`, `LV1.PLZ5.Pk`.

The Lean statement, and every difference that a reading found:

The flat is given by a set `S` of roots: `XR S = {v : ⟨b, v⟩ = 0, b ∈ S}`, and each flat has this form; a point of `𝓜` is fixed by `W_X` if and only if it is on the mirrors of the roots of `S`. The lemma is stated for each `S`, also for `k = 0`. `𝓑(X)` is `Quot (OrbR S)` with the
quotient topology. The isomorphism of complex manifolds and of line bundles is stated on the total spaces: `u` is a chart of the unique complex structure `𝒜` (`u0 u ∈ 𝒜`, `𝒜 = At0 u`) that maps `X_𝓜` onto `X_ℂ ∖ {0}` and `*` to the scalar multiplication. `X_𝓜 → 𝓑(X)` and
`X_ℂ ∖ {0} → ℙ(X_ℂ)` are the principal `ℂ^*`-bundles that define the complex structures of the quotients and all bundles `𝒪(l)`, so this is an isomorphism `𝓑(X) → ℙ^(k-1)` that carries `𝒪(1)` to the hyperplane bundle. The induced homeomorphism of the quotients and the global
sections of `𝒪(1)` (the linear forms of `X_ℂ`) are stated in addition. The paper proves the lemma before the period theorem and uses it there; here it is deduced from the period theorem of `Library/`, which does not use it. Every finite irreducible `W`, each two-colouring, `m ≥ 2`; no cited
hypothesis.

One more theorem:

`quotient_projective`: `W` is any finite irreducible Coxeter group, with either two-colouring `χ`. `st` is the map `i ↦ i*` with `F_h α_i = -α_(i*)` (it exists and is unique, `star_node`). A point `z = p + i q` of `𝓜 = V_ℂ` is the pair `(p, q)`. The first two clauses: the rotation group and the complex structure `𝒜` of `𝓜 ∖ {0}` exist and are unique (A.11, A.16). `stA t z` is `e^t * z`. The third clause: the action is free modulo `2πiℤ`, so `ℂ^*` acts freely. A flat `X` is given by a set `S` of roots, `XR S = {v : ⟨b, v⟩ = 0, b ∈ S}`; each flat has this form. `XMo S` is `X_𝓜`, `XC S` is `X_ℂ`, of complex dimension
`dim_ℝ X = k`. `Quot (OrbR S)` is `𝓑(X)` with the quotient topology, and `ℙ ℂ (XC S)` is `ℙ^(k-1)`. `e` is the homeomorphism that `u` gives. `SecB l U f`: `f` is a section of `𝒪(l)` over the open set `U` of `𝓑(X)`, as the paper defines it (holomorphic for the atlas `𝒜` on the inverse image of `U`, `f(e^t * z) = e^(lt) f(z)`). `SecP l U F`: `F` is
holomorphic and homogeneous of degree `l` on the cone over `U`, that is, a section of `𝒪(l)` of the projective space, `𝒪(1)` the hyperplane bundle. For `l = 0` the clause says that `e` is an isomorphism of complex manifolds, for `l = 1` that `𝒪(1)` is the hyperplane bundle. The last clause: the global sections of `𝒪(1)` are the linear forms of `X_ℂ`.
DIFFERENCES. `𝓑(X)` is not a manifold object of the library: its complex structure is given by its holomorphic functions on open sets, and a line bundle by its sections on open sets. The proof is not the printed one: it uses the period theorem and Liouville, not the theory of compact complex manifolds. No theorem is cited.

Reader verdicts of this theorem:

- `MilnorFibres.PeriodAppendix.quotient_projective`: SAME as the printed statement A.17: For each flat: a homeomorphism of B(X) with P(X_C), dim X_C = dim X = k, which carries the sections of O(l) over each open set to the homogeneous holomorphic functions of degree l (l = 0 gives the complex structure, l = 1 the hyperplane bundle). B(X) and O(1) are given by functions and sections, as the print defines O(l), not as library manifold and bundle objects. The Lean statement and its definitions were read alone, without the printed text and the proof, and then compared with the printed text.

Reader verdicts by a separate AI reader, against the printed text:

- `PLZ5.Pk`: SAME as the printed statement A.17: all clauses; O(1) is given by its functions of weight one, which are the linear forms. The Lean statement and its definitions were read first, without the proof, and then compared with the printed text.

For every `m ≥ 1`: `AllLevels.quotient_projective`, `LV1.PLZ5.Pk` (`ShortProofs/AppendixAllLevels.lean`).

These are the statements above, word for word, with `1 ≤ m` in the place of `2 ≤ m`; the notes above hold for them too. No cited hypothesis.

Reader verdicts (the Lean statement was read without its proof and compared with the printed text):

- `AllLevels.quotient_projective`: STRONGER than the print: added are the uniqueness of the rotation and of the complex structure, a global coordinate, and the global sections of `𝒪(1)`.

No separate reader has read `LV1.PLZ5.Pk`.


## The verdicts WEAKER and DIFFERENT: which theorem has the missing part

A separate AI reader read the Lean statements of these theorems once more, against the printed text. This reader knew the first verdicts and did not use the proofs. The verdicts of the first readings stay. In each line: the place in the paper, the part that the theorem does not have, and the theorems that have it. A clause that no theorem has, or that only a cited hypothesis gives, is named as such.

- `PLUF.odd_level` (1.1, 7.1). Not in it: even m, the rotation R^{-1}, the existence of a good form. It is in: `MilnorFibres.MainTheorem.main`, `MilnorFibres.OddUniform.uniform`, `MilnorFibres.OddUniform.odd_uniform`.
- `MilnorFibres.RealQuadric.sphere_retract` (text after 1.2). Not in it: the sphere as a complex. It is in: `MilnorFibres.CoxeterSphere.coxeter_sphere`.
- `MilnorFibres.SphereComplex.sphere_complex` (text after 1.2). Not in it: the Coxeter complex and the retraction. It is in: `MilnorFibres.CoxeterSphere.coxeter_sphere`.
- `MilnorFibres.RankTwoForm.form_and_types` (1.3). Not in it: the genus and the punctures. It is in: `MilnorFibres.GenusOfSurface.genus_twentyone`, `MilnorFibres.ClosedSurface.closed_surface`.
- `MilnorFibres.RankTwoEuler.euler_48` (1.3). Not in it: that the two spaces are homotopy equivalent to a wedge of 49 circles. It is in: `MilnorFibres.RankTwoForm.form_and_types`.
- `MilnorFibres.PlaceLink.place_link` (1.3). Not in it: the clauses of the example; it links two descriptions of the complex. It is in: `MilnorFibres.PlaceLink.complex_counts`, `MilnorFibres.RankTwoComplex.complex_graph`.
- `MilnorFibres.PlaceLink.complex_counts` (1.3). Not in it: the forms, the surface, the explicit map, the quotient graph. It is in: `MilnorFibres.RankTwoForm.form_and_types`, `MilnorFibres.ClosedSurface.closed_surface`, `MilnorFibres.RankTwoEven.even_picture`, `MilnorFibres.RankTwoQuotient.quotient_picture`, `MilnorFibres.RankTwoGraph.graph`, `MilnorFibres.RankTwoDiscs.discs`.
- `MilnorFibres.TypeATwo.isRefl_iff` (1.3). Not in it: all but the form of the reflections. It is in: `MilnorFibres.RankTwoForm.form_and_types`, `MilnorFibres.RankTwoEven.even_picture`, and `ex_rf` in the module `TypeATwo` (each of the three `ξ` occurs; it is not in `CLAIMS.tsv`).
- `MilnorFibres.GenusOfSurface.genus_twentyone` (1.3, 10.4). Not in it: the closure as a surface; the polytopes. It is in: `MilnorFibres.ClosedSurface.closed_surface`, `MilnorFibres.OnePolytope.one_polytope`.
- `MilnorFibres.ClosedSurface.closed_surface` (1.3, 10.4). Not in it: the other clauses of the two examples. It is in: `MilnorFibres.OnePolytope.one_polytope`, `MilnorFibres.RankTwoForm.form_and_types`.
- `MilnorFibres.ClosedSurface.smooth_curve` (1.3). Not in it: the genus, the punctures, the fibre. It is in: `MilnorFibres.ClosedSurface.closed_surface`.
- `MilnorFibres.GradientMap.gradient_map` (2.7). Not in it: the diffeomorphism and the example. It is in: `MilnorFibres.Gradients.good_diffeo`, `MilnorFibres.Gradients.gradient_remark`.
- `MilnorFibres.Integrable.homogeneous` (Section 3.1). Not in it: that <x,w>/kappa is a solution. It is in: `MilnorFibres.FlatScaling.scaling`.
- `MilnorFibres.FlatVectors.flat_solution` (Section 3.1). Not in it: the scaling law along the path. It is in: `MilnorFibres.FlatScaling.scaling`.
- `BOUNDM.of_flat` (Section 3.1). Not in it: the scaling law along the path. It is in: `MilnorFibres.FlatScaling.scaling`.
- `PLZ5.euler_at` (Section 3.1). Not in it: the scaling law along the path. It is in: `MilnorFibres.FlatScaling.scaling`.
- `PLZ5.sol_one` (Section 3.1). Not in it: that x^(m+1)/(m+1) is a flat function. It is in: `MilnorFibres.RankOneFlat.rank_one_flat`.
- `MilnorFibres.PeriodExistence.real_form` (3.2). Not in it: the clauses of the lemma; it is the text after it. It is in: `Z3Wall.lem_wall`, `MilnorFibres.WallFunctions.wall_functions`.
- `MilnorFibres.Criterion.criterion_new` (4.1). Not in it: the existence of the map, which is a hypothesis. It is in: `MilnorFibres.CriterionPrinted.criterion_printed`, `MilnorFibres.CriterionPrinted.criterion_all`.
- `CONESEP.fp_rot` (Section 4.1). Not in it: the two-term formula and its signs. It is in: `CONESEP.rot_split`, `CONESEP.two_term`.
- `MilnorFibres.ParkingRemark.gradient_can_fail` (6.4). Not in it: the other clauses. It is in: `QLINK.unitProof_QLINK`, `QLINK.iso_iff_reduced`, `MilnorFibres.EvenLevels.two_sets`, `MilnorFibres.PeriodicPoints.periodic_points`.
- `MilnorFibres.ParkingRemark.mirrors_and_complex` (6.4). Not in it: the other clauses. It is in: `QLINK.unitProof_QLINK`, `QLINK.iso_iff_reduced`, `MilnorFibres.EvenLevels.two_sets`, `MilnorFibres.PeriodicPoints.periodic_points`.
- `MilnorFibres.PeriodExistence.conj_exists` (6.6). Not in it: that the map is the one of Theorem 3.5; the action. It is in: `PLDIH.dihall`, `MilnorFibres.PeriodStages.stages`.
- `PLDIH.dihev` (6.7). Not in it: other actions of the conjugation; the odd example. It is in: `MilnorFibres.ConjugationExamples.real_level_sets`, `MilnorFibres.ConjugationExamples.even_example`, `MilnorFibres.ConjugationExamples.odd_example`.
- `MilnorFibres.CrassMap.crass_map` (6.9). Not in it: the uniqueness; the first paragraph. It is in: `MilnorFibres.TypeAMap.type_a`, `MilnorFibres.EvenMapRemarks.projective_map`.
- `MilnorFibres.QuotedCycles.postcrit_eq` (6.9). Not in it: (DIFFERENT) a supporting result; the printed clauses are elsewhere. It is in: `MilnorFibres.EvenMapRemarks.projective_map`, `MilnorFibres.QuotedCycles.induced_pcf`.
- `MilnorFibres.QuotedCycles.lift_periodic` (6.9). Not in it: (DIFFERENT) a supporting result; the printed clauses are elsewhere. It is in: `MilnorFibres.QuotedCycles.cycles`; relative to the theorems of Le.
- `MilnorFibres.EvenMapRemarks.iterate_euler` (6.9). Not in it: the eigenvalues along the cycles. It is in: `MilnorFibres.QuotedCycles.cycles`; relative to the theorems of Le.
- `ITRETRACT.gen_lift` (6.12). Not in it: that the lift is a reversible family. It is in: `ITRETRACT.family_lift_unique`.
- `ITRETRACT.Fam.lift` (6.12). Not in it: the existence of the lift. It is in: `ITRETRACT.family_lift_unique`.
- `ITRETRACT.iterates` (6.13 with the next sentence). Not in it: the complex of the level m' (in the text after the theorem). It is in: `MilnorFibres.IterateComplex.iterate_complex`, `MilnorFibres.IteratesJoint.iterates_joint`.
- `MilnorFibres.FixedLine.line` (Section 7.1). Not in it: the fixed set in the complex itself. It is in: `MilnorFibres.FixedSetLine.fixed_rays`, `MilnorFibres.LineFibre.line_stage`.
- `MilnorFibres.FixedSetLine.fixed_line` (Section 7.1). Not in it: the fixed set in the fibre. It is in: `MilnorFibres.LineFibre.line_stage`.
- `MilnorFibres.PlaneGraph.cpf_ray` (Section 7.1). Not in it: the printed formula of the map. It is in: `MilnorFibres.StageEmbedding.embedding`.
- `MilnorFibres.PlaneGraph.sd_inj` (Section 7.1). Not in it: that the fixed sets are subcomplexes. It is in: `MilnorFibres.StageEmbedding.fixed_subcomplexes`.
- `MilnorFibres.PlaneGraph.sd_surj` (Section 7.1). Not in it: that the fixed sets are subcomplexes. It is in: `MilnorFibres.StageEmbedding.fixed_subcomplexes`.
- `MilnorFibres.PlaneGraph.face_disc` (Section 7.2). Not in it: the number of the faces. It is in: `MilnorFibres.PlaneGraph.face_card`.
- `MilnorFibres.PeriodExistence.onezero_exists` (Section 7.2, 7.3). Not in it: the graph and the discs; that the map is the one of Theorem 3.5. It is in: `MilnorFibres.PlaneGraph.plane_graph`, `Z3Planes.lem_onezero`, `MilnorFibres.PeriodStages.stages`.
- `MilnorFibres.EvenDiscFaces.face_disc_even` (Section 7.2). Not in it: odd m; the graph and the number of the faces. It is in: `MilnorFibres.PlaneGraph.plane_graph`, `MilnorFibres.PlaneGraph.face_card`, `MilnorFibres.PlaneGraph.graph_quot`, `MilnorFibres.PlaneGraph.face_disc`.
- `MilnorFibres.EvenDiscFaces.face_disc_even_exists` (Section 7.2). Not in it: odd m; the graph and the number of the faces. It is in: `MilnorFibres.PlaneGraph.plane_graph`, `MilnorFibres.PlaneGraph.face_card`, `MilnorFibres.PlaneGraph.graph_quot`, `MilnorFibres.PlaneGraph.face_disc`.
- `MilnorFibres.PlaneGraphQuotient.lines_quotient` (Section 7.2). Not in it: the graph, its Euler number and the faces. It is in: `MilnorFibres.PlaneGraph.plane_graph`, `MilnorFibres.PlaneGraph.face_card`, `MilnorFibres.PlaneGraph.graph_quot`.
- `MilnorFibres.PeriodExistence.special_exists` (7.4). Not in it: that the map is the one of Theorem 3.5. It is in: `Z3Planes.lem_special`, `MilnorFibres.PeriodStages.stages`.
- `MilnorFibres.PeriodExistence.planestage_exists` (7.6). Not in it: that the map is the one of Theorem 3.5. It is in: `Z3Planes.lem_planestage`, `MilnorFibres.PeriodStages.stages`.
- `PLZ1S.per_sig` (8.6). Not in it: that c does not depend on m. It is in: `MilnorFibres.IntegralPhase.integral_phases`, `MilnorFibres.PeriodExistence.phases_exist`.
- `PLZ1.per` (8.6). Not in it: (DIFFERENT) another set in the place of Sigma. It is in: `MilnorFibres.IntegralPhase.integral_phases`, `MilnorFibres.PeriodExistence.phases_exist`.
- `MilnorFibres.AreaSteps.coefficients` (Section 8.2). Not in it: the symmetry and the divisibility of the coefficients. It is in: `MilnorFibres.CoefficientForms.coefficient_forms`.
- `MilnorFibres.CoefficientForms.coefficient_forms` (Section 8.2). Not in it: formula (8.3), the zero coefficients, the branches. It is in: `MilnorFibres.AreaSteps.coefficients`, `MilnorFibres.BranchSeries.branch_infty`, `MilnorFibres.BranchSeries.branch_zero`.
- `PLZ1.ends_infty` (Section 8.2). Not in it: the full series and its branch. It is in: `MilnorFibres.BranchSeries.branch_infty`.
- `PLZ1.ends_zero` (Section 8.2). Not in it: the full series and its branch. It is in: `MilnorFibres.BranchSeries.branch_zero`.
- `MilnorFibres.AreaSteps.height` (Section 8.2). Not in it: the paths from a zero and the graph u = 0. It is in: `MilnorFibres.HeightGraph.height_graph`.
- `MilnorFibres.HeightGraph.height_graph` (Section 8.2). Not in it: the continuity of u and the coordinate F where u > 0. It is in: `MilnorFibres.AreaSteps.height`.
- `MilnorFibres.Folding.sigma_new` (8.12). Not in it: all but the inclusion of the sets Sigma. It is in: `MilnorFibres.Folding.fold_new`.
- `MilnorFibres.SpheresAndClusters.spheres_are_clusters` (9.1). Not in it: the equivalence with the action of mu_D. It is in: `MilnorFibres.QuotientByW.quotient_equivalence`, `MilnorFibres.QuotientByW.complex_mod_W`.
- `MilnorFibres.SpheresAndClusters.matrix_group` (9.1). Not in it: the map of the quotient and mu_D. It is in: `MilnorFibres.QuotientFibre.fibre_mod_W`, `MilnorFibres.FibreByInvariants.fibre_quotient`.
- `MilnorFibres.FibreByInvariants.fibre_quotient` (9.1). Not in it: the complex and the number of the spheres. It is in: `MilnorFibres.QuotientByW.quotient_equivalence`, `MilnorFibres.QuotientByW.complex_mod_W`, `MilnorFibres.QuotientFibre.number_of_spheres`; the number relative to the theorems of Milnor and of Milnor and Orlik.
- `PROJQ.projective_complement` (9.1). Not in it: the homeomorphism of the quotient; the example. It is in: `PROJQ.rotation_quotient`, `PROJQ.example_s3`.
- `PLZ4.prop_crg` (9.2 (2)). Not in it: the two cited theorems, which are hypotheses. No theorem: the theorems of Milnor and of Milnor and Orlik are cited in the paper also.
- `PLZ4.prop_crg_irr` (9.2 (2)). Not in it: the two cited theorems, which are hypotheses. No theorem: the theorems of Milnor and of Milnor and Orlik are cited in the paper also.
- `AllLevels.full_period_map` (A.13). Not in it: that `Ψ` carries the real flat functions to the real ones. It is in: `RealForms.full_period_map_real`.
- `MilnorFibres.LevelOneFree.level_one` (9.3). Not in it: good forms for n >= 3; Theorems 2.1 and 2.2 for m = 1. It is in: `MilnorFibres.LevelOneFan.good_level_one`, `MilnorFibres.LevelOneFan.fan_level`, `MilnorFibres.LevelOneFan.fixed_level_one`.
- `MilnorFibres.LevelOneSteps.rank_two_steps` (9.3). Not in it: the places; the formula for Re f; the conclusion. It is in: `MilnorFibres.LevelOnePlaces.places`, `MilnorFibres.LevelOneRankTwo.level_one_positive`, `MilnorFibres.LevelOneFree.level_one`.
- `MilnorFibres.LevelOnePlaces.places` (9.3). Not in it: all but the vectors and the compatible places. It is in: `MilnorFibres.LevelOneSteps.rank_two_steps`, `MilnorFibres.LevelOneRankTwo.level_one_positive`, `MilnorFibres.LevelOneFree.level_one`.
- `CONN.main` (10.1). Not in it: part (1) for m = 1. It is in: `CONN.all_levels`.
- `CONN.all_levels` (10.1). Not in it: part (2). It is in: `CONN.main`.
- `CONN.fibre_diagram` (text after 10.2). Not in it: the homeomorphism with the fixed set of the fibre. It is in: `CONN.Small.fixed_shapes`.
- `MilnorFibres.MarkedFaceText.res_comp` (text after 10.2). Not in it: the comparison with the listed faces. It is in: `MilnorFibres.MarkedFaceText.second_face`, `MilnorFibres.MarkedFaceText.second_face_one`.
- `MilnorFibres.TypeATwo.example_shapes` (10.4). Not in it: the genus; the coordinate on the annulus. It is in: `MilnorFibres.OnePolytope.one_polytope`.
- `MilnorFibres.SphereQuotient.annulus_over_sphere` (10.4). Not in it: the polytope. It is in: `MilnorFibres.OnePolytope.one_polytope`.
- `MilnorFibres.PuncturedSurface.surface` (10.4). Not in it: the genus and the punctures; the polytopes. It is in: `MilnorFibres.OnePolytope.one_polytope`.
- `MilnorFibres.ShapeQuotientSphere.shape_quotient` (10.4). Not in it: the genus; the second paragraph. It is in: `MilnorFibres.OnePolytope.one_polytope`.
- `MilnorFibres.OnePolytope.one_polytope` (10.4). Not in it: the reasons in the text. It is in: `MilnorFibres.TypeATwo.fix_type`, `MilnorFibres.TypeATwo.rf_rf`, `MilnorFibres.TypeATwo.product_of_two_reflections`.
- `MilnorFibres.TypeATwo.rf_rf` (10.4). Not in it: that a product of two different reflections has the order three. It is in: `MilnorFibres.TypeATwo.product_of_two_reflections`.
- `MilnorFibres.TypeATwo.fix_type` (10.4). Not in it: that each point of the line is fixed; the subgroups. It is in: `MilnorFibres.TypeATwo.example_shapes`, `MilnorFibres.OnePolytope.one_polytope`.
- `MilnorFibres.CellCount.cells` (Section 11, item (7)). Not in it: the 24 vertices and 72 edges; the link with q. It is in: `MilnorFibres.CountsForSThree.counts`, `MilnorFibres.RankTwoFlat.flat_eq`.
- `MilnorFibres.CountsForSThree.counts` (Section 11, item (7)). Not in it: that the explicit map is the map q. It is in: `MilnorFibres.RankTwoFlat.flat_eq`.
- `MilnorFibres.RankTwoFlat.flat_eq` (Section 11, item (7)). Not in it: the four numbers. It is in: `MilnorFibres.CountsForSThree.counts`.
- `MilnorFibres.ShearProduct.shear_product` (Section A.6). Not in it: the mirrors; the existence of the rotations. It is in: `MilnorFibres.ShearMirrors.shears_keep`, `MilnorFibres.ShearMirrors.rotation_group`.
- `MilnorFibres.Translations.translations` (Section A.6). Not in it: one affine map near each point. It is in: `MilnorFibres.FlatSymmetries.translation_affine`.
- `MilnorFibres.ShearMirrors.rotation_group` (Section A.6). Not in it: the formula for every t; the product of shears. It is in: `MilnorFibres.FlatSymmetries.rotation_continued`, `MilnorFibres.ShearProduct.shear_product`.
- `FUSSPL.unitProof_FUSSPL` (2.1). Not in it: the fan. It is in: `MilnorFibres.Fan.fan`.
- `MPO.period` (3.5). Not in it: the scaling law, the real bases, part (3). It is in: `Z3Per.thm_period`, `MilnorFibres.PeriodExistence.period_map`.
- `CONN.parabolic` (10.3). Not in it: the dimension d + codim X. It is in: `CONN.Small.parabolic_small`.
- `CONN.subgroup_diagram` (10.2). Not in it: the dimension d_0 + l(H). It is in: `CONN.Small.marked_small`, `CONN.Small.Family.marked_three`.
- `CONN.nodes` (10.2). Not in it: the dimension d_0 + l(H). It is in: `CONN.Small.marked_small`, `CONN.Small.Family.marked_three`.
- `MilnorFibres.BaseLoops.full_c_new` (A.13). Not in it: the two statements on the loops. It is in: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.PeriodAppendix.full_period_map`.
- `MilnorFibres.BaseLoops.qc_path_new` (A.13). Not in it: all but the values along the joining paths. It is in: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.PeriodAppendix.full_period_map`.
- `MilnorFibres.BaseLoops.loopO_new` (A.13). Not in it: all but the loop path and its monodromy. It is in: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.PeriodAppendix.full_period_map`.
- `MilnorFibres.BaseLoops.loop_mono_new` (A.13). Not in it: the existence of the map and its symmetries. It is in: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.PeriodAppendix.full_period_map`.
- `MilnorFibres.BaseLoops.hf_dj_new` (A.13). Not in it: all but the position of the half turn. It is in: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.PeriodAppendix.full_period_map`.
- `MilnorFibres.PeriodMap.period_of` (A.13). Not in it: the scaling, the rotation, the Q_j, the loops; A.16 and A.17 are hypotheses. It is in: `MilnorFibres.BaseLoops.full_loops_new`, `MilnorFibres.PeriodAppendix.full_period_map`.
- `MilnorFibres.LoopProjection.projW_new` (A.14). Not in it: the loops; the star data are hypotheses. It is in: `MilnorFibres.LoopProjection.proj_full_new`.
- `MilnorFibres.LoopProjection.loops_exist_new` (A.14). Not in it: all but the existence of loop paths. It is in: `MilnorFibres.LoopProjection.proj_full_new`.
- `PLZ5.lem_h` (A.15). Not in it: each regular point is reached by a path. It is in: `PLZ5.lem_h_ball`, `PLZ5.height_function`.
- `MilnorFibres.RotationArcs.arc` (9.3, a retraction at level one). Not in it: beta < 0. It is in: `MilnorFibres.EmbeddedRetract.first_part`.

The release `milnor-fibres-v1.1` added these theorems, whose readers found a smaller scope than the print:

- `MilnorFibres.EvenEveryForm.even_every_form` (text after 1.2). Not in it: the odd levels. It is in: `LV1.RetractLevelOne.retract_families`.
- `MilnorFibres.RotationAllLevels.arc_all` (Section 4.1). Not in it: the existence of the period map; the cone of the pair (A,A). It is in: `K1.Z3Per.thm_period`; `MilnorFibres.RotationArcs.arc`.
- `MilnorFibres.RotationAllLevels.circ_all` (Section 4.1). Not in it: the existence of the period map. It is in: `K1.Z3Per.thm_period`.
- `MilnorFibres.RotationAllLevels.first_part_all` (Section 4.1). Not in it: the two-term formula and its signs. It is in: `CONESEP.rot_split`, `MilnorFibres.RotationArcs.arc`.
- `MilnorFibres.NearPosAllLevels.near_pos_all` (4.4). Not in it: the first sentence; the existence of the period map. It is in: `MilnorFibres.GoodForms.near_all`; `K1.Z3Per.thm_period`.
- `MilnorFibres.OddFormulaAllLevels.odd_formula_all` (text after 8.1). Not in it: Theorem 8.1 itself. It is in: `K1.LevelOneForms.form_ex`.
- `MilnorFibres.LinkedFanAllLevels.linked_fan_all` ((F1)). Not in it: the remark that "linked" does not depend on the lift. It is in: `MilnorFibres.LinkedLifts.linked_lifts`.

The release `milnor-fibres-v1.2` added these theorems, which state a part of their entry only; this is our own reading:

- `MilnorFibres.TwoTermAllLevels.stable_all` (Section 4.1). Not in it: all but the stability of `C_1` under `μ_D`. It is in: `MilnorFibres.TwoTermAllLevels.two_term_all`, `MilnorFibres.RotationAllLevels.separation_all`.
- `MilnorFibres.LinkedLifts.linked_lifts` ((F1)). Not in it: the fan and the symmetries. It is in: `MilnorFibres.LinkedFanAllLevels.linked_fan_all`.
- `MilnorFibres.SymmetriesAllLevels.shear_product_all`, `MilnorFibres.SymmetriesAllLevels.translations_all`, `MilnorFibres.SymmetriesAllLevels.rotation_group_all` (Section A.6). Not in them: what is not in the theorems `shear_product`, `translations` and `rotation_group` above. It is in: the other theorems of `SymmetriesAllLevels`.

The release `milnor-fibres-v1.3` added these theorems, which state a part of their entry only; this is our own reading:

- `MilnorFibres.PlaneCurveHomology.curve_homology`, `MilnorFibres.AuditSolution.homology_of_curve` (1.3). Not in it: all but the first homology of the curve. It is in: `MilnorFibres.GenusOfSurface.genus_twentyone`, `MilnorFibres.ClosedSurface.closed_surface`, and the other theorems of the entry.
- `MilnorFibres.PlaneGraph.schoenflies_faces`, `MilnorFibres.AuditSolution.faces_of_graphs` (Section 7.2). Not in it: the graph `𝒳` of the paper and the number of the faces. It is in: `MilnorFibres.PlaneGraph.face_disc`, `MilnorFibres.PlaneGraph.face_card`.

The release `milnor-fibres-v1.5` corrected the verdicts on these two theorems, which are for one sign of `q`:

- `MilnorFibres.PeriodicPoints.periodic_points` (6.8). Not in it: the maps `q` with the other sign. It is in: `MilnorFibres.PeriodicPoints.periodic_points_printed`.
- `MilnorFibres.PeriodicPoints.subgroup_counts` (6.11). Not in it: the maps `q` with the other sign. It is in: `MilnorFibres.PeriodicPoints.subgroup_counts_printed`.
