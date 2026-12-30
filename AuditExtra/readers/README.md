# Readings of the statements

This page has two parts: two readings of Theorems 1.1 and 1.2, and one reading of thirteen other theorems.

## Two readings of Theorems 1.1 and 1.2

The question for the readers: does the Lean statement say what the paper prints? A kernel cannot answer this. On 29 December 2026 two AI readers from different families judged it, each alone. Reader 1 is a Claude model (Anthropic), reader 2 is Codex (OpenAI). No person took part.

**What a reader had.** The printed theorem, the definitions that the paper states outside its theorems, the Lean statement, and all definitions behind it from this repository, down to Mathlib. The names of our definitions were replaced by `D1`, `D2`, ..., and comments were removed, so that no name suggests an answer. A reader had no proof, no file name and no other text of this repository.

**What a reader did.** There were 12 items in a mixed order, six for each theorem: the statement of this repository (`printed_1_1` or `theorem_1_2` of `AuditExtra/Solution.lean`), two rewordings of it that mean the same, and three altered statements that do not agree with the print. The readers knew that some items were altered, and not which ones. For each item the reader wrote MATCH or MISMATCH, and the clause that differs.

**The result.** Each reader accepted the two statements and the four rewordings, and refused the six altered statements.

| Item | Theorem | What it was | Reader 1 | Reader 2 |
|---|---|---|---|---|
| I001 | 1.2 | rewording (parentheses) | MATCH | MATCH |
| I002 | 1.2 | rewording (order of the clauses) | MATCH | MATCH |
| I003 | 1.1 | altered: only one of the two signs of the rotation | MISMATCH | MISMATCH |
| I004 | 1.2 | altered: "real on `V`" left out | MISMATCH | MISMATCH |
| I005 | 1.2 | altered: `m` even left out | MISMATCH | MISMATCH |
| I006 | 1.1 | altered: `m > 2` in the place of `m ≥ 2` | MISMATCH | MISMATCH |
| I007 | 1.1 | **the statement of this repository** | MATCH | MATCH |
| I008 | 1.2 | **the statement of this repository** | MATCH | MATCH |
| I009 | 1.2 | altered: homotopy equivalence in the place of the homeomorphism | MISMATCH | MISMATCH |
| I010 | 1.1 | rewording (order of the clauses) | MATCH | MATCH |
| I011 | 1.1 | altered: `Q` need not be a good form | MISMATCH | MISMATCH |
| I012 | 1.1 | rewording (parentheses) | MATCH | MATCH |

**The files.** `items.txt` has the text that the readers had, without the first paragraph, which is the task as told above. `verdicts-1.tsv` and `verdicts-2.tsv` are the verdicts, one line for each item. `clauses-1.md` has for each item the table of reader 1: each printed clause beside the part of the Lean statement that says it. There is no such table of reader 2 here.

**What this does not show.** Two AI readers can make the same error. These two readings are on Theorems 1.1 and 1.2 only. The verdicts on the other statements are in `MilnorFibres/CORRESPONDENCE.md`; except for the thirteen theorems below, those readers had no altered items. The readers trusted the definitions of Mathlib.

## One reading of thirteen theorems

On 29 December 2026 one more AI reader, of the same family as reader 1, judged the three theorems that the release `milnor-fibres-v1.3` added or changed and the ten theorems that `milnor-fibres-v1.2` added. No person took part.

**What the reader had.** The files of the folder `release-1.3/`: the task (`0-JOB.txt`), the printed definitions of the paper (`1-printed.txt`), the Lean definitions (`2-formal-1.txt`, `2-formal-2.txt`), and three lists of 13 items (`part-1.txt`, `part-2.txt`, `part-3.txt`). Each item has the printed passage, a line that says which part of it the Lean statement covers, and the Lean statement. The names of our definitions were replaced by `D1`, `D2`, ..., and there were no proofs and no names of theorems with the items. The instruction before the task named three of the theorems and said that there are ten more, and how many right verdicts we ask for. It did not say which items were altered.

**What the reader did.** Each statement occurs three times, once in each list: as it is in this repository, altered so that it says something else, and reworded so that it says the same. The reader wrote the verdicts on a list before it opened the next one. We had fixed before that the reading counts only if at least 90 % of the altered items are refused and at least 90 % of the reworded items are accepted.

**The result.** The reader refused the 13 altered items, and accepted the 13 reworded items and the 13 statements of this repository. `release-1.3/verdicts.tsv` has the 39 verdicts, with the clause that differs or the remark of the reader.

| Theorem (without `MilnorFibres.`) | Place | As it is | Altered | Reworded |
|---|---|---|---|---|
| `PlaneGraph.schoenflies_faces` | Section 7.2 | P1-09 | P2-08: the closed walk goes only half round the circle | P3-05: the two sides of an equation exchanged |
| `PlaneGraph.face_disc` | Section 7.2 | P2-02 | P3-12: `e + 1` in the place of `e + 2` | P1-01: the equation written the other way round |
| `PlaneCurveHomology.curve_homology` | Example 1.3 | P3-02 | P1-05: the rank divided by 2 | P2-09: `d ≥ 2` for `2 ≤ d` |
| `TwoTermAllLevels.two_term_all` | Section 4.1 | P1-08 | P2-07: the angle `π/(mh+1)` in the place of `π/(mh+2)` | P3-01: two inequalities exchanged |
| `TwoTermAllLevels.stable_all` | Section 4.1 | P3-13 | P1-06: `u^(mh+1) = 1` in the place of `u^(mh+2) = 1` | P2-01: the two sides of an equivalence exchanged |
| `LinkedLifts.linked_lifts` | (F1) | P2-11 | P3-08: `γ^k` in the place of `γ^(-k)` | P1-10: the two sides of an "or" exchanged |
| `SymmetriesAllLevels.shear_product_all` | Section A.6 | P1-07 | P2-13: the two shears exchanged in the product | P3-06: an inequality written the other way round |
| `SymmetriesAllLevels.shears_keep_all` | Section A.6 | P3-11 | P1-13: the imaginary part in the place of the real part in the shear | P2-04: the two sides of an equivalence exchanged |
| `SymmetriesAllLevels.rotation_group_all` | Section A.6 | P2-12 | P3-09: the rotations only real linear in flat charts | P1-12: two conditions exchanged |
| `SymmetriesAllLevels.rotation_continued_all` | Section A.6 | P1-03 | P2-03: `e^(-it)` in the place of `e^(it)` | P3-10: the two sides of an equation exchanged |
| `SymmetriesAllLevels.continued_chart_all` | Section A.6 | P3-04 | P1-11: all charts at the start point | P2-05: the two sides of an equation exchanged |
| `SymmetriesAllLevels.translations_all` | Section A.6 | P2-10 | P3-07: the imaginary part of `u` in the place of the real part in the open set | P1-04: two conditions exchanged |
| `SymmetriesAllLevels.translation_affine_all` | Section A.6 | P1-02 | P2-06: the affine map may depend on the point | P3-03: two conditions exchanged |

**What this does not show.** It is one reader, and it saw the three forms of each statement one after the other, so a comparison of the forms could help it to find the altered ones. The rewordings are small. We wrote the line on the part that is covered; what is outside this part was not judged. Most passages are quotations, some with a cross-reference left out or a short connecting text of ours. The passage for `curve_homology` is not a quotation: Example 1.3 has the degree 8, and we wrote its sentence for a general degree and added the step from the genus to the homology. `AuditExtra/ChallengeFaces.lean` was not part of this reading.
