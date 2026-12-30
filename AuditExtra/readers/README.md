# Two readings of the statements of Theorems 1.1 and 1.2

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

**What this does not show.** Two AI readers can make the same error. The readings are on Theorems 1.1 and 1.2 only; the verdicts on the other statements are in `MilnorFibres/CORRESPONDENCE.md`, and those readers had no altered items. The readers trusted the definitions of Mathlib.
