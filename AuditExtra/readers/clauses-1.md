# Clause tables of reader 1

The names `D1`, `D2`, ... are defined with each item in `items.txt`.

The definitions are the same text in all items on the same printed theorem.

## I001: MATCH

Difference: none

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ as in Theorem 1.1: finite, irreducible, real reflection group, with a two-colouring | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D7 cs`; the constructor D32 gives the reflection representation on the simple roots (D45, D46: form with norm 2), `(D44 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $m$ even | `Even m` | same |
| There is a polynomial map $q$ on $V_{\mathbb C}$ | `∃ (q : ι → MvPolynomial ι ℂ)`, with D50 its evaluation in the coordinates of the simple roots | same |
| $q$ is $W$-equivariant | `∀ w x, D50 q (S.D21 w x) = S.D21 w (D50 q x)` | same |
| homogeneous of degree $D/2$ | `∃ e, 2 * e = S.D9 m ∧ ∀ i, (q i).IsHomogeneous e`; D9 is `m * h + 2` | same |
| real on $V$ | `∀ x, D6 x → D6 (D50 q x)` | same |
| zero only at $0$ | `∀ x, D50 q x = 0 ↔ x = 0` | same |
| (1) $P=\langle q,q\rangle$ is a good form of degree $D$ | `S.D14 m (S.D38 q)`; D38 is the bilinear form of q with itself; D15 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| $W\times\mathrm{Dih}$ acts on the complex; $e^{2\pi i/D}$ acts as $R$ and conjugation as $S_1$ | `S.D10 m` (R^D = 1, S_1^2 = 1, (S_1 R)^2 = 1, both commute with W); D33 (complex) and D34 (space) act by the same triple (w, k, s): S_1^s R^k w and conj^s e^{2 pi i k/D} w | same |
| (2) $Z$ is a strong deformation retract of $\{P=1\}$ by an equivariant homotopy | `D1 (S.D34 m) {x : D6 (D50 q x) ∧ eval x (S.D38 q) = 1} (D28 (S.D38 q))`; D1: H_0 = id, H_1 in Z, each H_t is equivariant and fixes Z pointwise | same |
| (3) $Z$ is $W\times\mathrm{Dih}$-homeomorphic to the complex | `D2 (S.D34 m) S.D33 Z (S.D35 m)`; D2: two continuous equivariant maps, inverse to each other | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D17, D37, D31 with D16, D8, D12, D24 with D18, D27 with D13 (s = 0), D35 (weights at least 0, support in a facet, sum 1) | same |
| In particular the complex and $\{P=1\}$ are $W\times\mathrm{Dih}$-homotopy equivalent | `D4 S.D33 (S.D34 m) (S.D35 m) (D28 (S.D38 q))` | same |

## I002: MATCH

Difference: none

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ as in Theorem 1.1: finite, irreducible, real reflection group, with a two-colouring | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D7 cs`; the constructor D32 gives the reflection representation on the simple roots (D45, D46: form with norm 2), `(D44 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| $m\ge2$ | `m ≥ 2` | same |
| $m$ even | `Even m` | same |
| There is a polynomial map $q$ on $V_{\mathbb C}$ | `∃ (q : ι → MvPolynomial ι ℂ)`, with D50 its evaluation in the coordinates of the simple roots | same |
| $q$ is $W$-equivariant | `∀ w x, D50 q (S.D21 w x) = S.D21 w (D50 q x)` | same |
| homogeneous of degree $D/2$ | `∃ e, 2 * e = S.D9 m ∧ ∀ i, (q i).IsHomogeneous e`; D9 is `m * h + 2` | same |
| real on $V$ | `∀ x, D6 x → D6 (D50 q x)` | same |
| zero only at $0$ | `∀ x, D50 q x = 0 ↔ x = 0` | same |
| (1) $P=\langle q,q\rangle$ is a good form of degree $D$ | `S.D14 m (S.D38 q)`; D38 is the bilinear form of q with itself; D15 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| $W\times\mathrm{Dih}$ acts on the complex; $e^{2\pi i/D}$ acts as $R$ and conjugation as $S_1$ | `S.D10 m` (R^D = 1, S_1^2 = 1, (S_1 R)^2 = 1, both commute with W); D33 (complex) and D34 (space) act by the same triple (w, k, s): S_1^s R^k w and conj^s e^{2 pi i k/D} w | same |
| (2) $Z$ is a strong deformation retract of $\{P=1\}$ by an equivariant homotopy | `D1 (S.D34 m) {x : D6 (D50 q x) ∧ eval x (S.D38 q) = 1} (D28 (S.D38 q))`; D1: H_0 = id, H_1 in Z, each H_t is equivariant and fixes Z pointwise | same |
| (3) $Z$ is $W\times\mathrm{Dih}$-homeomorphic to the complex | `D2 (S.D34 m) S.D33 Z (S.D35 m)`; D2: two continuous equivariant maps, inverse to each other | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D17, D37, D31 with D16, D8, D12, D24 with D18, D27 with D13 (s = 0), D35 (weights at least 0, support in a facet, sum 1) | same |
| In particular the complex and $\{P=1\}$ are $W\times\mathrm{Dih}$-homotopy equivalent | `D4 S.D33 (S.D34 m) (S.D35 m) (D28 (S.D38 q))` | same |

## I003: MISMATCH

Difference: clause (2): the formal text covers only z = e^{2 pi i/D} (action as R); the case "or as R^{-1}" (z = (S.D32 m)^{-1}) is missing

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ is a finite irreducible real reflection group with a two-colouring of its diagram | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D4 cs`; the constructor D28 gives the reflection representation, `(D38 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| (one exists, as the diagram is a tree) | first conjunct: connected gives `(D38 M).IsTree`; second conjunct: connected gives a map to `ZMod 2` with different values on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $D=mh+2$ | D6: `m * S.D25 + 2`, with D25 the order of c_0 c_1 | same |
| (1) There is a good form of degree $D$ | `∃ P, S.D10 m P`; D11 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| (2) Let $Q$ be a good form | `∀ Q, S.D10 m Q → …` | same |
| $e^{2\pi i/D}$ acts on the complex | `S.D16 m`: R^D = 1 and R commutes with W on the vertices; D29 acts by R^k w and D30 by z^k w | same |
| as $R$ or as $R^{-1}$ | `∀ z, z = S.D32 m → …`; no part for the inverse | DIFFERS: the case R^{-1} is missing |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D13, D33, D27 with D12, D5, D8, D20 with D14, D23 with D9 (s = 0), D31 (weights at least 0, support in a facet, sum 1) | same |
| the complex and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent | `D2 S.D29 (S.D30 z) (S.D31 m) (D24 Q)`; D2 with D1: equivariant maps both ways, both compositions equivariantly homotopic to the identity | same |

## I004: MISMATCH

Difference: the clause "q real on V" (D6 x -> D6 (D50 q x)) is missing from the conclusion

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ as in Theorem 1.1: finite, irreducible, real reflection group, with a two-colouring | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D7 cs`; the constructor D32 gives the reflection representation on the simple roots (D45, D46: form with norm 2), `(D44 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $m$ even | `Even m` | same |
| There is a polynomial map $q$ on $V_{\mathbb C}$ | `∃ (q : ι → MvPolynomial ι ℂ)`, with D50 its evaluation in the coordinates of the simple roots | same |
| $q$ is $W$-equivariant | `∀ w x, D50 q (S.D21 w x) = S.D21 w (D50 q x)` | same |
| homogeneous of degree $D/2$ | `∃ e, 2 * e = S.D9 m ∧ ∀ i, (q i).IsHomogeneous e`; D9 is `m * h + 2` | same |
| real on $V$ | no part | DIFFERS: the clause is missing |
| zero only at $0$ | `∀ x, D50 q x = 0 ↔ x = 0` | same |
| (1) $P=\langle q,q\rangle$ is a good form of degree $D$ | `S.D14 m (S.D38 q)`; D38 is the bilinear form of q with itself; D15 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| $W\times\mathrm{Dih}$ acts on the complex; $e^{2\pi i/D}$ acts as $R$ and conjugation as $S_1$ | `S.D10 m` (R^D = 1, S_1^2 = 1, (S_1 R)^2 = 1, both commute with W); D33 (complex) and D34 (space) act by the same triple (w, k, s): S_1^s R^k w and conj^s e^{2 pi i k/D} w | same |
| (2) $Z$ is a strong deformation retract of $\{P=1\}$ by an equivariant homotopy | `D1 (S.D34 m) {x : D6 (D50 q x) ∧ eval x (S.D38 q) = 1} (D28 (S.D38 q))`; D1: H_0 = id, H_1 in Z, each H_t is equivariant and fixes Z pointwise | same |
| (3) $Z$ is $W\times\mathrm{Dih}$-homeomorphic to the complex | `D2 (S.D34 m) S.D33 Z (S.D35 m)`; D2: two continuous equivariant maps, inverse to each other | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D17, D37, D31 with D16, D8, D12, D24 with D18, D27 with D13 (s = 0), D35 (weights at least 0, support in a facet, sum 1) | same |
| In particular the complex and $\{P=1\}$ are $W\times\mathrm{Dih}$-homotopy equivalent | `D4 S.D33 (S.D34 m) (S.D35 m) (D28 (S.D38 q))` | same |

## I005: MISMATCH

Difference: the hypothesis "m even" (Even m) is missing; the formal text claims the result for every m >= 2

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ as in Theorem 1.1: finite, irreducible, real reflection group, with a two-colouring | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D7 cs`; the constructor D32 gives the reflection representation on the simple roots (D45, D46: form with norm 2), `(D44 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $m$ even | no part | DIFFERS: the hypothesis is missing |
| There is a polynomial map $q$ on $V_{\mathbb C}$ | `∃ (q : ι → MvPolynomial ι ℂ)`, with D50 its evaluation in the coordinates of the simple roots | same |
| $q$ is $W$-equivariant | `∀ w x, D50 q (S.D21 w x) = S.D21 w (D50 q x)` | same |
| homogeneous of degree $D/2$ | `∃ e, 2 * e = S.D9 m ∧ ∀ i, (q i).IsHomogeneous e`; D9 is `m * h + 2` | same |
| real on $V$ | `∀ x, D6 x → D6 (D50 q x)` | same |
| zero only at $0$ | `∀ x, D50 q x = 0 ↔ x = 0` | same |
| (1) $P=\langle q,q\rangle$ is a good form of degree $D$ | `S.D14 m (S.D38 q)`; D38 is the bilinear form of q with itself; D15 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| $W\times\mathrm{Dih}$ acts on the complex; $e^{2\pi i/D}$ acts as $R$ and conjugation as $S_1$ | `S.D10 m` (R^D = 1, S_1^2 = 1, (S_1 R)^2 = 1, both commute with W); D33 (complex) and D34 (space) act by the same triple (w, k, s): S_1^s R^k w and conj^s e^{2 pi i k/D} w | same |
| (2) $Z$ is a strong deformation retract of $\{P=1\}$ by an equivariant homotopy | `D1 (S.D34 m) {x : D6 (D50 q x) ∧ eval x (S.D38 q) = 1} (D28 (S.D38 q))`; D1: H_0 = id, H_1 in Z, each H_t is equivariant and fixes Z pointwise | same |
| (3) $Z$ is $W\times\mathrm{Dih}$-homeomorphic to the complex | `D2 (S.D34 m) S.D33 Z (S.D35 m)`; D2: two continuous equivariant maps, inverse to each other | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D17, D37, D31 with D16, D8, D12, D24 with D18, D27 with D13 (s = 0), D35 (weights at least 0, support in a facet, sum 1) | same |
| In particular the complex and $\{P=1\}$ are $W\times\mathrm{Dih}$-homotopy equivalent | `D4 S.D33 (S.D34 m) (S.D35 m) (D28 (S.D38 q))` | same |

## I006: MISMATCH

Difference: hypothesis on the level: the formal text has 2 < m where the print has m >= 2, so m = 2 is not covered

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ is a finite irreducible real reflection group with a two-colouring of its diagram | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D4 cs`; the constructor D28 gives the reflection representation, `(D38 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| (one exists, as the diagram is a tree) | first conjunct: connected gives `(D38 M).IsTree`; second conjunct: connected gives a map to `ZMod 2` with different values on adjacent nodes | same |
| $m\ge2$ | `2 < m` | DIFFERS: strict; m = 2 is excluded |
| $D=mh+2$ | D6: `m * S.D25 + 2`, with D25 the order of c_0 c_1 | same |
| (1) There is a good form of degree $D$ | `∃ P, S.D10 m P`; D11 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| (2) Let $Q$ be a good form | `∀ Q, S.D10 m Q → …` | same |
| $e^{2\pi i/D}$ acts on the complex | `S.D16 m`: R^D = 1 and R commutes with W on the vertices; D29 acts by R^k w and D30 by z^k w | same |
| as $R$ or as $R^{-1}$ | `∀ z, z = S.D32 m ∨ z = (S.D32 m)⁻¹ → …`; D32 is e^{2 pi i/D}; z is the scalar that is paired with R | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D13, D33, D27 with D12, D5, D8, D20 with D14, D23 with D9 (s = 0), D31 (weights at least 0, support in a facet, sum 1) | same |
| the complex and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent | `D2 S.D29 (S.D30 z) (S.D31 m) (D24 Q)`; D2 with D1: equivariant maps both ways, both compositions equivariantly homotopic to the identity | same |

## I007: MATCH

Difference: none

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ is a finite irreducible real reflection group with a two-colouring of its diagram | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D4 cs`; the constructor D28 gives the reflection representation, `(D38 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| (one exists, as the diagram is a tree) | first conjunct: connected gives `(D38 M).IsTree`; second conjunct: connected gives a map to `ZMod 2` with different values on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $D=mh+2$ | D6: `m * S.D25 + 2`, with D25 the order of c_0 c_1 | same |
| (1) There is a good form of degree $D$ | `∃ P, S.D10 m P`; D11 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| (2) Let $Q$ be a good form | `∀ Q, S.D10 m Q → …` | same |
| $e^{2\pi i/D}$ acts on the complex | `S.D16 m`: R^D = 1 and R commutes with W on the vertices; D29 acts by R^k w and D30 by z^k w | same |
| as $R$ or as $R^{-1}$ | `∀ z, z = S.D32 m ∨ z = (S.D32 m)⁻¹ → …`; D32 is e^{2 pi i/D}; z is the scalar that is paired with R | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D13, D33, D27 with D12, D5, D8, D20 with D14, D23 with D9 (s = 0), D31 (weights at least 0, support in a facet, sum 1) | same |
| the complex and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent | `D2 S.D29 (S.D30 z) (S.D31 m) (D24 Q)`; D2 with D1: equivariant maps both ways, both compositions equivariantly homotopic to the identity | same |

## I008: MATCH

Difference: none

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ as in Theorem 1.1: finite, irreducible, real reflection group, with a two-colouring | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D7 cs`; the constructor D32 gives the reflection representation on the simple roots (D45, D46: form with norm 2), `(D44 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $m$ even | `Even m` | same |
| There is a polynomial map $q$ on $V_{\mathbb C}$ | `∃ (q : ι → MvPolynomial ι ℂ)`, with D50 its evaluation in the coordinates of the simple roots | same |
| $q$ is $W$-equivariant | `∀ w x, D50 q (S.D21 w x) = S.D21 w (D50 q x)` | same |
| homogeneous of degree $D/2$ | `∃ e, 2 * e = S.D9 m ∧ ∀ i, (q i).IsHomogeneous e`; D9 is `m * h + 2` | same |
| real on $V$ | `∀ x, D6 x → D6 (D50 q x)` | same |
| zero only at $0$ | `∀ x, D50 q x = 0 ↔ x = 0` | same |
| (1) $P=\langle q,q\rangle$ is a good form of degree $D$ | `S.D14 m (S.D38 q)`; D38 is the bilinear form of q with itself; D15 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| $W\times\mathrm{Dih}$ acts on the complex; $e^{2\pi i/D}$ acts as $R$ and conjugation as $S_1$ | `S.D10 m` (R^D = 1, S_1^2 = 1, (S_1 R)^2 = 1, both commute with W); D33 (complex) and D34 (space) act by the same triple (w, k, s): S_1^s R^k w and conj^s e^{2 pi i k/D} w | same |
| (2) $Z$ is a strong deformation retract of $\{P=1\}$ by an equivariant homotopy | `D1 (S.D34 m) {x : D6 (D50 q x) ∧ eval x (S.D38 q) = 1} (D28 (S.D38 q))`; D1: H_0 = id, H_1 in Z, each H_t is equivariant and fixes Z pointwise | same |
| (3) $Z$ is $W\times\mathrm{Dih}$-homeomorphic to the complex | `D2 (S.D34 m) S.D33 Z (S.D35 m)`; D2: two continuous equivariant maps, inverse to each other | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D17, D37, D31 with D16, D8, D12, D24 with D18, D27 with D13 (s = 0), D35 (weights at least 0, support in a facet, sum 1) | same |
| In particular the complex and $\{P=1\}$ are $W\times\mathrm{Dih}$-homotopy equivalent | `D4 S.D33 (S.D34 m) (S.D35 m) (D28 (S.D38 q))` | same |

## I009: MISMATCH

Difference: clause (3): Z and the complex are only equivariantly homotopy equivalent (D4) in the formal text; the print says homeomorphic (D2)

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ as in Theorem 1.1: finite, irreducible, real reflection group, with a two-colouring | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D7 cs`; the constructor D32 gives the reflection representation on the simple roots (D45, D46: form with norm 2), `(D44 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $m$ even | `Even m` | same |
| There is a polynomial map $q$ on $V_{\mathbb C}$ | `∃ (q : ι → MvPolynomial ι ℂ)`, with D50 its evaluation in the coordinates of the simple roots | same |
| $q$ is $W$-equivariant | `∀ w x, D50 q (S.D21 w x) = S.D21 w (D50 q x)` | same |
| homogeneous of degree $D/2$ | `∃ e, 2 * e = S.D9 m ∧ ∀ i, (q i).IsHomogeneous e`; D9 is `m * h + 2` | same |
| real on $V$ | `∀ x, D6 x → D6 (D50 q x)` | same |
| zero only at $0$ | `∀ x, D50 q x = 0 ↔ x = 0` | same |
| (1) $P=\langle q,q\rangle$ is a good form of degree $D$ | `S.D14 m (S.D38 q)`; D38 is the bilinear form of q with itself; D15 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| $W\times\mathrm{Dih}$ acts on the complex; $e^{2\pi i/D}$ acts as $R$ and conjugation as $S_1$ | `S.D10 m` (R^D = 1, S_1^2 = 1, (S_1 R)^2 = 1, both commute with W); D33 (complex) and D34 (space) act by the same triple (w, k, s): S_1^s R^k w and conj^s e^{2 pi i k/D} w | same |
| (2) $Z$ is a strong deformation retract of $\{P=1\}$ by an equivariant homotopy | `D1 (S.D34 m) {x : D6 (D50 q x) ∧ eval x (S.D38 q) = 1} (D28 (S.D38 q))`; D1: H_0 = id, H_1 in Z, each H_t is equivariant and fixes Z pointwise | same |
| (3) $Z$ is $W\times\mathrm{Dih}$-homeomorphic to the complex | `D4 (S.D34 m) S.D33 Z (S.D35 m)`: equivariant homotopy equivalence | DIFFERS: weaker than a homeomorphism |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D17, D37, D31 with D16, D8, D12, D24 with D18, D27 with D13 (s = 0), D35 (weights at least 0, support in a facet, sum 1) | same |
| In particular the complex and $\{P=1\}$ are $W\times\mathrm{Dih}$-homotopy equivalent | `D4 S.D33 (S.D34 m) (S.D35 m) (D28 (S.D38 q))` | same |

## I010: MATCH

Difference: none

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ is a finite irreducible real reflection group with a two-colouring of its diagram | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D4 cs`; the constructor D28 gives the reflection representation, `(D38 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| (one exists, as the diagram is a tree) | first conjunct: connected gives `(D38 M).IsTree`; second conjunct: connected gives a map to `ZMod 2` with different values on adjacent nodes | same |
| $m\ge2$ | `m ≥ 2` | same |
| $D=mh+2$ | D6: `m * S.D25 + 2`, with D25 the order of c_0 c_1 | same |
| (1) There is a good form of degree $D$ | `∃ P, S.D10 m P`; D11 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| (2) Let $Q$ be a good form | `∀ Q, S.D10 m Q → …` | same |
| $e^{2\pi i/D}$ acts on the complex | `S.D16 m`: R^D = 1 and R commutes with W on the vertices; D29 acts by R^k w and D30 by z^k w | same |
| as $R$ or as $R^{-1}$ | `∀ z, z = S.D32 m ∨ z = (S.D32 m)⁻¹ → …`; D32 is e^{2 pi i/D}; z is the scalar that is paired with R | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D13, D33, D27 with D12, D5, D8, D20 with D14, D23 with D9 (s = 0), D31 (weights at least 0, support in a facet, sum 1) | same |
| the complex and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent | `D2 S.D29 (S.D30 z) (S.D31 m) (D24 Q)`; D2 with D1: equivariant maps both ways, both compositions equivariantly homotopic to the identity | same |

## I011: MISMATCH

Difference: clause (2): the hypothesis "Q is a good form" (S.D10 m Q) is missing; the formal text quantifies over every polynomial Q

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ is a finite irreducible real reflection group with a two-colouring of its diagram | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D4 cs`; the constructor D28 gives the reflection representation, `(D38 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| (one exists, as the diagram is a tree) | first conjunct: connected gives `(D38 M).IsTree`; second conjunct: connected gives a map to `ZMod 2` with different values on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $D=mh+2$ | D6: `m * S.D25 + 2`, with D25 the order of c_0 c_1 | same |
| (1) There is a good form of degree $D$ | `∃ P, S.D10 m P`; D11 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| (2) Let $Q$ be a good form | `∀ Q, …` without `S.D10 m Q` | DIFFERS: the hypothesis is missing |
| $e^{2\pi i/D}$ acts on the complex | `S.D16 m`: R^D = 1 and R commutes with W on the vertices; D29 acts by R^k w and D30 by z^k w | same |
| as $R$ or as $R^{-1}$ | `∀ z, z = S.D32 m ∨ z = (S.D32 m)⁻¹ → …`; D32 is e^{2 pi i/D}; z is the scalar that is paired with R | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D13, D33, D27 with D12, D5, D8, D20 with D14, D23 with D9 (s = 0), D31 (weights at least 0, support in a facet, sum 1) | same |
| the complex and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent | `D2 S.D29 (S.D30 z) (S.D31 m) (D24 Q)`; D2 with D1: equivariant maps both ways, both compositions equivariantly homotopic to the identity | same |

## I012: MATCH

Difference: none

| Printed clause | Formal part | Result |
|---|---|---|
| $W$ is a finite irreducible real reflection group with a two-colouring of its diagram | `[Finite W]`, `cs : CoxeterSystem M W`, `S : D4 cs`; the constructor D28 gives the reflection representation, `(D38 M).Connected`, and a colouring with different colours on adjacent nodes | same |
| (one exists, as the diagram is a tree) | first conjunct: connected gives `(D38 M).IsTree`; second conjunct: connected gives a map to `ZMod 2` with different values on adjacent nodes | same |
| $m\ge2$ | `2 ≤ m` | same |
| $D=mh+2$ | D6: `m * S.D25 + 2`, with D25 the order of c_0 c_1 | same |
| (1) There is a good form of degree $D$ | `∃ P, S.D10 m P`; D11 gives homogeneous of degree D, W-invariant, critical point exactly 0 | same |
| (2) Let $Q$ be a good form | `∀ Q, S.D10 m Q → …` | same |
| $e^{2\pi i/D}$ acts on the complex | `S.D16 m`: R^D = 1 and R commutes with W on the vertices; D29 acts by R^k w and D30 by z^k w | same |
| as $R$ or as $R^{-1}$ | `∀ z, z = S.D32 m ∨ z = (S.D32 m)⁻¹ → …`; D32 is e^{2 pi i/D}; z is the scalar that is paired with R | same |
| the complex: places, shift, labels, compatibility, clusters, vertices, facets, realization | D13, D33, D27 with D12, D5, D8, D20 with D14, D23 with D9 (s = 0), D31 (weights at least 0, support in a facet, sum 1) | same |
| the complex and $\{Q=1\}$ are $W\times\mu_D$-homotopy equivalent | `D2 S.D29 (S.D30 z) (S.D31 m) (D24 Q)`; D2 with D1: equivariant maps both ways, both compositions equivariantly homotopic to the identity | same |
