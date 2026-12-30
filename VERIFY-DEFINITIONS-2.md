# Verification guide, third part, continued: the other definitions

This file belongs to [VERIFY.md](VERIFY.md), release `milnor-fibres-v1.2`. The two files `VERIFY-DEFINITIONS.md` and `VERIFY-DEFINITIONS-2.md` have the 726 definitions of the project that only the statements in [VERIFY-OTHER.md](VERIFY-OTHER.md) and [VERIFY-OTHER-2.md](VERIFY-OTHER-2.md) use. Some comments of the Lean files that are quoted here name numbers of older working texts, such as "(Z1)" or "Lemma 1.2 (a)"; they are not numbers of the paper.

### File `Library/MilnorTools/RightForm.lean`

<a id="def-dnpos-kap"></a>
**`DNPOS.kap`** (line 30). `κ = m (n - 1) + 1`, half of the degree.

```lean
def DNPOS.kap : ℕ → ℕ → ℕ :=
fun (n m : ℕ) ↦ m * (n - 1) + 1
```

<a id="def-dnpos-rho2"></a>
**`DNPOS.rho2`** (line 36). The residue at infinity.

```lean
def DNPOS.rho2 : {n : ℕ} → ℕ → ℂ → (Fin n → ℂ) → ℂ :=
fun {n : ℕ} (m : ℕ) (e : ℂ) (x : Fin n → ℂ) ↦ e * Complex.I * DNPOS.uc m (DNPOS.kap n m) x
```

Uses: [`DNPOS.uc`](VERIFY-DEFINITIONS.md#def-dnpos-uc), [`DNPOS.kap`](#def-dnpos-kap).

<a id="def-dnpos-rho1"></a>
**`DNPOS.rho1`** (line 39). The residue at zero.

```lean
def DNPOS.rho1 : {n : ℕ} → ℕ → ℂ → (Fin n → ℂ) → ℂ :=
fun {n : ℕ} (m : ℕ) (e : ℂ) (x : Fin n → ℂ) ↦ e * Complex.I * Complex.I ^ (n * m) * DNPOS.vc m (m - 1) x
```

Uses: [`DNPOS.vc`](VERIFY-DEFINITIONS.md#def-dnpos-vc).

### File `Library/MilnorTools/RootDescend.lean`

<a id="def-fusslink-setfin"></a>
**`FUSSLINK.setFin`** (line 118). The finite set structure of a set of nodes (any one would do).

```lean
@[instance_reducible] def FUSSLINK.setFin : {B : Type} → [Fintype B] → (K : Set B) → Fintype ↑K :=
fun {B : Type} [Fintype B] (K : Set B) ↦ Fintype.ofFinite ↑K
```

<a id="def-fusslink-pcs"></a>
**`FUSSLINK.pcs`** (line 132). The standard parabolic subgroup `W_K` with its Coxeter system.

```lean
@[reducible] def FUSSLINK.pcs : {B W : Type} →
  [inst : Group W] →
    [Finite W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → (K : Set B) → CoxeterSystem (F13.restrictMatrix M K) ↥(F13.parabolic cs K) :=
fun {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (K : Set B) ↦
  F59.OppAux.compCs cs K
```

Uses: [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`F59.OppAux.compCs`](#def-f59-oppaux-compcs).

<a id="def-fusslink-em"></a>
**`FUSSLINK.em`** (line 135). The inclusion of the span of the simple roots of `K`.

```lean
@[reducible] def FUSSLINK.em : {B : Type} → (K : Set B) → (↑K →₀ ℝ) → B →₀ ℝ :=
fun {B : Type} (K : Set B) ↦ Finsupp.mapDomain Subtype.val
```

<a id="def-fusslink-pchi"></a>
**`FUSSLINK.pchi`** (line 138). The colouring of `K`.

```lean
@[reducible] def FUSSLINK.pchi : {B W : Type} →
  [inst : Group W] →
    [inst_1 : Finite W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (K : Set B) → F16.Bicolouring (FUSSLINK.pcs cs K) :=
fun {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (K : Set B) ↦
  F59.OppAux.compChi cs χ K
```

Uses: [`F59.OppAux.compChi`](#def-f59-oppaux-compchi), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-fusslink-comps"></a>
**`FUSSLINK.Comps`** (line 268). **THE COMPONENTS OF THE COMPLEMENT OF `N`**: the sets `P 0, ..., P (r-1)` of nodes are the vertex sets of the connected components of the Coxeter graph on the nodes outside `N`: they cover the complement of `N`, they are disjoint, nodes of different sets commute, and each `P j` carries a connected Coxeter graph.

```lean
structure FUSSLINK.Comps {B : Type} (M : CoxeterMatrix B) (N : Finset B) {r : ℕ} (P : Fin r → Set B) : Prop
number of parameters: 5
fields:
  FUSSLINK.Comps.cover : ∀ (i : B), i ∉ N ↔ ∃ (j : Fin r), i ∈ P j
  FUSSLINK.Comps.disj : ∀ (j k : Fin r), j ≠ k → Disjoint (P j) (P k)
  FUSSLINK.Comps.comm : ∀ (j k : Fin r), j ≠ k → ∀ a ∈ P j, ∀ b ∈ P k, M.M a b = 2
  FUSSLINK.Comps.irr : ∀ (j : Fin r), F16.IsIrreducible (F13.restrictMatrix M (P j))
constructor:
  FUSSLINK.Comps.mk {B : Type} {M : CoxeterMatrix B} {N : Finset B} {r : ℕ} {P : Fin r → Set B}
    (cover : ∀ (i : B), i ∉ N ↔ ∃ (j : Fin r), i ∈ P j) (disj : ∀ (j k : Fin r), j ≠ k → Disjoint (P j) (P k))
    (comm : ∀ (j k : Fin r), j ≠ k → ∀ a ∈ P j, ∀ b ∈ P k, M.M a b = 2)
    (irr : ∀ (j : Fin r), F16.IsIrreducible (F13.restrictMatrix M (P j))) : FUSSLINK.Comps M N P
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F13.restrictMatrix`](#def-f13-restrictmatrix).

### File `Library/MilnorTools/RotToPMul.lean`

<a id="def-rotlev-eigc"></a>
**`ROTLEV.EigC`** (line 40). The eigenspace `{ x ∈ V_ℂ : w x = exp(2πi j/(mh + 2)) x }` of a pair `p = (j, w)`; `V_ℂ = ℂ ⊗ V`, `h` is the order of the Coxeter element (`χ.order`).

```lean
def ROTLEV.EigC : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℕ × W → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (p : ℕ × W) ↦
  Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) p.2))
    (Complex.exp (2 * ↑Real.pi * Complex.I * ↑p.1 / (↑m * ↑χ.order + 2)))
```

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-rotlev-em"></a>
**`ROTLEV.EM`** (line 45). The space `E(D, H)` of the `x ∈ V_ℂ` with `g x = x` for each `g ∈ D` and `w x = exp(2πi j/(mh + 2)) x` for each `(j, w) ∈ H`.

```lean
def ROTLEV.EM : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Set W → Set (ℕ × W) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ)
    (D : Set W) (H : Set (ℕ × W)) ↦
  (⨅ g ∈ D, Module.End.eigenspace (LinearMap.baseChange ℂ ((F16.CoxeterSystem.geometricRepresentation cs) g)) 1) ⊓
    ⨅ p ∈ H, ROTLEV.EigC cs χ m p
```

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`ROTLEV.EigC`](#def-rotlev-eigc), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `Library/MilnorTools/ScalOfComm.lean`

<a id="def-clhreal-dj"></a>
**`CLHREAL.Dj`** (line 43). The convex set `D_j^±` (`s = 1` or `s = -1`): `Re (b, z) > 0` for each positive root `b` that is not `α_j`, and `s Im (α_j, z) > 0`.

```lean
def CLHREAL.Dj : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ℝ → B → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (s : ℝ) (j : B) ↦
  {z : B → ℂ |
    (∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → ↑u ≠ F16.simpleRoot j → 0 < ((CLFOLDOPP.pr M ↑u) z).re) ∧
      0 < s * ((CLFOLDOPP.pr M (F16.simpleRoot j)) z).im}
```

Uses: [`F16.aPos`](VERIFY.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY.md#def-f16-isnonneg), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-clhreal-wa"></a>
**`CLHREAL.wa`** (line 47). The action of `g ∈ W` on `V_ℂ`, in the complex coordinates.

```lean
def CLHREAL.wa : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → W → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (g : W)
    (z : B → ℂ) ↦
  CLFOLDOPP.vc cs (g • (CLFOLDOPP.vcH cs).symm z)
```

Uses: [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`CLFOLDOPP.vcH`](VERIFY-DEFINITIONS.md#def-clfoldopp-vch), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionVC`](VERIFY.md#def-clchart-instmulactionvc).

<a id="def-clhreal-pr"></a>
**`CLHREAL.PR`** (line 974). The finite set of the positive roots.

```lean
def CLHREAL.PR : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Finset (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  Finset.filter F16.IsNonneg (F16.aPos cs)
```

Uses: [`F16.aPos`](VERIFY.md#def-f16-apos), [`F16.IsNonneg`](VERIFY.md#def-f16-isnonneg).

<a id="def-clhreal-wc"></a>
**`CLHREAL.wC`** (line 1138). The action of `g` on `V_ℂ` as a linear map.

```lean
def CLHREAL.wC : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → W → (B → ℂ) →L[ℂ] B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (g : W) ↦
  ∑ k : B,
    (ContinuousLinearMap.proj k).smulRight
      (CLFOLDOPP.cv (((F16.CoxeterSystem.geometricRepresentation cs) g) (F16.simpleRoot k)))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `Library/MilnorTools/SeedAt.lean`

<a id="def-vtx-us"></a>
**`VTX.US`** (line 60). The space `U = Π_c V_c`, in the coordinates of the simple roots.

```lean
@[reducible] def VTX.US : {B : Type} → {r : ℕ} → (Fin r → Set B) → Type :=
fun {B : Type} {r : ℕ} (P : Fin r → Set B) ↦ (c : Fin r) → ↑(P c) → ℂ
```

<a id="def-vtx-ac"></a>
**`VTX.ac`** (line 63). The action of `W` on the coordinates.

```lean
def VTX.ac : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → W → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (g : W)
    (x : B → ℂ) ↦
  CLFOLDOPP.vc cs (g • (CLFOLDOPP.vcH cs).symm x)
```

Uses: [`CLFOLDOPP.vc`](VERIFY.md#def-clfoldopp-vc), [`CLFOLDOPP.vcH`](VERIFY-DEFINITIONS.md#def-clfoldopp-vch), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`CLCHART.instMulActionVC`](VERIFY.md#def-clchart-instmulactionvc).

<a id="def-vtx-issec"></a>
**`VTX.IsSec`** (line 72). `ξ` is a holomorphic, equivariant section of the local forms `p` near the point `z` of the ray: `p (ξ u) = u`, `ξ 0 = z`.

```lean
structure VTX.IsSec {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) {r : ℕ} {P : Fin r → Set B} (z : B → ℂ) (p : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ)
  (ξ : VTX.US P → B → ℂ) : Prop
number of parameters: 13
fields:
  VTX.IsSec.an : AnalyticAt ℂ ξ 0
  VTX.IsSec.zero : ξ 0 = z
  VTX.IsSec.sec : ∀ᶠ (u : VTX.US P) in nhds 0, ∀ (c : Fin r), p c (ξ u) = u c
  VTX.IsSec.eqv : ∀ (g : W),
      VTX.ac cs g z = z → ∀ᶠ (u : VTX.US P) in nhds 0, (ξ fun (c : Fin r) ↦ p c (VTX.ac cs g (ξ u))) = VTX.ac cs g (ξ u)
constructor:
  VTX.IsSec.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {r : ℕ} {P : Fin r → Set B} {z : B → ℂ} {p : (c : Fin r) → (B → ℂ) → ↑(P c) → ℂ}
    {ξ : VTX.US P → B → ℂ} (an : AnalyticAt ℂ ξ 0) (zero : ξ 0 = z)
    (sec : ∀ᶠ (u : VTX.US P) in nhds 0, ∀ (c : Fin r), p c (ξ u) = u c)
    (eqv :
      ∀ (g : W),
        VTX.ac cs g z = z →
          ∀ᶠ (u : VTX.US P) in nhds 0, (ξ fun (c : Fin r) ↦ p c (VTX.ac cs g (ξ u))) = VTX.ac cs g (ξ u)) :
    VTX.IsSec cs z p ξ
```

Uses: [`VTX.ac`](#def-vtx-ac), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`VTX.US`](#def-vtx-us).

### File `Library/MilnorTools/ShWinInj.lean`

<a id="def-linkm-va"></a>
**`LINKM.va`** (line 40). The place of the vertex `v_i`: `(0, i)` for a node of the colour `0` (`false`), `(-1, i)` for a node of the colour `1` (`true`).

```lean
def LINKM.va : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → B → ℤ × B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (i : B) ↦
  if χ.colour i = true then (-1, i) else (0, i)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-linkm-vt"></a>
**`LINKM.vt`** (line 43). The vertex `g v_i = [va i; g ω_i]`; its stabiliser in `W` is `g W_(I - i) g⁻¹`.

```lean
def LINKM.vt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → B → W → TUBE.Vx B :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (i : B) (g : W) ↦
  VIII11M.cl χ st m (LINKM.va χ i) (((F16.CoxeterSystem.geometricRepresentation cs) g) (TWM.fundW M i))
```

Uses: [`LINKM.va`](#def-linkm-va), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`TWM.fundW`](VERIFY.md#def-twm-fundw).

<a id="def-linkm-pm"></a>
**`LINKM.pm`** (line 49). The map on pairs `(place, vector)` of the component `W_c`: `(x', y') ↦ (κ x', g (y' + τ(x') ω_i))`.

```lean
def LINKM.pm : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {r : ℕ} →
        {P : Fin r → Set B} →
          CoxeterSystem M W →
            B →
              ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                ((c : Fin r) → ℤ × ↑(P c) → ℝ) → W → (c : Fin r) → (ℤ × ↑(P c)) × (↑(P c) →₀ ℝ) → (ℤ × B) × (B →₀ ℝ) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {r : ℕ} {P : Fin r → Set B} (cs : CoxeterSystem M W) (i : B)
    (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (g : W) (c : Fin r)
    (q : (ℤ × ↑(P c)) × (↑(P c) →₀ ℝ)) ↦
  (κ c q.1, ((F16.CoxeterSystem.geometricRepresentation cs) g) (FUSSLINK.em (P c) q.2 + τ c q.1 • TWM.fundW M i))
```

Uses: [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSLINK.em`](#def-fusslink-em), [`TWM.fundW`](VERIFY.md#def-twm-fundw).

<a id="def-linkm-ph"></a>
**`LINKM.ph`** (line 53). **the vertex map** `φ_c`: a vertex `[x'; y']` of the complex of `W_c` goes to `[κ x'; g (y' + τ(x') ω_i)]`.

```lean
def LINKM.ph : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      {r : ℕ} →
        {P : Fin r → Set B} →
          CoxeterSystem M W →
            B →
              ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                ((c : Fin r) → ℤ × ↑(P c) → ℝ) → W → (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} {r : ℕ} {P : Fin r → Set B} (cs : CoxeterSystem M W) (i : B)
    (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (g : W) (c : Fin r) (v : TUBE.Vx ↑(P c)) ↦
  LINKM.pm cs i κ τ g c '' v
```

Uses: [`LINKM.pm`](#def-linkm-pm), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx).

<a id="def-linkm-star"></a>
**`LINKM.Star`** (line 56). **the facet at `g v_i` of a family of facets of the components**: `g v_i` and the images of the vertices of all `F c`.

```lean
def LINKM.Star : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          {r : ℕ} →
            {P : Fin r → Set B} →
              F16.Bicolouring cs →
                (B → B) →
                  ℕ →
                    B →
                      ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                        ((c : Fin r) → ℤ × ↑(P c) → ℝ) → W → ((c : Fin r) → Set (TUBE.Vx ↑(P c))) → Set (TUBE.Vx B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {r : ℕ} {P : Fin r → Set B}
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B)
    (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) (g : W) (F : (c : Fin r) → Set (TUBE.Vx ↑(P c))) ↦
  insert (LINKM.vt χ st m i g) {v : TUBE.Vx B | ∃ (c : Fin r), ∃ e ∈ F c, v = LINKM.ph cs i κ τ g c e}
```

Uses: [`LINKM.ph`](#def-linkm-ph), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`LINKM.vt`](#def-linkm-vt).

<a id="def-linkm-cstar"></a>
**`LINKM.CStar`** (line 60). The cluster at `v_i` of a family of clusters of the components.

```lean
def LINKM.CStar : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          {r : ℕ} →
            {P : Fin r → Set B} →
              F16.Bicolouring cs →
                (B → B) → ℕ → B → ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → ((c : Fin r) → Set (ℤ × ↑(P c))) → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {r : ℕ} {P : Fin r → Set B}
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B)
    (C' : (c : Fin r) → Set (ℤ × ↑(P c))) ↦
  {x : ℤ × B | VIII11M.SL χ st m (LINKM.va χ i) x ∨ ∃ (c : Fin r), ∃ x' ∈ C' c, x = κ c x'}
```

Uses: [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`LINKM.va`](#def-linkm-va), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-linkm-pg"></a>
**`LINKM.Pg`** (line 64). The cluster of the places at the time `s` and of the places at the time `s + 1 + p h`; it is the cluster of the times `s` and `s - 1 - (m - p) h`, so `Pg 0 p = TUBE.Pos (m - p)`.

```lean
def LINKM.Pg : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → ℤ → ℕ → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (s : ℤ) (p : ℕ) ↦
  {x : ℤ × B | ∃ (y : ℤ × B), FUSSPL.IsPl χ y ∧ (y.1 = s ∨ y.1 = s + 1 + ↑p * ↑χ.order) ∧ VIII11M.SL χ st m y x}
```

Uses: [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-linkm-pts"></a>
**`LINKM.Pts`** (line 68). `u_c` are the parts of `w ∈ W_(I - i)` in the components.

```lean
def LINKM.Pts : {B W : Type} →
  [inst : Group W] →
    [Finite W] →
      {M : CoxeterMatrix B} →
        {r : ℕ} →
          {P : Fin r → Set B} → (cs : CoxeterSystem M W) → W → ((c : Fin r) → ↥(F13.parabolic cs (P c))) → Prop :=
fun {B W : Type} [Group W] [Finite W] {M : CoxeterMatrix B} {r : ℕ} {P : Fin r → Set B} (cs : CoxeterSystem M W) (w : W)
    (u : (c : Fin r) → ↥(F13.parabolic cs (P c))) ↦
  ∀ (c : Fin r) (x : ↑(P c) →₀ ℝ),
    ((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSLINK.em (P c) x) =
      FUSSLINK.em (P c) (((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c))) (u c)) x)
```

Uses: [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSLINK.em`](#def-fusslink-em).

<a id="def-linkm-labels"></a>
**`LINKM.LABELS`** (line 79). **THE LABELS** (Lemma 1.2 (a) to (d)).

```lean
structure LINKM.LABELS {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B) (s' : (c : Fin r) → ↑(P c) → ↑(P c))
  (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) : Prop
number of parameters: 16
fields:
  LINKM.LABELS.pl : ∀ (c : Fin r) (x : ℤ × ↑(P c)), FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x → FUSSPL.IsPl χ (κ c x)
  LINKM.LABELS.sh : ∀ (c : Fin r) (x : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        ∀ (k : ℤ), κ c (FUSSPL.shk (FUSSLINK.pchi χ (P c)) (s' c) m k x) = FUSSPL.shk χ st m k (κ c x)
  LINKM.LABELS.inj : ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
          VIII11M.SL χ st m (κ c x) (κ c z) → VIII11M.SL (FUSSLINK.pchi χ (P c)) (s' c) m x z
  LINKM.LABELS.dis : ∀ (c d : Fin r) (x : ℤ × ↑(P c)) (z : ℤ × ↑(P d)),
      c ≠ d →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P d)) z → ¬VIII11M.SL χ st m (κ c x) (κ d z)
  LINKM.LABELS.sur : ∀ (x : ℤ × B),
      FUSSPL.IsPl χ x →
        ¬VIII11M.SL χ st m (LINKM.va χ i) x →
          (VIII11M.Cp χ st m (LINKM.va χ i) x ↔
            ∃ (c : Fin r) (z : ℤ × ↑(P c)), FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z ∧ x = κ c z)
  LINKM.LABELS.cp : ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
          (VIII11M.Cp χ st m (κ c x) (κ c z) ↔ VIII11M.Cp (FUSSLINK.pchi χ (P c)) (s' c) m x z)
  LINKM.LABELS.cr : ∀ (c d : Fin r) (x : ℤ × ↑(P c)) (z : ℤ × ↑(P d)),
      c ≠ d →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P d)) z → VIII11M.Cp χ st m (κ c x) (κ d z)
  LINKM.LABELS.b0 : ∀ (c : Fin r) (k : ↑(P c)),
      χ.colour ↑k = false →
        ∀ p ≤ m, κ c ((FUSSPL.up (FUSSLINK.pchi χ (P c)) (s' c))^[p] (0, k)) = (FUSSPL.up χ st)^[p] (0, ↑k)
  LINKM.LABELS.b1 : ∀ (c : Fin r) (k : ↑(P c)),
      χ.colour ↑k = true →
        κ c (-1, k) = (-1, ↑k) ∧
          ∀ p ≤ m, κ c ((FUSSPL.up (FUSSLINK.pchi χ (P c)) (s' c))^[p] (1, k)) = (FUSSPL.up χ st)^[p] (1, ↑k)
  LINKM.LABELS.bl : ∀ (c : Fin r) (x : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        ∀ j < m,
          ↑j * ↑(FUSSLINK.pchi χ (P c)).order < x.1 →
            x.1 ≤ (↑j + 1) * ↑(FUSSLINK.pchi χ (P c)).order →
              ↑j * ↑χ.order < (κ c x).1 ∧ (κ c x).1 ≤ (↑j + 1) * ↑χ.order
  LINKM.LABELS.mono : ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
          ¬VIII11M.Cp (FUSSLINK.pchi χ (P c)) (s' c) m x z → (x.1 < z.1 ↔ (κ c x).1 < (κ c z).1)
  LINKM.LABELS.lv : ∀ (c : Fin r) (x : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        0 ≤ x.1 →
          x.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
            0 ≤ (κ c x).1 ∧
              (κ c x).1 ≤ VIII11M.Lp χ m - 1 ∧
                FUSSPL.lv χ (κ c x) = FUSSLINK.em (P c) (FUSSPL.lv (FUSSLINK.pchi χ (P c)) x) + τ c x • TWM.fundW M i
  LINKM.LABELS.tw : ∀ (c : Fin r) (x : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        ∀ (k : ℤ),
          τ c (FUSSPL.shk (FUSSLINK.pchi χ (P c)) (s' c) m k x) • TWM.fundW M i =
            FUSSPL.sgv (↑m * k) (τ c x • TWM.fundW M i)
  LINKM.LABELS.bk : ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
      FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
          0 ≤ x.1 →
            x.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
              0 ≤ z.1 →
                z.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
                  VIII11M.bk χ (κ c x) (κ c z) = VIII11M.bk (FUSSLINK.pchi χ (P c)) x z
constructor:
  LINKM.LABELS.mk {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {i : B} {r : ℕ} {P : Fin r → Set B}
    {s' : (c : Fin r) → ↑(P c) → ↑(P c)} {κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B} {τ : (c : Fin r) → ℤ × ↑(P c) → ℝ}
    (pl : ∀ (c : Fin r) (x : ℤ × ↑(P c)), FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x → FUSSPL.IsPl χ (κ c x))
    (sh :
      ∀ (c : Fin r) (x : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          ∀ (k : ℤ), κ c (FUSSPL.shk (FUSSLINK.pchi χ (P c)) (s' c) m k x) = FUSSPL.shk χ st m k (κ c x))
    (inj :
      ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
            VIII11M.SL χ st m (κ c x) (κ c z) → VIII11M.SL (FUSSLINK.pchi χ (P c)) (s' c) m x z)
    (dis :
      ∀ (c d : Fin r) (x : ℤ × ↑(P c)) (z : ℤ × ↑(P d)),
        c ≠ d →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
            FUSSPL.IsPl (FUSSLINK.pchi χ (P d)) z → ¬VIII11M.SL χ st m (κ c x) (κ d z))
    (sur :
      ∀ (x : ℤ × B),
        FUSSPL.IsPl χ x →
          ¬VIII11M.SL χ st m (LINKM.va χ i) x →
            (VIII11M.Cp χ st m (LINKM.va χ i) x ↔
              ∃ (c : Fin r) (z : ℤ × ↑(P c)), FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z ∧ x = κ c z))
    (cp :
      ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
            (VIII11M.Cp χ st m (κ c x) (κ c z) ↔ VIII11M.Cp (FUSSLINK.pchi χ (P c)) (s' c) m x z))
    (cr :
      ∀ (c d : Fin r) (x : ℤ × ↑(P c)) (z : ℤ × ↑(P d)),
        c ≠ d →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
            FUSSPL.IsPl (FUSSLINK.pchi χ (P d)) z → VIII11M.Cp χ st m (κ c x) (κ d z))
    (b0 :
      ∀ (c : Fin r) (k : ↑(P c)),
        χ.colour ↑k = false →
          ∀ p ≤ m, κ c ((FUSSPL.up (FUSSLINK.pchi χ (P c)) (s' c))^[p] (0, k)) = (FUSSPL.up χ st)^[p] (0, ↑k))
    (b1 :
      ∀ (c : Fin r) (k : ↑(P c)),
        χ.colour ↑k = true →
          κ c (-1, k) = (-1, ↑k) ∧
            ∀ p ≤ m, κ c ((FUSSPL.up (FUSSLINK.pchi χ (P c)) (s' c))^[p] (1, k)) = (FUSSPL.up χ st)^[p] (1, ↑k))
    (bl :
      ∀ (c : Fin r) (x : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          ∀ j < m,
            ↑j * ↑(FUSSLINK.pchi χ (P c)).order < x.1 →
              x.1 ≤ (↑j + 1) * ↑(FUSSLINK.pchi χ (P c)).order →
                ↑j * ↑χ.order < (κ c x).1 ∧ (κ c x).1 ≤ (↑j + 1) * ↑χ.order)
    (mono :
      ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
            ¬VIII11M.Cp (FUSSLINK.pchi χ (P c)) (s' c) m x z → (x.1 < z.1 ↔ (κ c x).1 < (κ c z).1))
    (lv :
      ∀ (c : Fin r) (x : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          0 ≤ x.1 →
            x.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
              0 ≤ (κ c x).1 ∧
                (κ c x).1 ≤ VIII11M.Lp χ m - 1 ∧
                  FUSSPL.lv χ (κ c x) = FUSSLINK.em (P c) (FUSSPL.lv (FUSSLINK.pchi χ (P c)) x) + τ c x • TWM.fundW M i)
    (tw :
      ∀ (c : Fin r) (x : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          ∀ (k : ℤ),
            τ c (FUSSPL.shk (FUSSLINK.pchi χ (P c)) (s' c) m k x) • TWM.fundW M i =
              FUSSPL.sgv (↑m * k) (τ c x • TWM.fundW M i))
    (bk :
      ∀ (c : Fin r) (x z : ℤ × ↑(P c)),
        FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) x →
          FUSSPL.IsPl (FUSSLINK.pchi χ (P c)) z →
            0 ≤ x.1 →
              x.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
                0 ≤ z.1 →
                  z.1 ≤ VIII11M.Lp (FUSSLINK.pchi χ (P c)) m - 1 →
                    VIII11M.bk χ (κ c x) (κ c z) = VIII11M.bk (FUSSLINK.pchi χ (P c)) x z) :
    LINKM.LABELS cs χ st m i P s' κ τ
```

Uses: [`FUSSPL.shk`](VERIFY.md#def-fusspl-shk), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11M.Cp`](VERIFY.md#def-viii11m-cp), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`VIII11M.Lp`](VERIFY.md#def-viii11m-lp), [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`FUSSPL.up`](VERIFY.md#def-fusspl-up), [`FUSSPL.sgv`](VERIFY.md#def-fusspl-sgv), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`LINKM.va`](#def-linkm-va), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`FUSSLINK.em`](#def-fusslink-em), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`TWM.fundW`](VERIFY.md#def-twm-fundw), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-linkm-clusters"></a>
**`LINKM.CLUSTERS`** (line 102). **THE CLUSTERS**: the `m`-clusters that contain the label of `v_i` correspond one to one to the families of `m`-clusters of the components; the clusters `Pg s p`, `s` the time of `v_i`, correspond to each other.

```lean
def LINKM.CLUSTERS : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) → ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) ↦
  Set.BijOn (LINKM.CStar χ st m i κ)
      {C' : (c : Fin r) → Set (ℤ × ↑(P c)) | ∀ (c : Fin r), VIII11M.IsCl (FUSSLINK.pchi χ (P c)) (s' c) m (C' c)}
      {C : Set (ℤ × B) | VIII11M.IsCl χ st m C ∧ LINKM.va χ i ∈ C} ∧
    ∀ p ≤ m,
      (LINKM.CStar χ st m i κ fun (c : Fin r) ↦ LINKM.Pg (FUSSLINK.pchi χ (P c)) (s' c) m (LINKM.va χ i).1 p) =
        LINKM.Pg χ st m (LINKM.va χ i).1 p
```

Uses: [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`LINKM.va`](#def-linkm-va), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LINKM.Pg`](#def-linkm-pg), [`LINKM.CStar`](#def-linkm-cstar), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl).

<a id="def-linkm-facets"></a>
**`LINKM.FACETS`** (line 107). **THE FACETS** (Lemma 1.2 (f)): for each `g` the facets that contain `g v_i` correspond one to one to the families of facets of the components; `φ_c v` is in the facet of `F` if and only if `v` is in `F c`, and it is not `g v_i` (that `φ_c` is one to one follows by hand from `sh`, `inj` and `tw`); the group element; the group `W_(I - i)`.

```lean
def LINKM.FACETS : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) →
                          ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → ((c : Fin r) → ℤ × ↑(P c) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) ↦
  ∀ (g : W),
    Set.BijOn (LINKM.Star χ st m i κ τ g)
        {F : (c : Fin r) → Set (TUBE.Vx ↑(P c)) | ∀ (c : Fin r), F c ∈ VIII11M.Fcs (FUSSLINK.pchi χ (P c)) (s' c) m}
        {A : Set (TUBE.Vx B) | A ∈ VIII11M.Fcs χ st m ∧ LINKM.vt χ st m i g ∈ A} ∧
      (∀ (F : (c : Fin r) → Set (TUBE.Vx ↑(P c))),
          (∀ (c : Fin r), F c ∈ VIII11M.Fcs (FUSSLINK.pchi χ (P c)) (s' c) m) →
            (∀ (c : Fin r),
                ∀ v ∈ VIII11M.Vtx (FUSSLINK.pchi χ (P c)) (s' c) m,
                  LINKM.ph cs i κ τ g c v ∈ LINKM.Star χ st m i κ τ g F ↔ v ∈ F c) ∧
              ∀ (c : Fin r), ∀ v ∈ F c, LINKM.ph cs i κ τ g c v ≠ LINKM.vt χ st m i g) ∧
        ∀ (w : W) (u : (c : Fin r) → ↥(F13.parabolic cs (P c))),
          w ∈ F16.parabolic cs {j : B | j ≠ i} →
            LINKM.Pts cs w u →
              (∀ (C' : (c : Fin r) → Set (ℤ × ↑(P c))),
                  (∀ (c : Fin r), VIII11M.IsCl (FUSSLINK.pchi χ (P c)) (s' c) m (C' c)) →
                    (LINKM.Star χ st m i κ τ g fun (c : Fin r) ↦
                        VIII11M.fac (FUSSLINK.pchi χ (P c)) (s' c) m (C' c) (u c) 0) =
                      VIII11M.fac χ st m (LINKM.CStar χ st m i κ C') (g * w) 0) ∧
                ∀ (F : (c : Fin r) → Set (TUBE.Vx ↑(P c))),
                  (∀ (c : Fin r), F c ∈ VIII11M.Fcs (FUSSLINK.pchi χ (P c)) (s' c) m) →
                    LINKM.Star χ st m i κ τ (g * w) F =
                      LINKM.Star χ st m i κ τ g fun (c : Fin r) ↦ VIII11M.Wa (FUSSLINK.pcs cs (P c)) (u c) '' F c
```

Uses: [`VIII11M.Vtx`](VERIFY-DEFINITIONS.md#def-viii11m-vtx), [`F16.parabolic`](VERIFY-DEFINITIONS.md#def-f16-parabolic), [`LINKM.ph`](#def-linkm-ph), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`LINKM.vt`](#def-linkm-vt), [`LINKM.Star`](#def-linkm-star), [`LINKM.CStar`](#def-linkm-cstar), [`VIII11M.IsCl`](VERIFY.md#def-viii11m-iscl), [`VIII11M.Wa`](VERIFY-DEFINITIONS.md#def-viii11m-wa), [`VIII11M.fac`](VERIFY.md#def-viii11m-fac), [`LINKM.Pts`](#def-linkm-pts).

<a id="def-linkm-walls"></a>
**`LINKM.WALLS`** (line 116). **THE WALLS** (Lemma 1.2 (e)): the walls of the facet at a vertex that is not `g v_i` are the walls of the facets of the components, next to next, with the same coefficients; the coefficients at the vertices of the other components are `0`.

```lean
def LINKM.WALLS : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) →
                          ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → ((c : Fin r) → ℤ × ↑(P c) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) ↦
  ∀ (g : W) (F : (c : Fin r) → Set (TUBE.Vx ↑(P c))),
    (∀ (c : Fin r), F c ∈ VIII11M.Fcs (FUSSLINK.pchi χ (P c)) (s' c) m) →
      (∀ (c : Fin r) (G : Set (TUBE.Vx ↑(P c))) (v v' : TUBE.Vx ↑(P c)) (q : TUBE.Vx ↑(P c) → ℝ),
          TUBE.WallF (FUSSLINK.pchi χ (P c)) (s' c) m (F c) G v v' q →
            ∃ (q' : TUBE.Vx B → ℝ),
              TUBE.WallF χ st m (LINKM.Star χ st m i κ τ g F) (LINKM.Star χ st m i κ τ g (Function.update F c G))
                  (LINKM.ph cs i κ τ g c v) (LINKM.ph cs i κ τ g c v') q' ∧
                (∀ e ∈ F c, e ≠ v → q' (LINKM.ph cs i κ τ g c e) = q e) ∧
                  ∀ (d : Fin r), d ≠ c → ∀ e ∈ F d, q' (LINKM.ph cs i κ τ g d e) = 0) ∧
        ∀ (A' : Set (TUBE.Vx B)) (b b' : TUBE.Vx B) (q' : TUBE.Vx B → ℝ),
          TUBE.WallF χ st m (LINKM.Star χ st m i κ τ g F) A' b b' q' →
            b ≠ LINKM.vt χ st m i g →
              ∃ (c : Fin r) (G : Set (TUBE.Vx ↑(P c))) (v : TUBE.Vx ↑(P c)) (v' : TUBE.Vx ↑(P c)),
                (TUBE.WallF (FUSSLINK.pchi χ (P c)) (s' c) m (F c) G v v' fun (e : TUBE.Vx ↑(P c)) ↦
                    q' (LINKM.ph cs i κ τ g c e)) ∧
                  A' = LINKM.Star χ st m i κ τ g (Function.update F c G) ∧
                    b = LINKM.ph cs i κ τ g c v ∧
                      b' = LINKM.ph cs i κ τ g c v' ∧ ∀ (d : Fin r), d ≠ c → ∀ e ∈ F d, q' (LINKM.ph cs i κ τ g d e) = 0
```

Uses: [`LINKM.ph`](#def-linkm-ph), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`TUBE.WallF`](VERIFY-DEFINITIONS.md#def-tube-wallf), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`LINKM.vt`](#def-linkm-vt), [`LINKM.Star`](#def-linkm-star).

### File `Library/MilnorTools/SimplexSignEq.lean`

<a id="def-paperiv-unitsphere"></a>
**`PaperIV.UnitSphere`** (line 18). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def PaperIV.UnitSphere : ℕ → Type :=
fun (d : ℕ) ↦ { x : Fin (d + 1) → ℝ // ∑ i : Fin (d + 1), x i ^ 2 = 1 }
```

<a id="def-paperiv-northpole"></a>
**`PaperIV.northPole`** (line 20). The source file has no comment on this definition; its meaning is the text below.

```lean
def PaperIV.northPole : (d : ℕ) → PaperIV.UnitSphere d :=
fun (d : ℕ) ↦
  let x := fun (i : Fin (d + 1)) ↦ if i = 0 then 1 else 0;
  ⟨x, PaperIV.northPole._proof_2 d⟩
```

Uses: [`PaperIV.UnitSphere`](#def-paperiv-unitsphere).

<a id="def-paperiv-iswedgepoint"></a>
**`PaperIV.isWedgePoint`** (line 29). The source file has no comment on this definition; its meaning is the text below.

```lean
def PaperIV.isWedgePoint : {d m : ℕ} → Fin m × PaperIV.UnitSphere d ⊕ Unit → Prop :=
fun {d m : ℕ} (x : Fin m × PaperIV.UnitSphere d ⊕ Unit) ↦
  match x with
  | Sum.inl p => p.2 = PaperIV.northPole d
  | Sum.inr val => True
```

Uses: [`PaperIV.UnitSphere`](#def-paperiv-unitsphere), [`PaperIV.northPole`](#def-paperiv-northpole).

<a id="def-paperiv-wedgerelation"></a>
**`PaperIV.wedgeRelation`** (line 33). The source file has no comment on this definition; its meaning is the text below.

```lean
def PaperIV.wedgeRelation : (d m : ℕ) → Setoid (Fin m × PaperIV.UnitSphere d ⊕ Unit) :=
fun (d m : ℕ) ↦
  { r := fun (x y : Fin m × PaperIV.UnitSphere d ⊕ Unit) ↦ x = y ∨ PaperIV.isWedgePoint x ∧ PaperIV.isWedgePoint y,
    iseqv := PaperIV.wedgeRelation._proof_1 d m }
```

Uses: [`PaperIV.isWedgePoint`](#def-paperiv-iswedgepoint), [`PaperIV.UnitSphere`](#def-paperiv-unitsphere).

<a id="def-paperiv-spherewedge"></a>
**`PaperIV.SphereWedge`** (line 45). The quotient wedge of `m` copies of the `d`-sphere.

```lean
@[reducible] def PaperIV.SphereWedge : ℕ → ℕ → Type :=
fun (d m : ℕ) ↦ Quotient (PaperIV.wedgeRelation d m)
```

Uses: [`PaperIV.wedgeRelation`](#def-paperiv-wedgerelation), [`PaperIV.UnitSphere`](#def-paperiv-unitsphere).

<a id="def-paperiv-homotopyequivalent"></a>
**`PaperIV.HomotopyEquivalent`** (line 49). The source file has no comment on this definition; its meaning is the text below.

```lean
def PaperIV.HomotopyEquivalent : (X Y : Type) → [TopologicalSpace X] → [TopologicalSpace Y] → Prop :=
fun (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] ↦
  ∃ (f : C(X, Y)) (g : C(Y, X)), (g.comp f).Homotopic (ContinuousMap.id X) ∧ (f.comp g).Homotopic (ContinuousMap.id Y)
```

### File `Library/MilnorTools/SmulMemCl.lean`

<a id="def-obedge-prr"></a>
**`OBEDGE.prR`** (line 42). The linear form `x ↦ (u, x)` on the real space `V`; `x` has its coordinates in the basis of the simple roots, and `( , )` is the reflection form (the roots have length 1).

```lean
def OBEDGE.prR : {B : Type} → [Fintype B] → CoxeterMatrix B → (B →₀ ℝ) → (B → ℝ) →L[ℝ] ℝ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (u : B →₀ ℝ) ↦
  ∑ i : B, ((F16.CoxeterMatrix.geometricForm M) u) (F16.simpleRoot i) • ContinuousLinearMap.proj i
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-obedge-och"></a>
**`OBEDGE.oCh`** (line 46). The open chamber `C`: `(α_j, x) > 0` for each simple root `α_j`.

```lean
def OBEDGE.oCh : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℝ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦ {x : B → ℝ | ∀ (j : B), 0 < (OBEDGE.prR M (F16.simpleRoot j)) x}
```

Uses: [`OBEDGE.prR`](#def-obedge-prr), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-obedge-cch"></a>
**`OBEDGE.cCh`** (line 49). The closed chamber: `(α_j, x) ≥ 0` for each simple root `α_j`.

```lean
def OBEDGE.cCh : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℝ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦ {x : B → ℝ | ∀ (j : B), 0 ≤ (OBEDGE.prR M (F16.simpleRoot j)) x}
```

Uses: [`OBEDGE.prR`](#def-obedge-prr), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

<a id="def-obedge-re2c"></a>
**`OBEDGE.re2c`** (line 52). A real point as a point of `V_ℂ`.

```lean
def OBEDGE.re2c : {B : Type} → (B → ℝ) → B → ℂ :=
fun {B : Type} (x : B → ℝ) (i : B) ↦ ↑(x i)
```

### File `Library/MilnorTools/SmulRealNorm.lean`

<a id="def-lf-eqv"></a>
**`LF.Eqv`** (line 1663). A symmetry `g` of the system that fixes `z`, with its action `g'` on the component.

```lean
structure LF.Eqv {ι E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  (a : ι → E →L[ℂ] ℂ) (v : ι → E) (em : E' →L[ℂ] E) (pr : E →L[ℂ] E') (z : E) (g : E →L[ℂ] E) (g' : E' →L[ℂ] E')
  (σ : ι → ι) : Prop
number of parameters: 15
fields:
  LF.Eqv.bij : Function.Bijective σ
  LF.Eqv.ga : ∀ (i : ι) (x : E), (a (σ i)) (g x) = (a i) x
  LF.Eqv.gv : ∀ (i : ι), v (σ i) = g (v i)
  LF.Eqv.gz : g z = z
  LF.Eqv.gp : ∀ (x : E), pr (g x) = g' (pr x)
  LF.Eqv.ge : ∀ (e : E'), g (em e) = em (g' e)
constructor:
  LF.Eqv.mk {ι E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    {a : ι → E →L[ℂ] ℂ} {v : ι → E} {em : E' →L[ℂ] E} {pr : E →L[ℂ] E'} {z : E} {g : E →L[ℂ] E} {g' : E' →L[ℂ] E'}
    {σ : ι → ι} (bij : Function.Bijective σ) (ga : ∀ (i : ι) (x : E), (a (σ i)) (g x) = (a i) x)
    (gv : ∀ (i : ι), v (σ i) = g (v i)) (gz : g z = z) (gp : ∀ (x : E), pr (g x) = g' (pr x))
    (ge : ∀ (e : E'), g (em e) = em (g' e)) : LF.Eqv a v em pr z g g' σ
```

<a id="def-cxv-ix"></a>
**`CXV.Ix`** (line 2672). All roots, each `m` times.

```lean
@[reducible] def CXV.Ix : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → ℕ → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ) ↦
  ↥(CLSOL.RR cs) × Fin m
```

Uses: [`CLSOL.RR`](#def-clsol-rr).

<a id="def-cxv-af"></a>
**`CXV.aF`** (line 2675). The forms of the roots.

```lean
def CXV.aF : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] → [inst_2 : Finite W] → (cs : CoxeterSystem M W) → (m : ℕ) → CXV.Ix cs m → (B → ℂ) →L[ℂ] ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)
    (i : CXV.Ix cs m) ↦
  CLFOLDOPP.pr M ↑i.1
```

Uses: [`CLSOL.RR`](#def-clsol-rr), [`CXV.Ix`](#def-cxv-ix), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr).

<a id="def-cxv-vf"></a>
**`CXV.vF`** (line 2678). The vectors of the roots.

```lean
def CXV.vF : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] → [inst_2 : Finite W] → (cs : CoxeterSystem M W) → (m : ℕ) → CXV.Ix cs m → B → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (m : ℕ)
    (i : CXV.Ix cs m) ↦
  CLFOLDOPP.cv ↑i.1
```

Uses: [`CLSOL.RR`](#def-clsol-rr), [`CXV.Ix`](#def-cxv-ix), [`CLFOLDOPP.cv`](VERIFY.md#def-clfoldopp-cv).

<a id="def-cxv-prl"></a>
**`CXV.prL`** (line 2737). The orthogonal projection onto the span of the simple roots of `K`.

```lean
def CXV.prL : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → (K : Set B) → (B → ℂ) →L[ℂ] ↑K → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (K : Set B) ↦
  (CXV.proj_ex cs K).choose
```

Uses: [`NFORM.IsProj`](VERIFY-DEFINITIONS.md#def-nform-isproj).

### File `Library/MilnorTools/SpecialPt.lean`

<a id="def-fr1q-mk"></a>
**`Fr1Q.Mk`** (line 158). A point with a stabilizer in `N(H)/H`.

```lean
def Fr1Q.Mk : {A N : Type} → [inst : Group N] → [MulAction N A] → A → Prop :=
fun {A N : Type} [Group N] [MulAction N A] (y : A) ↦ ∃ (n : N), n ≠ 1 ∧ n • y = y
```

### File `Library/MilnorTools/SphereNotContr.lean`

<a id="def-crgfib-fib"></a>
**`CRGFIB.Fib`** (line 31). The fibre `{g = 1}` in `ℂ^m`, with the subspace topology.

```lean
@[reducible] def CRGFIB.Fib : {m : ℕ} → MvPolynomial (Fin m) ℂ → Type :=
fun {m : ℕ} (g : MvPolynomial (Fin m) ℂ) ↦ { x : Fin m → ℂ // (MvPolynomial.eval x) g = 1 }
```

<a id="def-crgfib-milnornumber"></a>
**`CRGFIB.milnorNumber`** (line 34). The Milnor number: the length of `ℂ[x]` modulo the partial derivatives of `g`.

```lean
def CRGFIB.milnorNumber : {m : ℕ} → MvPolynomial (Fin m) ℂ → ℕ :=
fun {m : ℕ} (g : MvPolynomial (Fin m) ℂ) ↦
  Module.finrank ℂ (MvPolynomial (Fin m) ℂ ⧸ Ideal.span (Set.range fun (i : Fin m) ↦ (MvPolynomial.pderiv i) g))
```

<a id="def-crgfib-milnorbouquet"></a>
**`CRGFIB.MilnorBouquet`** (line 38). **cited: Milnor 1968, Theorem 6.5 with 7.2, and Lemma 9.4**; that the number of spheres is the length of a ring: V.

```lean
def CRGFIB.MilnorBouquet : Prop :=
∀ (m N : ℕ) (w : Fin m → ℕ) (g : MvPolynomial (Fin m) ℂ),
  2 ≤ m →
    (∀ (i : Fin m), 0 < w i) →
      MvPolynomial.IsWeightedHomogeneous w g N →
        (∀ (x : Fin m → ℂ), NCL.Dat.grad g x = 0 ↔ x = 0) →
          PaperIV.HomotopyEquivalent (CRGFIB.Fib g) (PaperIV.SphereWedge (m - 1) (CRGFIB.milnorNumber g))
```

Uses: [`PaperIV.wedgeRelation`](#def-paperiv-wedgerelation), [`PaperIV.UnitSphere`](#def-paperiv-unitsphere), [`PaperIV.SphereWedge`](#def-paperiv-spherewedge), [`CRGFIB.milnorNumber`](#def-crgfib-milnornumber), [`CRGFIB.Fib`](#def-crgfib-fib), [`NCL.Dat.grad`](VERIFY-DEFINITIONS.md#def-ncl-dat-grad), [`PaperIV.HomotopyEquivalent`](#def-paperiv-homotopyequivalent).

<a id="def-crgfib-milnororlik"></a>
**`CRGFIB.MilnorOrlik`** (line 46). **cited: Milnor-Orlik 1970, Theorem 1**.

```lean
def CRGFIB.MilnorOrlik : Prop :=
∀ (m N : ℕ) (w : Fin m → ℕ) (g : MvPolynomial (Fin m) ℂ),
  2 ≤ m →
    (∀ (i : Fin m), 0 < w i) →
      MvPolynomial.IsWeightedHomogeneous w g N →
        (∀ (x : Fin m → ℂ), NCL.Dat.grad g x = 0 ↔ x = 0) → ↑(CRGFIB.milnorNumber g) = ∏ i : Fin m, (↑N / ↑(w i) - 1)
```

Uses: [`CRGFIB.milnorNumber`](#def-crgfib-milnornumber), [`NCL.Dat.grad`](VERIFY-DEFINITIONS.md#def-ncl-dat-grad).

### File `Library/MilnorTools/StSumZeroOfLt.lean`

<a id="def-n3lat-repmod"></a>
**`N3LAT.repMod`** (line 860). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def N3LAT.repMod : {N : Type} →
  [inst : Group N] →
    {M : Type} → [inst_1 : AddCommGroup M] → (N →* Module.End ℤ M) → _root_.Module (MonoidAlgebra ℤ N) M :=
fun {N : Type} [Group N] {M : Type} [AddCommGroup M] (ρ : N →* Module.End ℤ M) ↦
  Module.compHom M ((MonoidAlgebra.lift ℤ (Module.End ℤ M) N) ρ).toRingHom
```

<a id="def-n3lat-hh"></a>
**`N3LAT.Hh`** (line 1743). `H_k(Z; ℤ)`, the integral singular homology.

```lean
def N3LAT.Hh : ℕ → (Z : Type) → [TopologicalSpace Z] → Type :=
fun (k : ℕ) (Z : Type) [TopologicalSpace Z] ↦ ↑(HomologicalComplex.homology ((TauCeti.singularChains ℤ).obj ↧Z) k)
```

Uses: [`TauCeti.singularChains`](#def-tauceti-singularchains).

<a id="def-n3lat-instaddcommgrouphh"></a>
**`N3LAT.instAddCommGroupHh`** (line 1746). An instance: `AddCommGroup (N3LAT.Hh k Z)`.

```lean
@[instance_reducible] def N3LAT.instAddCommGroupHh : (k : ℕ) →
  (Z : Type) → [inst : TopologicalSpace Z] → AddCommGroup (N3LAT.Hh k Z) :=
fun (k : ℕ) (Z : Type) [TopologicalSpace Z] ↦
  { toZero := N3LAT.instAddCommGroupHh._aux_1 k Z, toAdd := N3LAT.instAddCommGroupHh._aux_3 k Z,
    add_assoc := N3LAT.instAddCommGroupHh._proof_5 k Z, zero_add := N3LAT.instAddCommGroupHh._proof_6 k Z,
    add_zero := N3LAT.instAddCommGroupHh._proof_7 k Z, toNSMul := N3LAT.instAddCommGroupHh._aux_8 k Z,
    nsmul_zero := N3LAT.instAddCommGroupHh._proof_10 k Z, nsmul_succ := N3LAT.instAddCommGroupHh._proof_11 k Z,
    toNeg := N3LAT.instAddCommGroupHh._aux_12 k Z, toSub := N3LAT.instAddCommGroupHh._aux_14 k Z,
    toZSMul := N3LAT.instAddCommGroupHh._aux_16 k Z, sub_eq_add_neg := N3LAT.instAddCommGroupHh._proof_18 k Z,
    zsmul_zero' := N3LAT.instAddCommGroupHh._proof_19 k Z, zsmul_succ' := N3LAT.instAddCommGroupHh._proof_20 k Z,
    zsmul_neg' := N3LAT.instAddCommGroupHh._proof_21 k Z, neg_add_cancel := N3LAT.instAddCommGroupHh._proof_22 k Z,
    add_comm := N3LAT.instAddCommGroupHh._proof_23 k Z }
```

Uses: [`N3LAT.Hh`](#def-n3lat-hh).

<a id="def-n3lat-hh-2"></a>
**`N3LAT.hh`** (line 1749). The map in homology of a continuous map.

```lean
def N3LAT.hh : (k : ℕ) →
  {Z Z' : Type} →
    [inst : TopologicalSpace Z] → [inst_1 : TopologicalSpace Z'] → C(Z, Z') → N3LAT.Hh k Z →+ N3LAT.Hh k Z' :=
fun (k : ℕ) {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] (f : C(Z, Z')) ↦
  (ContinuousMap.singularHomologyMap ℤ k f).toAddMonoidHom
```

Uses: [`N3LAT.instAddCommGroupHh`](#def-n3lat-instaddcommgrouphh), [`N3LAT.Hh`](#def-n3lat-hh), [`TauCeti.singularChains`](#def-tauceti-singularchains), [`ContinuousMap.singularHomologyMap`](#def-continuousmap-singularhomologymap).

<a id="def-n3lat-hrept"></a>
**`N3LAT.hrepT`** (line 1812). The action of `N` on homology, twisted by a sign character.

```lean
def N3LAT.hrepT : {N : Type} →
  [inst : Group N] →
    (N →* ℤˣ) →
      (k : ℕ) →
        (Z : Type) →
          [inst_1 : TopologicalSpace Z] →
            [inst_2 : MulAction N Z] → [ContinuousConstSMul N Z] → N →* Module.End ℤ (N3LAT.Hh k Z) :=
fun {N : Type} [Group N] (χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] [MulAction N Z]
    [ContinuousConstSMul N Z] ↦
  {
    toFun := fun (g : N) ↦
      ↑(χ g) •
        (N3LAT.hh k { toFun := fun (z : Z) ↦ g • z, continuous_toFun := N3LAT.hrepT._proof_1 Z g }).toIntLinearMap,
    map_one' := N3LAT.hrepT._proof_3 χ k Z, map_mul' := N3LAT.hrepT._proof_5 χ k Z }
```

Uses: [`N3LAT.instAddCommGroupHh`](#def-n3lat-instaddcommgrouphh), [`N3LAT.hh`](#def-n3lat-hh-2), [`N3LAT.Hh`](#def-n3lat-hh).

<a id="def-n3lat-ktw"></a>
**`N3LAT.KTw`** (line 1828). The source file has no comment on this definition; its meaning is the text below.

```lean
def N3LAT.KTw : {N : Type} → [inst : Group N] → (N →* ℤˣ) → ℕ → (Z : Type) → [TopologicalSpace Z] → Type :=
fun {N : Type} [Group N] (_χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] ↦ N3LAT.Hh k Z
```

Uses: [`N3LAT.Hh`](#def-n3lat-hh).

<a id="def-n3lat-instaddcommgroupktw"></a>
**`N3LAT.instAddCommGroupKTw`** (line 1830). An instance: `AddCommGroup (N3LAT.KTw χ k Z)`.

```lean
@[instance_reducible] def N3LAT.instAddCommGroupKTw : {N : Type} →
  [inst : Group N] →
    (χ : N →* ℤˣ) → (k : ℕ) → (Z : Type) → [inst_1 : TopologicalSpace Z] → AddCommGroup (N3LAT.KTw χ k Z) :=
fun {N : Type} [Group N] (χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] ↦
  { toZero := N3LAT.instAddCommGroupKTw._aux_1 χ k Z, toAdd := N3LAT.instAddCommGroupKTw._aux_3 χ k Z,
    add_assoc := N3LAT.instAddCommGroupKTw._proof_5 χ k Z, zero_add := N3LAT.instAddCommGroupKTw._proof_6 χ k Z,
    add_zero := N3LAT.instAddCommGroupKTw._proof_7 χ k Z, toNSMul := N3LAT.instAddCommGroupKTw._aux_8 χ k Z,
    nsmul_zero := N3LAT.instAddCommGroupKTw._proof_10 χ k Z, nsmul_succ := N3LAT.instAddCommGroupKTw._proof_11 χ k Z,
    toNeg := N3LAT.instAddCommGroupKTw._aux_12 χ k Z, toSub := N3LAT.instAddCommGroupKTw._aux_14 χ k Z,
    toZSMul := N3LAT.instAddCommGroupKTw._aux_16 χ k Z, sub_eq_add_neg := N3LAT.instAddCommGroupKTw._proof_18 χ k Z,
    zsmul_zero' := N3LAT.instAddCommGroupKTw._proof_19 χ k Z, zsmul_succ' := N3LAT.instAddCommGroupKTw._proof_20 χ k Z,
    zsmul_neg' := N3LAT.instAddCommGroupKTw._proof_21 χ k Z,
    neg_add_cancel := N3LAT.instAddCommGroupKTw._proof_22 χ k Z, add_comm := N3LAT.instAddCommGroupKTw._proof_23 χ k Z }
```

Uses: [`N3LAT.KTw`](#def-n3lat-ktw).

<a id="def-n3lat-instmodulemonoidalgebraintktwofcontinuousconstsmul"></a>
**`N3LAT.instModuleMonoidAlgebraIntKTwOfContinuousConstSMul`** (line 1832). An instance: `_root_.Module (MonoidAlgebra ℤ N) (N3LAT.KTw χ k Z)`.

```lean
@[instance_reducible] def N3LAT.instModuleMonoidAlgebraIntKTwOfContinuousConstSMul : {N : Type} →
  [inst : Group N] →
    (χ : N →* ℤˣ) →
      (k : ℕ) →
        (Z : Type) →
          [inst_1 : TopologicalSpace Z] →
            [inst_2 : MulAction N Z] →
              [ContinuousConstSMul N Z] → _root_.Module (MonoidAlgebra ℤ N) (N3LAT.KTw χ k Z) :=
fun {N : Type} [Group N] (χ : N →* ℤˣ) (k : ℕ) (Z : Type) [TopologicalSpace Z] [MulAction N Z]
    [ContinuousConstSMul N Z] ↦
  N3LAT.repMod (N3LAT.hrepT χ k Z)
```

Uses: [`N3LAT.hrepT`](#def-n3lat-hrept), [`N3LAT.instAddCommGroupKTw`](#def-n3lat-instaddcommgroupktw), [`N3LAT.repMod`](#def-n3lat-repmod), [`N3LAT.KTw`](#def-n3lat-ktw).

<a id="def-n3lat-ncw"></a>
**`N3LAT.NCW`** (line 1959). **`N`-CW structure** on a CW complex `X` with an action of the discrete group `N`: `N` acts on the set of cells of each dimension, and the characteristic map of `g • e` is `g` after the characteristic map of `e` on the closed ball.

```lean
structure N3LAT.NCW (N X : Type) [Group N] [TopologicalSpace X] [MulAction N X] [Topology.CWComplex Set.univ] : Type
number of parameters: 6
fields:
  N3LAT.NCW.act : (n : ℕ) → MulAction N (Topology.RelCWComplex.cell Set.univ n)
  N3LAT.NCW.map_act : ∀ (n : ℕ) (g : N) (e : Topology.RelCWComplex.cell Set.univ n),
      ∀ y ∈ Metric.closedBall 0 1,
        ↑(Topology.RelCWComplex.map n (SMul.smul g e)) y = g • ↑(Topology.RelCWComplex.map n e) y
constructor:
  N3LAT.NCW.mk {N X : Type} [Group N] [TopologicalSpace X] [MulAction N X] [Topology.CWComplex Set.univ]
    (act : (n : ℕ) → MulAction N (Topology.RelCWComplex.cell Set.univ n))
    (map_act :
      ∀ (n : ℕ) (g : N) (e : Topology.RelCWComplex.cell Set.univ n),
        ∀ y ∈ Metric.closedBall 0 1,
          ↑(Topology.RelCWComplex.map n (SMul.smul g e)) y = g • ↑(Topology.RelCWComplex.map n e) y) :
    N3LAT.NCW N X
```

### File `Library/MilnorTools/StokTransfer.lean`

<a id="def-fr1g3-dm"></a>
**`Fr1G3.dm`** (line 143). The complex dimension of the fixed space `E^H`.

```lean
@[reducible] def Fr1G3.dm : (E : Type) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] →
      {G : Type} → [inst_2 : Group G] → [inst_3 : DistribMulAction G E] → [N3RATL.UA G E] → Subgroup G → ℕ :=
fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) ↦
  Module.finrank ℂ ↥(N3RATL.EH E H)
```

Uses: [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua).

<a id="def-fr1g3-closed"></a>
**`Fr1G3.Closed`** (line 146). `H` is the pointwise stabilizer of its fixed space: each larger subgroup has a smaller fixed space.

```lean
def Fr1G3.Closed : (E : Type) →
  [inst : NormedAddCommGroup E] →
    [inst_1 : InnerProductSpace ℂ E] →
      {G : Type} → [inst_2 : Group G] → [inst_3 : DistribMulAction G E] → [N3RATL.UA G E] → Subgroup G → Prop :=
fun (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] {G : Type} [Group G] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) ↦
  ∀ (J : Subgroup G), H < J → Fr1G3.dm E J < Fr1G3.dm E H
```

Uses: [`Fr1G3.dm`](#def-fr1g3-dm), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua).

<a id="def-fr1g3-hp"></a>
**`Fr1G3.Hp`** (line 1180). The pairs `(k, w)` of the elements of `H`.

```lean
def Fr1G3.Hp : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → {χ : F16.Bicolouring cs} → {m : ℕ} → Subgroup (Fr1G3.GD χ m) → Set (ℕ × W) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
    (H : Subgroup (Fr1G3.GD χ m)) ↦
  Fr1G3.pr '' ↑H
```

Uses: [`Fr1G3.pr`](VERIFY.md#def-fr1g3-pr), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd).

<a id="def-fr1g3-keepl"></a>
**`Fr1G3.KeepL`** (line 1301). `g` maps the line of `x` to itself.

```lean
def Fr1G3.KeepL : {G : Type} →
  [inst : Group G] →
    {E : Type} → [inst_1 : NormedAddCommGroup E] → [InnerProductSpace ℂ E] → [DistribMulAction G E] → G → E → Prop :=
fun {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E] (g : G)
    (x : E) ↦
  ∃ (c : ℂ), g • x = c • x
```

<a id="def-fr1g3-scalaron"></a>
**`Fr1G3.ScalarOn`** (line 1304). `g` acts on the fixed space of `H` as a scalar.

```lean
def Fr1G3.ScalarOn : {G : Type} →
  [inst : Group G] →
    {E : Type} →
      [inst_1 : NormedAddCommGroup E] →
        [inst_2 : InnerProductSpace ℂ E] → [inst_3 : DistribMulAction G E] → [N3RATL.UA G E] → Subgroup G → G → Prop :=
fun {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [DistribMulAction G E]
    [N3RATL.UA G E] (H : Subgroup G) (g : G) ↦
  ∃ (c : ℂ), ∀ y ∈ N3RATL.EH E H, g • y = c • y
```

Uses: [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua).

<a id="def-fr1g3-xc"></a>
**`Fr1G3.Xc`** (line 1325). The space `|CPF^(m)(W)|` with the cells of the barycentric subdivision.

```lean
@[reducible] def Fr1G3.Xc : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      [inst_2 : Finite W] →
        {M : CoxeterMatrix B} →
          {cs : CoxeterSystem M W} →
            {χ : F16.Bicolouring cs} → {m : ℕ} → (Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) → Type :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)) ↦
  (N3REC.ChC (Fr1G3.KA A)).Realization
```

Uses: [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`AbstractSimplicialComplex.Realization`](#def-abstractsimplicialcomplex-realization), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx).

<a id="def-fr1g3-fs"></a>
**`Fr1G3.FS`** (line 1328). The fixed space of `H ≤ W × μ_D` in `V_ℂ`.

```lean
@[reducible] def Fr1G3.FS : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          {χ : F16.Bicolouring cs} → {m : ℕ} → Subgroup (Fr1G3.GD χ m) → Submodule ℂ (ROTHOM.VC B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
    (H : Subgroup (Fr1G3.GD χ m)) ↦
  ROTLEV.EM cs χ m ∅ (Fr1G3.Hp H)
```

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.Hp`](#def-fr1g3-hp), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`ROTLEV.EM`](#def-rotlev-em), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd).

<a id="def-fr1g3-ds"></a>
**`Fr1G3.ds`** (line 1331). Its complex dimension.

```lean
@[reducible] def Fr1G3.ds : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → {χ : F16.Bicolouring cs} → {m : ℕ} → Subgroup (Fr1G3.GD χ m) → ℕ :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ}
    (H : Subgroup (Fr1G3.GD χ m)) ↦
  Module.finrank ℂ ↥(Fr1G3.FS H)
```

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`Fr1G3.FS`](#def-fr1g3-fs).

### File `Library/MilnorTools/TendsIff.lean`

<a id="def-vrot-islocc"></a>
**`VROT.IsLocC`** (line 61). `P` is a local form at `z` with a COMPLEX factor `τ`: the fields of `VEDGE.IsLoc` with `τ ≠ 0` in the place of `0 < t`.

```lean
structure VROT.IsLocC {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (K : Set B) (z : B → ℂ) (τ : ℂ) (P : (B → ℂ) → ↑K → ℂ) :
  Prop
number of parameters: 14
fields:
  VROT.IsLocC.ne : τ ≠ 0
  VROT.IsLocC.an : AnalyticAt ℂ P z
  VROT.IsLocC.zero : P z = 0
  VROT.IsLocC.der : HasFDerivAt P (τ • CXV.prL cs K) z
  VROT.IsLocC.mir : ∀ᶠ (x : B → ℂ) in nhds z,
      ∀ b ∈ CLSOL.RR (FUSSLINK.pcs cs K),
        (CLFOLDOPP.pr (F13.restrictMatrix M K) b) (P x) = 0 ↔ (CLFOLDOPP.pr M (FUSSLINK.em K b)) x = 0
  VROT.IsLocC.sol : ∀ᶠ (x : B → ℂ) in nhds z,
      (∀ b ∈ CLSOL.RR cs, (CLFOLDOPP.pr M b) x ≠ 0) →
        ∀ (f : (↑K → ℂ) → ℂ),
          SOLM.IsSolm (FUSSLINK.pcs cs K) (FUSSLINK.pchi χ K) m f (P x) →
            SOLM.IsSolm cs χ m (fun (y : B → ℂ) ↦ f (P y)) x
  VROT.IsLocC.eqv : ∀ (g : (B → ℂ) →L[ℂ] B → ℂ) (g' : (↑K → ℂ) →L[ℂ] ↑K → ℂ) (σ : CXV.Ix cs m → CXV.Ix cs m),
      LF.Eqv (CXV.aF cs m) (CXV.vF cs m) (NFORM.incL K) (CXV.prL cs K) z g g' σ →
        ∀ᶠ (x : B → ℂ) in nhds z, P (g x) = g' (P x)
constructor:
  VROT.IsLocC.mk {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {K : Set B} {z : B → ℂ} {τ : ℂ} {P : (B → ℂ) → ↑K → ℂ}
    (ne : τ ≠ 0) (an : AnalyticAt ℂ P z) (zero : P z = 0) (der : HasFDerivAt P (τ • CXV.prL cs K) z)
    (mir :
      ∀ᶠ (x : B → ℂ) in nhds z,
        ∀ b ∈ CLSOL.RR (FUSSLINK.pcs cs K),
          (CLFOLDOPP.pr (F13.restrictMatrix M K) b) (P x) = 0 ↔ (CLFOLDOPP.pr M (FUSSLINK.em K b)) x = 0)
    (sol :
      ∀ᶠ (x : B → ℂ) in nhds z,
        (∀ b ∈ CLSOL.RR cs, (CLFOLDOPP.pr M b) x ≠ 0) →
          ∀ (f : (↑K → ℂ) → ℂ),
            SOLM.IsSolm (FUSSLINK.pcs cs K) (FUSSLINK.pchi χ K) m f (P x) →
              SOLM.IsSolm cs χ m (fun (y : B → ℂ) ↦ f (P y)) x)
    (eqv :
      ∀ (g : (B → ℂ) →L[ℂ] B → ℂ) (g' : (↑K → ℂ) →L[ℂ] ↑K → ℂ) (σ : CXV.Ix cs m → CXV.Ix cs m),
        LF.Eqv (CXV.aF cs m) (CXV.vF cs m) (NFORM.incL K) (CXV.prL cs K) z g g' σ →
          ∀ᶠ (x : B → ℂ) in nhds z, P (g x) = g' (P x)) :
    VROT.IsLocC cs χ m K z τ P
```

Uses: [`LF.Eqv`](#def-lf-eqv), [`CLSOL.RR`](#def-clsol-rr), [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`CXV.Ix`](#def-cxv-ix), [`NFORM.incL`](VERIFY-DEFINITIONS.md#def-nform-incl), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`CXV.vF`](#def-cxv-vf), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSLINK.em`](#def-fusslink-em), [`CXV.aF`](#def-cxv-af), [`CXV.prL`](#def-cxv-prl).

### File `Library/MilnorTools/TorusMapMemPiSphere.lean`

<a id="def-clsol-nomirror"></a>
**`CLSOL.NoMirror`** (line 31). `U` has no mirror points: no form of a positive root vanishes at a point of `U`.

```lean
def CLSOL.NoMirror : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Set (B → ℂ) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (U : Set (B → ℂ)) ↦
  ∀ z ∈ U, ∀ (u : VIII10A.Lbl cs), F16.IsNonneg ↑u → (CLFOLDOPP.pr M ↑u) z ≠ 0
```

Uses: [`F16.aPos`](VERIFY.md#def-f16-apos), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`VIII10A.Lbl`](VERIFY.md#def-viii10a-lbl), [`F16.IsNonneg`](VERIFY.md#def-f16-isnonneg).

<a id="def-clsol-rr"></a>
**`CLSOL.RR`** (line 612). The finite set of the roots.

```lean
def CLSOL.RR : {B W : Type} →
  [Fintype B] → [inst : Group W] → [Finite W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Finset (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) ↦
  (F73.RootApi.roots_finite cs).toFinset
```

Uses: [`F16.roots`](VERIFY.md#def-f16-roots).

### File `Library/MilnorTools/TurnUniq.lean`

<a id="def-hrealm-isturnm"></a>
**`HREALM.IsTurnm`** (line 42). `g` is the half turn of `f` through `D_j^±`: the function `f` on the tube `C + iV` has the continuation `F` through `D_j^±` to the tube `s_j(C + iV)`, and `g(z) = F(s_j z)`.

```lean
def HREALM.IsTurnm : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → ℝ → B → ((B → ℂ) → ℂ) → ((B → ℂ) → ℂ) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) (s : ℝ) (j : B) (f g : (B → ℂ) → ℂ) ↦
  ∃ (F : (B → ℂ) → ℂ),
    (∀ z ∈ CLHREAL.Dj cs s j, SOLM.IsSolm cs χ m F z) ∧
      (∀ z ∈ OBEDGE.tube M, z ∈ CLHREAL.Dj cs s j → F z = f z) ∧
        ∀ z ∈ OBEDGE.tube M, CLHREAL.wa cs (cs.simple j) z ∈ CLHREAL.Dj cs s j → g z = F (CLHREAL.wa cs (cs.simple j) z)
```

Uses: [`SOLM.IsSolm`](VERIFY.md#def-solm-issolm), [`CLHREAL.wa`](#def-clhreal-wa), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLHREAL.Dj`](#def-clhreal-dj), [`OBEDGE.tube`](VERIFY.md#def-obedge-tube).

### File `Library/MilnorTools/VecAgree.lean`

<a id="def-fiveflips-rem"></a>
**`FIVEFLIPS.Rem`** (line 49). `N = C - b`: the lifts of `C` that are not lifts of the `m`-label of `b`.

```lean
def FIVEFLIPS.Rem : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → ℤ × B → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (C : Set (ℤ × B)) (b : ℤ × B) ↦
  {x : ℤ × B | x ∈ C ∧ ¬VIII11M.SL χ st m b x}
```

Uses: [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-fiveflips-add"></a>
**`FIVEFLIPS.Add`** (line 52). `N + q`: the lifts in `N` and the lifts of the `m`-label of `q`.

```lean
def FIVEFLIPS.Add : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set (ℤ × B) → ℤ × B → Set (ℤ × B) :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (q : ℤ × B) ↦
  N ∪ {x : ℤ × B | VIII11M.SL χ st m q x}
```

Uses: [`VIII11M.SL`](VERIFY.md#def-viii11m-sl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-fiveflips-isnext"></a>
**`FIVEFLIPS.IsNext`** (line 55). The source file has no comment on this definition; its meaning is the text below.

```lean
structure FIVEFLIPS.IsNext {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
  (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (N : Set (ℤ × B)) (b b₁ : ℤ × B) (c : ℝ) (g : ℤ × B →₀ ℝ) : Prop
number of parameters: 14
fields:
  FIVEFLIPS.IsNext.cpl : VIII11C.Cpl χ (VIII11J.om M) st m N b
  FIVEFLIPS.IsNext.cpl₁ : VIII11C.Cpl χ (VIII11J.om M) st m N b₁
  FIVEFLIPS.IsNext.lo : b.1 + 2 ≤ b₁.1
  FIVEFLIPS.IsNext.hi : b₁.1 ≤ b.1 + ↑χ.order
  FIVEFLIPS.IsNext.pos : 0 < c
  FIVEFLIPS.IsNext.sup : ∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1
  FIVEFLIPS.IsNext.rel : c • FUSSPL.dv χ b₁ = -FUSSPL.dv χ b + g.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e
  FIVEFLIPS.IsNext.brk : VIII11M.bk χ b b₁ = -1 / c
constructor:
  FIVEFLIPS.IsNext.mk {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ} {N : Set (ℤ × B)} {b b₁ : ℤ × B} {c : ℝ} {g : ℤ × B →₀ ℝ}
    (cpl : VIII11C.Cpl χ (VIII11J.om M) st m N b) (cpl₁ : VIII11C.Cpl χ (VIII11J.om M) st m N b₁) (lo : b.1 + 2 ≤ b₁.1)
    (hi : b₁.1 ≤ b.1 + ↑χ.order) (pos : 0 < c) (sup : ∀ e ∈ g.support, e ∈ N ∧ b.1 < e.1 ∧ e.1 < b₁.1)
    (rel : c • FUSSPL.dv χ b₁ = -FUSSPL.dv χ b + g.sum fun (e : ℤ × B) (r : ℝ) ↦ r • FUSSPL.dv χ e)
    (brk : VIII11M.bk χ b b₁ = -1 / c) : FIVEFLIPS.IsNext χ st m N b b₁ c g
```

Uses: [`FUSSPL.dv`](VERIFY.md#def-fusspl-dv), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk), [`VIII11C.Cpl`](VERIFY-DEFINITIONS.md#def-viii11c-cpl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11J.om`](VERIFY-DEFINITIONS.md#def-viii11j-om), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `Library/MilnorTools/WaRmFix.lean`

<a id="def-flatcharts-isrf"></a>
**`FLATCHARTS.IsRf`** (line 196). `w` is a reflection of `W`: a conjugate of a simple reflection.

```lean
def FLATCHARTS.IsRf : {B W : Type} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → W → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) ↦
  ∃ (u : W) (i : B), w = u * cs.simple i * u⁻¹
```

<a id="def-flatcharts-onmir"></a>
**`FLATCHARTS.OnMir`** (line 552). `z` is on a mirror: a reflection of `W` (a conjugate of a simple reflection) fixes `z`; `W` acts on both parts of `V × V`.

```lean
def FLATCHARTS.OnMir : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → (B →₀ ℝ) × (B →₀ ℝ) → Prop :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (z : (B →₀ ℝ) × (B →₀ ℝ)) ↦
  ∃ (w : W),
    FLATCHARTS.IsRf cs w ∧
      ((F16.CoxeterSystem.geometricRepresentation cs) w) z.1 = z.1 ∧
        ((F16.CoxeterSystem.geometricRepresentation cs) w) z.2 = z.2
```

Uses: [`FLATCHARTS.IsRf`](#def-flatcharts-isrf), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation).

### File `Library/ParkingComplex/Step13/Basic.lean`

<a id="def-f13-parabolic"></a>
**`F13.parabolic`** (line 88). The standard parabolic subgroup `W_J` of a Coxeter system: the subgroup generated by the simple reflections `s_j`, `j ∈ J`.

```lean
def F13.parabolic.{u_1, u_2} : {B : Type u_1} →
  {W : Type u_2} → [inst : Group W] → {M : CoxeterMatrix B} → CoxeterSystem M W → Set B → Subgroup W :=
fun {B : Type u_1} {W : Type u_2} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (J : Set B) ↦
  Subgroup.closure (cs.simple '' J)
```

<a id="def-f13-restrictmatrix"></a>
**`F13.restrictMatrix`** (line 136). The Coxeter matrix `M|_K` on the subtype `K`: the labels `M i j`, `i, j ∈ K`, unchanged.

```lean
def F13.restrictMatrix.{u_1} : {B : Type u_1} → CoxeterMatrix B → (K : Set B) → CoxeterMatrix ↑K :=
fun {B : Type u_1} (M : CoxeterMatrix B) (K : Set B) ↦
  { M := M.M.submatrix Subtype.val Subtype.val, isSymm := F13.restrictMatrix._proof_1 M K,
    diagonal := F13.restrictMatrix._proof_2 M K, off_diagonal := F13.restrictMatrix._proof_3 M K }
```

### File `Library/ParkingComplex/Step59/OppAux.lean`

<a id="def-f59-oppaux-compcs"></a>
**`F59.OppAux.compCs`** (line 148). The source file has no comment on this definition; its meaning is the text below.

```lean
def F59.OppAux.compCs : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [Finite W] →
        (cs : CoxeterSystem M W) → (K : Set B) → CoxeterSystem (F13.restrictMatrix M K) ↥(F13.parabolic cs K) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W) (K : Set B) ↦
  Classical.choose (F13.parabolicCoxeter_fact cs K)
```

Uses: [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix).

<a id="def-f59-oppaux-compchi"></a>
**`F59.OppAux.compChi`** (line 156). The source file has no comment on this definition; its meaning is the text below.

```lean
def F59.OppAux.compChi : {B W : Type} →
  [inst : Group W] →
    {M : CoxeterMatrix B} →
      [inst_1 : Finite W] →
        (cs : CoxeterSystem M W) → F16.Bicolouring cs → (K : Set B) → F16.Bicolouring (F59.OppAux.compCs cs K) :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs)
    (K : Set B) ↦
  { colour := fun (k : ↑K) ↦ χ.colour ↑k, comm := F59.OppAux.compChi._proof_1 cs χ K }
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`F59.OppAux.compCs`](#def-f59-oppaux-compcs).

### File `Library/ParkingComplex/Tool190/Main.lean`

<a id="def-hxt190-gt"></a>
**`HXT190.gT`** (line 76). (`g_t`, `t ∈ ℤ`): `g_(2m+1) = c^m`, `g_(2m+2) = c^m t-` (`c = t- t+ = χ.prod true * χ.prod false`, `t- = c_b = χ.prod true`, `t+ = c_w = χ.prod false`): `g_1 = 1`, `g_2 = t-`, `g_0 = t+`, `g_(t+1) = g_t τ_t` (`gT_succ`), `g_(t+2) = c g_t` (`gT_add_two`), and on `ℕ` it is `gLev` (`gT_natCast`).

```lean
def HXT190.gT : {B W : Type} →
  [inst : Group W] → {M : CoxeterMatrix B} → [Fintype B] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℤ → W :=
fun {B W : Type} [Group W] {M : CoxeterMatrix B} [Fintype B] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (t : ℤ) ↦
  (χ.prod true * χ.prod false) ^ ((t - 1) / 2) * if t % 2 = 0 then χ.prod true else 1
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.prod`](VERIFY.md#def-f16-bicolouring-prod).

### File `Library/ThirdParty/AlgebraicTopology/SimplicialComplex/Basic.lean`

<a id="def-tauceti-setlike-face"></a>
**`TauCeti.SetLike.Face`** (line 18). A face of a set-like collection of finite sets, bundled with its membership proof.

```lean
@[reducible] def TauCeti.SetLike.Face.{u_1, u_2} : {ι : Type u_1} →
  {S : Type u_2} → [SetLike S (Finset ι)] → S → Type (max 0 u_1) :=
fun {ι : Type u_1} {S : Type u_2} [SetLike S (Finset ι)] (K : S) ↦ ↥K
```

### File `Library/ThirdParty/AlgebraicTopology/SimplicialComplex/Maps.lean`

<a id="def-preabstractsimplicialcomplex-simplicialmap"></a>
**`PreAbstractSimplicialComplex.SimplicialMap`** (line 28). A simplicial map between pre-abstract simplicial complexes is a map of their ambient vertex types which sends faces to faces.

```lean
structure PreAbstractSimplicialComplex.SimplicialMap.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β]
  (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) : Type (max u_1 u_2)
number of parameters: 5
fields:
  PreAbstractSimplicialComplex.SimplicialMap.toFun : α → β
  PreAbstractSimplicialComplex.SimplicialMap.map_face' : ∀ ⦃σ : Finset α⦄, σ ∈ K → Finset.image self.toFun σ ∈ L
constructor:
  PreAbstractSimplicialComplex.SimplicialMap.mk.{u_1, u_2} {α : Type u_1} {β : Type u_2} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β} (toFun : α → β)
    (map_face' : ∀ ⦃σ : Finset α⦄, σ ∈ K → Finset.image toFun σ ∈ L) : K.SimplicialMap L
```

<a id="def-preabstractsimplicialcomplex-simplicialmap-instfunlike"></a>
**`PreAbstractSimplicialComplex.SimplicialMap.instFunLike`** (line 40). An instance: `FunLike (K.SimplicialMap L) α β`.

```lean
@[instance_reducible] def PreAbstractSimplicialComplex.SimplicialMap.instFunLike.{u_1, u_2} : {α : Type u_1} →
  {β : Type u_2} →
    [inst : DecidableEq β] →
      {K : PreAbstractSimplicialComplex α} → {L : PreAbstractSimplicialComplex β} → FunLike (K.SimplicialMap L) α β :=
fun {α : Type u_1} {β : Type u_2} [DecidableEq β] {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} ↦
  { coe := PreAbstractSimplicialComplex.SimplicialMap.toFun,
    coe_injective := fun (f g : K.SimplicialMap L) (h : f.toFun = g.toFun) ↦
      PreAbstractSimplicialComplex.SimplicialMap.instFunLike._proof_2 f g h }
```

Uses: [`PreAbstractSimplicialComplex.SimplicialMap`](#def-preabstractsimplicialcomplex-simplicialmap).

### File `Library/ThirdParty/AlgebraicTopology/SimplicialComplex/Realization/Basic.lean`

<a id="def-abstractsimplicialcomplex-standardgeometriccomplex"></a>
**`AbstractSimplicialComplex.standardGeometricComplex`** (line 31). The standard geometric simplicial complex associated to an abstract simplicial complex.

```lean
def AbstractSimplicialComplex.standardGeometricComplex.{u_1} : {ι : Type u_1} →
  AbstractSimplicialComplex ι → Geometry.SimplicialComplex ℝ (ι →₀ ℝ) :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) ↦
  Geometry.SimplicialComplex.onFinsupp K.toPreAbstractSimplicialComplex
```

<a id="def-abstractsimplicialcomplex-realization"></a>
**`AbstractSimplicialComplex.Realization`** (line 38). The carrier of the geometric realization (polyhedron) of an abstract simplicial complex.

```lean
@[reducible] def AbstractSimplicialComplex.Realization.{u_1} : {ι : Type u_1} →
  AbstractSimplicialComplex ι → Type u_1 :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) ↦ ↑K.standardGeometricComplex.space
```

Uses: [`AbstractSimplicialComplex.standardGeometricComplex`](#def-abstractsimplicialcomplex-standardgeometriccomplex).

<a id="def-abstractsimplicialcomplex-standardsimplex"></a>
**`AbstractSimplicialComplex.StandardSimplex`** (line 42). The closed simplex spanned by a finite vertex set, in standard barycentric coordinates.

```lean
@[reducible] def AbstractSimplicialComplex.StandardSimplex.{u_1} : {ι : Type u_1} → Finset ι → Type u_1 :=
fun {ι : Type u_1} (σ : Finset ι) ↦ ↑((convexHull ℝ) ↑(Finset.image (fun (v : ι) ↦ fun₀ | v => 1) σ))
```

<a id="def-abstractsimplicialcomplex-insttopologicalspacestandardsimplex"></a>
**`AbstractSimplicialComplex.instTopologicalSpaceStandardSimplex`** (line 69). The topology induced by the coordinatewise topology on `ι → ℝ`.

```lean
@[instance_reducible] def AbstractSimplicialComplex.instTopologicalSpaceStandardSimplex.{u_1} : {ι : Type u_1} →
  (σ : Finset ι) → TopologicalSpace (AbstractSimplicialComplex.StandardSimplex σ) :=
fun {ι : Type u_1} (σ : Finset ι) ↦
  TopologicalSpace.induced (fun (x : AbstractSimplicialComplex.StandardSimplex σ) ↦ ⇑↑x) inferInstance
```

Uses: [`AbstractSimplicialComplex.StandardSimplex`](#def-abstractsimplicialcomplex-standardsimplex).

<a id="def-abstractsimplicialcomplex-faceinclusion"></a>
**`AbstractSimplicialComplex.faceInclusion`** (line 110). Include the realization of a face into the whole polyhedron.

```lean
def AbstractSimplicialComplex.faceInclusion.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) →
    (σ : TauCeti.SetLike.Face K) → AbstractSimplicialComplex.StandardSimplex ↑σ → K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (σ : TauCeti.SetLike.Face K) ↦
  Set.inclusion (AbstractSimplicialComplex.faceInclusion._proof_1✝ K σ)
```

Uses: [`AbstractSimplicialComplex.Realization`](#def-abstractsimplicialcomplex-realization), [`TauCeti.SetLike.Face`](#def-tauceti-setlike-face), [`AbstractSimplicialComplex.standardGeometricComplex`](#def-abstractsimplicialcomplex-standardgeometriccomplex), [`AbstractSimplicialComplex.StandardSimplex`](#def-abstractsimplicialcomplex-standardsimplex).

<a id="def-abstractsimplicialcomplex-insttopologicalspacerealization"></a>
**`AbstractSimplicialComplex.instTopologicalSpaceRealization`** (line 125). The weak topology on a realization, final with respect to all face inclusions.

```lean
@[instance_reducible] def AbstractSimplicialComplex.instTopologicalSpaceRealization.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → TopologicalSpace K.Realization :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) ↦
  ⨆ (σ : TauCeti.SetLike.Face K), TopologicalSpace.coinduced (K.faceInclusion σ) inferInstance
```

Uses: [`AbstractSimplicialComplex.Realization`](#def-abstractsimplicialcomplex-realization), [`AbstractSimplicialComplex.instTopologicalSpaceStandardSimplex`](#def-abstractsimplicialcomplex-insttopologicalspacestandardsimplex), [`AbstractSimplicialComplex.faceInclusion`](#def-abstractsimplicialcomplex-faceinclusion), [`TauCeti.SetLike.Face`](#def-tauceti-setlike-face), [`AbstractSimplicialComplex.StandardSimplex`](#def-abstractsimplicialcomplex-standardsimplex).

<a id="def-abstractsimplicialcomplex-carrier"></a>
**`AbstractSimplicialComplex.carrier`** (line 327). The minimal abstract face carrying a point of the realization.

```lean
def AbstractSimplicialComplex.carrier.{u_1} : {ι : Type u_1} →
  (K : AbstractSimplicialComplex ι) → K.Realization → TauCeti.SetLike.Face K :=
fun {ι : Type u_1} (K : AbstractSimplicialComplex ι) (x : K.Realization) ↦
  ⟨(↑x).support, AbstractSimplicialComplex.support_mem K x⟩
```

Uses: [`AbstractSimplicialComplex.Realization`](#def-abstractsimplicialcomplex-realization), [`TauCeti.SetLike.Face`](#def-tauceti-setlike-face), [`AbstractSimplicialComplex.standardGeometricComplex`](#def-abstractsimplicialcomplex-standardgeometriccomplex).

### File `Library/ThirdParty/AlgebraicTopology/SimplicialComplex/Realization/Map.lean`

<a id="def-abstractsimplicialcomplex-standardsimplex-map"></a>
**`AbstractSimplicialComplex.StandardSimplex.map`** (line 25). Push barycentric coordinates forward along a vertex map, adding weights when vertices are identified.

```lean
def AbstractSimplicialComplex.StandardSimplex.map.{u_1, u_2} : {α : Type u_1} →
  {β : Type u_2} →
    [inst : DecidableEq β] →
      {σ : Finset α} →
        AbstractSimplicialComplex.StandardSimplex σ →
          (f : α → β) → AbstractSimplicialComplex.StandardSimplex (Finset.image f σ) :=
fun {α : Type u_1} {β : Type u_2} [DecidableEq β] {σ : Finset α} (x : AbstractSimplicialComplex.StandardSimplex σ)
    (f : α → β) ↦
  ⟨Finsupp.mapDomain f ↑x, AbstractSimplicialComplex.StandardSimplex.map._proof_1✝ x f⟩
```

Uses: [`AbstractSimplicialComplex.StandardSimplex`](#def-abstractsimplicialcomplex-standardsimplex).

<a id="def-preabstractsimplicialcomplex-simplicialmap-realizationmap"></a>
**`PreAbstractSimplicialComplex.SimplicialMap.realizationMap`** (line 112). The continuous map of weak realizations induced by a simplicial map, affine on each face.

```lean
def PreAbstractSimplicialComplex.SimplicialMap.realizationMap.{u_1, u_2} : {α : Type u_1} →
  {β : Type u_2} →
    [inst : DecidableEq β] →
      {K : AbstractSimplicialComplex α} →
        {L : AbstractSimplicialComplex β} →
          K.SimplicialMap L.toPreAbstractSimplicialComplex → C(K.Realization, L.Realization) :=
fun {α : Type u_1} {β : Type u_2} [DecidableEq β] {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (f : K.SimplicialMap L.toPreAbstractSimplicialComplex) ↦
  {
    toFun := fun (x : K.Realization) ↦
      L.faceInclusion
        ⟨Finset.image ⇑f ↑(K.carrier x), PreAbstractSimplicialComplex.SimplicialMap.realizationMap._proof_1✝ f x⟩
        (AbstractSimplicialComplex.StandardSimplex.map ⟨↑x, AbstractSimplicialComplex.mem_convexHull_carrier K x⟩ ⇑f),
    continuous_toFun := PreAbstractSimplicialComplex.SimplicialMap.realizationMap._proof_2✝ f }
```

Uses: [`AbstractSimplicialComplex.StandardSimplex.map`](#def-abstractsimplicialcomplex-standardsimplex-map), [`AbstractSimplicialComplex.Realization`](#def-abstractsimplicialcomplex-realization), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`AbstractSimplicialComplex.faceInclusion`](#def-abstractsimplicialcomplex-faceinclusion), [`AbstractSimplicialComplex.standardGeometricComplex`](#def-abstractsimplicialcomplex-standardgeometriccomplex), [`PreAbstractSimplicialComplex.SimplicialMap`](#def-preabstractsimplicialcomplex-simplicialmap), [`PreAbstractSimplicialComplex.SimplicialMap.instFunLike`](#def-preabstractsimplicialcomplex-simplicialmap-instfunlike), [`AbstractSimplicialComplex.carrier`](#def-abstractsimplicialcomplex-carrier).

### File `Library/ThirdParty/AlgebraicTopology/Singular/ModuleChains/Basic.lean`

<a id="def-tauceti-singularchains"></a>
**`TauCeti.singularChains`** (line 28). The **simplicial singular chain complex** functor with coefficients in the ring `k`.

```lean
@[reducible] def TauCeti.singularChains.{u} : (k : Type u) →
  [inst : Ring k] → CategoryTheory.Functor TopCat (ChainComplex (ModuleCat k) ℕ) :=
fun (k : Type u) [Ring k] ↦ (AlgebraicTopology.singularChainComplexFunctor (ModuleCat k)).obj ↧k
```

<a id="def-continuousmap-singularhomologymap"></a>
**`ContinuousMap.singularHomologyMap`** (line 156). The map induced on degree-`n` singular homology with coefficients in `k` by a continuous map.

```lean
@[reducible] def ContinuousMap.singularHomologyMap.{u} : (k : Type u) →
  [inst : Ring k] →
    (n : ℕ) →
      {Y Z : Type u} →
        [inst_1 : TopologicalSpace Y] →
          [inst_2 : TopologicalSpace Z] →
            C(Y, Z) →
              ↑(HomologicalComplex.homology ((TauCeti.singularChains k).obj ↧Y) n) →ₗ[k]
                ↑(HomologicalComplex.homology ((TauCeti.singularChains k).obj ↧Z) n) :=
fun (k : Type u) [Ring k] (n : ℕ) {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] (g : C(Y, Z)) ↦
  ModuleCat.Hom.hom (HomologicalComplex.homologyMap ((TauCeti.singularChains k).map (TopCat.ofHom g)) n)
```

Uses: [`TauCeti.singularChains`](#def-tauceti-singularchains).

### File `MilnorFibres/ShortProofs/AllLevelsCharts.lean`

<a id="def-lv1-flatcharts-unit-flatch4"></a>
**`LV1.FLATCHARTS.UNIT_FLATCH4`** (line None). The proposition that `LV1.MilnorFibres.FlatCoordinates.flatchart_new` proves.

```lean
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

Uses: [`FLATCHARTS.FLAT4`](VERIFY-DEFINITIONS.md#def-flatcharts-flat4), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FLATCHARTS.OnMir`](#def-flatcharts-onmir), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/AllLevelsCriterion.lean`

<a id="def-lv1-milrot-kk"></a>
**`LV1.MILROT.KK`** (line None). The source file has no comment on this definition; its meaning is the text below.

```lean
def LV1.MILROT.KK : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} →
                    1 ≤ m →
                      {st : B → B} →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} →
                            EXTENDM.IsHolForm cs χ st m Φ' → SubMulAction (MILROT.GG cs (m * χ.order + 2)) (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) {st : B → B}
    (hst :
      ∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i))
    {Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs} (hH : EXTENDM.IsHolForm cs χ st m Φ') ↦
  { carrier := SETCMP.KC cs χ st m Φ',
    smul_mem' := fun (g : MILROT.GG cs (m * χ.order + 2)) (x : B → ℂ) (hz : x ∈ SETCMP.KC cs χ st m Φ') ↦
      LV1.MILROT.KC_G hM χ hm2 hst hH g hz }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`EXTENDM.IsHolForm`](VERIFY.md#def-extendm-isholform), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-lv1-milrot-vta"></a>
**`LV1.MILROT.vtA`** (line None). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def LV1.MILROT.vtA : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} → 1 ≤ m → MulAction (MILROT.GG cs (m * χ.order + 2)) (MILROT.VT χ m) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) ↦
  { smul := fun (g : MILROT.GG cs (m * χ.order + 2)) (v : MILROT.VT χ m) ↦ LV1.MILROT.mvx hM χ hm2 g v,
    mul_smul := LV1.MILROT.vtA._proof_1 hM χ hm2, one_smul := LV1.MILROT.vtA._proof_2 hM χ hm2 }
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`LV1.MILROT.mvx`](#def-lv1-milrot-mvx), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-lv1-milrot-mvx"></a>
**`LV1.MILROT.mvx`** (line None). The source file has no comment on this definition; its meaning is the text below.

```lean
def LV1.MILROT.mvx : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  {m : ℕ} → 1 ≤ m → MILROT.GG cs (m * χ.order + 2) → MILROT.VT χ m → MILROT.VT χ m :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) {m : ℕ} (hm2 : 1 ≤ m) (g : MILROT.GG cs (m * χ.order + 2))
    (v : MILROT.VT χ m) ↦
  ⟨FUSSRAY.rotT χ m (MILROT.stpn χ g, g.1) (MILROT.vv v), LV1.MILROT.mvx._proof_1 hM χ hm2 g v⟩
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`F16.verts`](VERIFY.md#def-f16-verts), [`P1OF.cpfL`](VERIFY.md#def-p1of-cpfl), [`FUSSRAY.rotT`](VERIFY.md#def-fussray-rott), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`FUSS.FussVtx.linearOrder`](VERIFY.md#def-fuss-fussvtx-linearorder), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`MILROT.stpn`](VERIFY.md#def-milrot-stpn), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/AllLevelsProjection.lean`

<a id="def-lv1-plz5-projst"></a>
**`LV1.PLZ5.ProjSt`** (line None). The source file has no comment on this definition; its meaning is the text below.

```lean
def LV1.PLZ5.ProjSt : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      [inst_2 : Group W] →
        [inst_3 : Finite W] →
          {M : CoxeterMatrix B} →
            (cs : CoxeterSystem M W) →
              F16.IsIrreducible M →
                (χ : F16.Bicolouring cs) →
                  (m : ℕ) →
                    1 ≤ m →
                      (st : B → B) →
                        (∀ (i : B),
                            ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
                              -F16.simpleRoot (st i)) →
                          (i : B) →
                            (r : ℕ) →
                              (P : Fin r → Set B) →
                                FUSSLINK.Comps M {i} P →
                                  (s' : (c : Fin r) → ↑(P c) → ↑(P c)) →
                                    (∀ (c : Fin r) (j : ↑(P c)),
                                        ((F16.CoxeterSystem.geometricRepresentation (FUSSLINK.pcs cs (P c)))
                                              (FUSSPL.Fw (FUSSLINK.pchi χ (P c)) ↑(FUSSLINK.pchi χ (P c)).order))
                                            (F16.simpleRoot j) =
                                          -F16.simpleRoot (s' c j)) →
                                      ((c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) →
                                        ((c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c))) →
                                          ((B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (hM : F16.IsIrreducible M) (χ : F16.Bicolouring cs) (m : ℕ) (hm2 : 1 ≤ m) (st : B → B)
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
    (e : (c : Fin r) → TUBE.Vx ↑(P c) → TUBE.Vx B) (Lk : (c : Fin r) → Finset (TUBE.Vx B) → Finset (TUBE.Vx ↑(P c)))
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) ↦
  have v := LINKM.vt χ st m i 1;
  have F := K1.FLATCHARTS.MP hM χ hm2 hst;
  have F' := fun (c : Fin r) ↦ K1.FLATCHARTS.MP (PLZ5.ProjSt._proof_2 i r P hP c) (FUSSLINK.pchi χ (P c)) hm2 (hs c);
  (∀ A ∈ F.F,
      v ∈ A →
        (∀ (c : Fin r), Lk c A ∈ (F' c).F) ∧
          ∀ (a : Set ((ℤ × B) × (B →₀ ℝ))), a ∈ A ↔ a = v ∨ ∃ (c : Fin r), ∃ x ∈ Lk c A, e c x = a) ∧
    (∀ (A' : (c : Fin r) → Finset (TUBE.Vx ↑(P c))),
        (∀ (c : Fin r), A' c ∈ (F' c).F) →
          ∃! A : Finset (Set ((ℤ × B) × (B →₀ ℝ))), A ∈ F.F ∧ v ∈ A ∧ ∀ (c : Fin r), Lk c A = A' c) ∧
      (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
          0 < F.psi z v →
            ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
              z ∈ F.St A →
                v ∈ A ∧
                  ∀ (c : Fin r),
                    Pv z c ∈ (F' c).St (Lk c A) ∧
                      (∀ x ∈ Lk c A, (F' c).QA (Lk c A) (Pv z c) x = F.QA A z (e c x)) ∧
                        ∀ p ∈ (F' c).St (Lk c A),
                          (∀ x ∈ Lk c A, (F' c).QA (Lk c A) p x = F.QA A z (e c x)) → p = Pv z c) ∧
        ContinuousOn Pv {z : (B →₀ ℝ) × (B →₀ ℝ) | 0 < F.psi z v} ∧
          (∀ w ∈ F16.parabolic cs {j : B | j ≠ i},
              (∃ (u : (c : Fin r) → ↥(F13.parabolic cs (P c))), LINKM.Pts cs w u) ∧
                ∀ (u : (c : Fin r) → ↥(F13.parabolic cs (P c))),
                  LINKM.Pts cs w u →
                    ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                      0 < F.psi z v →
                        0 < F.psi ((FUSSRAY.wL cs w) z) v ∧
                          ∀ (c : Fin r),
                            Pv ((FUSSRAY.wL cs w) z) c = (FUSSRAY.wL (FUSSLINK.pcs cs (P c)) (u c)) (Pv z c)) ∧
            (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                0 < F.psi z v → ∀ A ∈ F.F, v ∈ A → (∀ (c : Fin r), Pv z c ∈ (F' c).St (Lk c A)) → z ∈ F.St A) ∧
              (∀ A ∈ F.F,
                  v ∈ A →
                    ∀ (p : (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)),
                      (∀ (c : Fin r), p c ∈ (F' c).St (Lk c A)) →
                        (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                            0 < F.psi z v ∧ Pv z = p ↔
                              z ∈ F.St A ∧
                                (∀ (c : Fin r), ∀ x ∈ Lk c A, F.QA A z (e c x) = (F' c).QA (Lk c A) (p c) x) ∧
                                  0 < (F.QA A z v).re) ∧
                          ∀ (q : ℂ),
                            0 < q.re → ∃! z : (B →₀ ℝ) × (B →₀ ℝ), (0 < F.psi z v ∧ Pv z = p) ∧ F.QA A z v = q) ∧
                (∀ (z : (B →₀ ℝ) × (B →₀ ℝ)),
                    0 < F.psi z v →
                      (FLATCHARTS.OnMir cs z ↔ ∃ (c : Fin r), FLATCHARTS.OnMir (FUSSLINK.pcs cs (P c)) (Pv z c))) ∧
                  (∃ (hp :
                      ∀ (z : PLZ5.StO cs χ st m v) (c : Fin r), ¬FLATCHARTS.OnMir (FUSSLINK.pcs cs (P c)) (Pv (↑z) c))
                      (E : ContinuousMap.HomotopyEquiv (Quot (PLZ5.rSt cs χ st m v i)) (Quot (PLZ5.rMp cs P))),
                      ∀ (z : PLZ5.StO cs χ st m v),
                        E.toFun (Quot.mk (PLZ5.rSt cs χ st m v i) z) = Quot.mk (PLZ5.rMp cs P) ⟨Pv ↑z, hp z⟩) ∧
                    ∀ (x : B → ℝ),
                      (∀ (l : B), 0 < x l) →
                        0 < F.psi (PLZ5.chS χ m (χ.colour i) x) v ∧
                          (∀ (c : Fin r),
                              Pv (PLZ5.chS χ m (χ.colour i) x) c =
                                PLZ5.chS (FUSSLINK.pchi χ (P c)) m (χ.colour i) fun (l : ↑(P c)) ↦ x ↑l) ∧
                            ∀ (c : Fin r) (l : ↑(P c)),
                              PLZ5.QC χ m (χ.colour i) (PLZ5.chS χ m (χ.colour i) x) ↑l =
                                PLZ5.QC (FUSSLINK.pchi χ (P c)) m (χ.colour i) (Pv (PLZ5.chS χ m (χ.colour i) x) c) l
```

Uses: [`PLZ5.QC`](VERIFY-DEFINITIONS.md#def-plz5-qc), [`F16.parabolic`](VERIFY-DEFINITIONS.md#def-f16-parabolic), [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`FLATCHARTS.PM.QA`](VERIFY-DEFINITIONS.md#def-flatcharts-pm-qa), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`PLZ5.rSt`](VERIFY-DEFINITIONS.md#def-plz5-rst), [`FLATCHARTS.PM`](VERIFY-DEFINITIONS.md#def-flatcharts-pm), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`PLZ5.StO`](VERIFY-DEFINITIONS.md#def-plz5-sto), [`PLZ5.rMp`](VERIFY-DEFINITIONS.md#def-plz5-rmp), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`FLATCHARTS.OnMir`](#def-flatcharts-onmir), [`LINKM.vt`](#def-linkm-vt), [`PLZ5.chS`](VERIFY-DEFINITIONS.md#def-plz5-chs), [`FUSSLINK.Comps`](#def-fusslink-comps), [`K1.FLATCHARTS.MP`](VERIFY-DEFINITIONS.md#def-k1-flatcharts-mp), [`FLATCHARTS.PM.St`](VERIFY-DEFINITIONS.md#def-flatcharts-pm-st), [`FLATCHARTS.clo`](VERIFY-DEFINITIONS.md#def-flatcharts-clo), [`PLZ5.MpO`](VERIFY-DEFINITIONS.md#def-plz5-mpo), [`LINKM.Pts`](#def-linkm-pts), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/BranchSeries.lean`

<a id="def-milnorfibres-branchseries-ginf"></a>
**`MilnorFibres.BranchSeries.ginf`** (line 131). The printed `g_∞ = p^N ∏ (1 - x_k²/p²)^(m/2)`, `N = m (n - 1)`, with principal powers.

```lean
def MilnorFibres.BranchSeries.ginf : {n : ℕ} → ℕ → (Fin n → ℂ) → ℂ → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (p : ℂ) ↦ p ^ (m * (n - 1)) * ∏ k : Fin n, (1 - x k ^ 2 / p ^ 2) ^ (↑m / 2)
```

<a id="def-milnorfibres-branchseries-gzero"></a>
**`MilnorFibres.BranchSeries.gzero`** (line 134). The printed `g_0 = i^(nm) (∏ x_k)^m p^(-m) ∏ (1 - p²/x_k²)^(m/2)`, with principal powers.

```lean
def MilnorFibres.BranchSeries.gzero : {n : ℕ} → ℕ → (Fin n → ℂ) → ℂ → ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) (p : ℂ) ↦
  Complex.I ^ (n * m) * (∏ k : Fin n, x k) ^ m * p ^ (-↑m) * ∏ k : Fin n, (1 - p ^ 2 / x k ^ 2) ^ (↑m / 2)
```

<a id="def-milnorfibres-branchseries-uinf"></a>
**`MilnorFibres.BranchSeries.Uinf`** (line 137). The neighbourhood of `∞`: all `p` outside the disc that contains the zeros `± x_k`.

```lean
def MilnorFibres.BranchSeries.Uinf : {n : ℕ} → (Fin n → ℂ) → Set ℂ :=
fun {n : ℕ} (x : Fin n → ℂ) ↦ {p : ℂ | p ≠ 0 ∧ ∀ (k : Fin n), ‖x k‖ < ‖p‖}
```

<a id="def-milnorfibres-branchseries-uzero"></a>
**`MilnorFibres.BranchSeries.Uzero`** (line 140). The punctured neighbourhood of `0`: the punctured disc up to the first zero.

```lean
def MilnorFibres.BranchSeries.Uzero : {n : ℕ} → (Fin n → ℂ) → Set ℂ :=
fun {n : ℕ} (x : Fin n → ℂ) ↦ {p : ℂ | p ≠ 0 ∧ ∀ (k : Fin n), ‖p‖ < ‖x k‖}
```

<a id="def-milnorfibres-branchseries-qd"></a>
**`MilnorFibres.BranchSeries.qd`** (line 299). The quadratic differential `φ dp²` in the coordinate `w`, where `p = c(w)`: the coefficient of `dw²`.

```lean
def MilnorFibres.BranchSeries.qd : (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ :=
fun (φ c : ℂ → ℂ) (w : ℂ) ↦ φ (c w) * deriv c w ^ 2
```

### File `MilnorFibres/ShortProofs/CellCount.lean`

<a id="def-milnorfibres-cellcount-q"></a>
**`MilnorFibres.CellCount.q`** (line 86). The map `q` of Example 1.3.

```lean
def MilnorFibres.CellCount.q : ℂ × ℂ → ℂ × ℂ :=
fun (z : ℂ × ℂ) ↦ (z.1 ^ 4 + 2 * (z.1 * z.2 ^ 3), z.2 ^ 4 + 2 * (z.1 ^ 3 * z.2))
```

<a id="def-milnorfibres-cellcount-sv"></a>
**`MilnorFibres.CellCount.SV`** (line 89). The unit circle of `V`.

```lean
def MilnorFibres.CellCount.SV : Set (ℂ × ℂ) :=
{w : ℂ × ℂ | w.2 = (starRingEnd ℂ) w.1 ∧ w.1 * w.2 = 1}
```

<a id="def-milnorfibres-cellcount-onmirror"></a>
**`MilnorFibres.CellCount.OnMirror`** (line 92). The point `w` is fixed by a reflection.

```lean
def MilnorFibres.CellCount.OnMirror : ℂ × ℂ → Prop :=
fun (w : ℂ × ℂ) ↦ ∃ (ξ : ℂ), ξ ^ 3 = 1 ∧ (ξ * w.2, ξ⁻¹ * w.1) = w
```

<a id="def-milnorfibres-cellcount-pt"></a>
**`MilnorFibres.CellCount.pt`** (line 95). The point of the unit circle of `V` with `u = exp(πia/3)`.

```lean
def MilnorFibres.CellCount.pt : ℝ → ℂ × ℂ :=
fun (a : ℝ) ↦ (Complex.exp (↑(Real.pi * a / 3) * Complex.I), Complex.exp (-(↑(Real.pi * a / 3) * Complex.I)))
```

### File `MilnorFibres/ShortProofs/ClassicalForms.lean`

<a id="def-milnorfibres-classicalforms-ex"></a>
**`MilnorFibres.ClassicalForms.ex`** (line 42). The exponent `(mN+1)/N`.

```lean
def MilnorFibres.ClassicalForms.ex : ℕ → ℕ → ℚ :=
fun (N m : ℕ) ↦ ↑(m * N + 1) / ↑N
```

<a id="def-milnorfibres-classicalforms-bin"></a>
**`MilnorFibres.ClassicalForms.bin`** (line 45). The binomial series of `(1 - x T)^a` in `T`, for a number `a` and an element `x` of a ring `A`: the coefficient of `T^k` is `binom(a, k) (-x)^k`.

```lean
def MilnorFibres.ClassicalForms.bin : {A : Type} → [inst : CommRing A] → [Algebra ℚ A] → ℚ → A → PowerSeries A :=
fun {A : Type} [CommRing A] [Algebra ℚ A] (a : ℚ) (x : A) ↦
  PowerSeries.mk fun (k : ℕ) ↦ (algebraMap ℚ A) (Ring.choose a k) * (-x) ^ k
```

<a id="def-milnorfibres-classicalforms-symform"></a>
**`MilnorFibres.ClassicalForms.symForm`** (line 48). The form of (1): the coefficient of `T^(mN+2)` in the product of the `(1 - x_i T)^((mN+1)/N)`.

```lean
def MilnorFibres.ClassicalForms.symForm : (N : ℕ) → ℕ → MvPolynomial (Fin N) ℂ :=
fun (N m : ℕ) ↦
  (PowerSeries.coeff (m * N + 2))
    (∏ i : Fin N, MilnorFibres.ClassicalForms.bin (MilnorFibres.ClassicalForms.ex N m) (MvPolynomial.X i))
```

Uses: [`MilnorFibres.ClassicalForms.bin`](#def-milnorfibres-classicalforms-bin), [`MilnorFibres.ClassicalForms.ex`](#def-milnorfibres-classicalforms-ex).

<a id="def-milnorfibres-classicalforms-powerform"></a>
**`MilnorFibres.ClassicalForms.powerForm`** (line 361). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.ClassicalForms.powerForm : (n : ℕ) → ℕ → MvPolynomial (Fin n) ℂ :=
fun (n D : ℕ) ↦ ∑ i : Fin n, MvPolynomial.X i ^ D
```

<a id="def-milnorfibres-classicalforms-dihform"></a>
**`MilnorFibres.ClassicalForms.dihForm`** (line 385). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.ClassicalForms.dihForm : ℕ → MvPolynomial (Fin 2) ℂ :=
fun (N : ℕ) ↦ MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ N + MvPolynomial.X 1 ^ N)
```

<a id="def-milnorfibres-classicalforms-isgoodon"></a>
**`MilnorFibres.ClassicalForms.IsGoodOn`** (line 433). `P` is a good form for the group `S` of linear maps of the space `E ⊆ ℂⁿ`: homogeneous of degree `D`, invariant, and `0` is the only critical point of the restriction of `P` to `E`.

```lean
structure MilnorFibres.ClassicalForms.IsGoodOn {n : ℕ} (E : Submodule ℂ (Fin n → ℂ)) (S : Set ((Fin n → ℂ) → Fin n → ℂ))
  (D : ℕ) (P : MvPolynomial (Fin n) ℂ) : Prop
number of parameters: 5
fields:
  MilnorFibres.ClassicalForms.IsGoodOn.hom : P.IsHomogeneous D
  MilnorFibres.ClassicalForms.IsGoodOn.inv : ∀ g ∈ S,
      ∀ x ∈ E, g x ∈ E ∧ (MvPolynomial.eval (g x)) P = (MvPolynomial.eval x) P
  MilnorFibres.ClassicalForms.IsGoodOn.crit : ∀ (x : ↥E),
      fderiv ℂ (fun (y : ↥E) ↦ (MvPolynomial.eval ↑y) P) x = 0 ↔ x = 0
constructor:
  MilnorFibres.ClassicalForms.IsGoodOn.mk {n : ℕ} {E : Submodule ℂ (Fin n → ℂ)} {S : Set ((Fin n → ℂ) → Fin n → ℂ)}
    {D : ℕ} {P : MvPolynomial (Fin n) ℂ} (hom : P.IsHomogeneous D)
    (inv : ∀ g ∈ S, ∀ x ∈ E, g x ∈ E ∧ (MvPolynomial.eval (g x)) P = (MvPolynomial.eval x) P)
    (crit : ∀ (x : ↥E), fderiv ℂ (fun (y : ↥E) ↦ (MvPolynomial.eval ↑y) P) x = 0 ↔ x = 0) :
    MilnorFibres.ClassicalForms.IsGoodOn E S D P
```

<a id="def-milnorfibres-classicalforms-sumzero"></a>
**`MilnorFibres.ClassicalForms.sumZero`** (line 492). The vectors with sum `0`.

```lean
def MilnorFibres.ClassicalForms.sumZero : (N : ℕ) → Submodule ℂ (Fin N → ℂ) :=
fun (N : ℕ) ↦ (∑ i : Fin N, LinearMap.proj i).ker
```

### File `MilnorFibres/ShortProofs/ClosedSurface.lean`

<a id="def-milnorfibres-closedsurface-c3"></a>
**`MilnorFibres.ClosedSurface.C3`** (line 41). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def MilnorFibres.ClosedSurface.C3 : Type :=
Fin 3 → ℂ
```

<a id="def-milnorfibres-closedsurface-nice"></a>
**`MilnorFibres.ClosedSurface.Nice`** (line 182). A chart of the curve that is a quotient of two linear forms and whose inverse has a holomorphic lift to `ℂ³`.

```lean
def MilnorFibres.ClosedSurface.Nice : (F : MvPolynomial (Fin 3) ℂ) →
  OpenPartialHomeomorph ↑(MilnorFibres.GenusOfSurface.planeCurve F) ℂ → Prop :=
fun (F : MvPolynomial (Fin 3) ℂ) (e : OpenPartialHomeomorph ↑(MilnorFibres.GenusOfSurface.planeCurve F) ℂ) ↦
  (∃ (L₁ : MilnorFibres.ClosedSurface.C3 →L[ℂ] ℂ) (L₂ : MilnorFibres.ClosedSurface.C3 →L[ℂ] ℂ),
      ∀ c ∈ e.source,
        L₂ (Projectivization.rep ↑c) ≠ 0 ∧ ↑e c = L₁ (Projectivization.rep ↑c) / L₂ (Projectivization.rep ↑c)) ∧
    ∃ (s : ℂ → MilnorFibres.ClosedSurface.C3),
      ContDiffOn ℂ ⊤ s e.target ∧ ∀ u ∈ e.target, ∃ (h : s u ≠ 0), ↑(↑e.symm u) = Projectivization.mk ℂ (s u) h
```

Uses: [`MilnorFibres.ClosedSurface.C3`](#def-milnorfibres-closedsurface-c3), [`MilnorFibres.GenusOfSurface.planeCurve`](#def-milnorfibres-genusofsurface-planecurve), [`MilnorFibres.GenusOfSurface.Plane`](#def-milnorfibres-genusofsurface-plane).

<a id="def-milnorfibres-closedsurface-isclosedriemannsurface"></a>
**`MilnorFibres.ClosedSurface.IsClosedRiemannSurface`** (line 330). **a closed oriented surface**: a compact Hausdorff space with a countable basis and an atlas of charts to `ℂ` whose changes are holomorphic, so that they preserve the orientation of `ℂ = ℝ²`.

```lean
structure MilnorFibres.ClosedSurface.IsClosedRiemannSurface (T : Type) [TopologicalSpace T] (A : ChartedSpace ℂ T) :
  Prop
number of parameters: 3
fields:
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.compact : CompactSpace T
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.hausdorff : T2Space T
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.countable : SecondCountableTopology T
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.conn : ConnectedSpace T
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.holo : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ T
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.orient : ∀ e ∈ atlas ℂ T,
      ∀ e' ∈ atlas ℂ T, ∀ u ∈ (e.symm.trans e').source, 0 < (fderiv ℝ (↑(e.symm.trans e')) u).det
constructor:
  MilnorFibres.ClosedSurface.IsClosedRiemannSurface.mk {T : Type} [TopologicalSpace T] {A : ChartedSpace ℂ T}
    (compact : CompactSpace T) (hausdorff : T2Space T) (countable : SecondCountableTopology T) (conn : ConnectedSpace T)
    (holo : IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ T)
    (orient :
      ∀ e ∈ atlas ℂ T, ∀ e' ∈ atlas ℂ T, ∀ u ∈ (e.symm.trans e').source, 0 < (fderiv ℝ (↑(e.symm.trans e')) u).det) :
    MilnorFibres.ClosedSurface.IsClosedRiemannSurface T A
```

### File `MilnorFibres/ShortProofs/ConeSeparation.lean`

<a id="def-conesep-c1"></a>
**`CONESEP.C1`** (line 50). The cone `C_1` over the complex, in the fan itself (no period map), as a subset of `ℂ^B`.

```lean
def CONESEP.C1 : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Set (B → ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  {x : B → ℂ | (CLCHART.toVC cs) ((MILROT.kap cs).symm x) ∈ SETCMP.Cone1 cs χ st m}
```

Uses: [`CLCHART.instAddCommGroupVC`](VERIFY.md#def-clchart-instaddcommgroupvc), [`SETCMP.Cone1`](VERIFY.md#def-setcmp-cone1), [`CLCHART.toVC`](VERIFY.md#def-clchart-tovc), [`MILROT.kap`](VERIFY-DEFINITIONS.md#def-milrot-kap), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instModuleRealVC`](VERIFY.md#def-clchart-instmodulerealvc).

<a id="def-conesep-fp"></a>
**`CONESEP.fp`** (line 53). The first part of a point of the fan, in the coordinates of `ℂ^B`.

```lean
def CONESEP.fp : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → (B → ℂ) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (x : B → ℂ) ↦
  (MILROT.kap cs) (MILROT.rt χ st m ((MILROT.kap cs).symm x))
```

Uses: [`MILROT.kap`](VERIFY-DEFINITIONS.md#def-milrot-kap), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.rt`](VERIFY-DEFINITIONS.md#def-milrot-rt).

<a id="def-conesep-al"></a>
**`CONESEP.al`** (line 56). The angle `π / D`, `D = m h + 2`.

```lean
def CONESEP.al : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Real.pi / (↑m * ↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/ConjugationExamples.lean`

<a id="def-milnorfibres-conjugationexamples-reallevel"></a>
**`MilnorFibres.ConjugationExamples.RealLevel`** (line 92). The real level set `{P = 1} ∩ V`.

```lean
def MilnorFibres.ConjugationExamples.RealLevel : {B : Type} → MvPolynomial B ℂ → Set (B → ℝ) :=
fun {B : Type} (P : MvPolynomial B ℂ) ↦ {v : B → ℝ | (MvPolynomial.eval fun (i : B) ↦ ↑(v i)) P = 1}
```

<a id="def-milnorfibres-conjugationexamples-islevelaction"></a>
**`MilnorFibres.ConjugationExamples.IsLevelAction`** (line 95). `W × Dih` acts on `{P = 1}` by `W`, by the multiplication with `exp(2πi/D)` and by complex conjugation.

```lean
def MilnorFibres.ConjugationExamples.IsLevelAction : {B W : Type} →
  [inst : Fintype B] →
    [inst_1 : DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {D : ℕ} →
                {P : MvPolynomial B ℂ} → (hP : MILROT.IsGood cs D P) → MulAction (W × DihedralGroup D) ↥hP.Lev → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}
    {P : MvPolynomial B ℂ} (hP : MILROT.IsGood cs D P) (A : MulAction (W × DihedralGroup D) ↥hP.Lev) ↦
  (∀ (w : W) (x : ↥hP.Lev), ↑(SMul.smul (w, 1) x) = (LINEZ.gC cs w) ↑x) ∧
    (∀ (x : ↥hP.Lev), ↑(SMul.smul (1, DihedralGroup.r 1) x) = Complex.exp (2 * ↑Real.pi * Complex.I / ↑D) • ↑x) ∧
      ∀ (x : ↥hP.Lev) (i : B), ↑(SMul.smul (1, DihedralGroup.sr 0) x) i = (starRingEnd ℂ) (↑x i)
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg).

<a id="def-milnorfibres-conjugationexamples-om"></a>
**`MilnorFibres.ConjugationExamples.om`** (line 187). The cube root of unity `ω = exp(2πi/3)`.

```lean
def MilnorFibres.ConjugationExamples.om : ℂ :=
↑(-1 / 2) + ↑(√3 / 2) * Complex.I
```

<a id="def-milnorfibres-conjugationexamples-z1"></a>
**`MilnorFibres.ConjugationExamples.z1`** (line 203). The coordinates `(z_1, z_2)` of the text; `x_i`, `x_j` are the coordinates in the simple roots.

```lean
def MilnorFibres.ConjugationExamples.z1 : {B : Type} → B → B → (B → ℂ) → ℂ :=
fun {B : Type} (i j : B) (x : B → ℂ) ↦ Complex.I * (x i + MilnorFibres.ConjugationExamples.om ^ 2 * x j)
```

Uses: [`MilnorFibres.ConjugationExamples.om`](#def-milnorfibres-conjugationexamples-om).

<a id="def-milnorfibres-conjugationexamples-z2"></a>
**`MilnorFibres.ConjugationExamples.z2`** (line 205). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.ConjugationExamples.z2 : {B : Type} → B → B → (B → ℂ) → ℂ :=
fun {B : Type} (i j : B) (x : B → ℂ) ↦ -Complex.I * (x i + MilnorFibres.ConjugationExamples.om * x j)
```

Uses: [`MilnorFibres.ConjugationExamples.om`](#def-milnorfibres-conjugationexamples-om).

<a id="def-milnorfibres-conjugationexamples-z1-2"></a>
**`MilnorFibres.ConjugationExamples.Z1`** (line 206). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.ConjugationExamples.Z1 : {B : Type} → B → B → MvPolynomial B ℂ :=
fun {B : Type} (i j : B) ↦
  MvPolynomial.C Complex.I *
    (MvPolynomial.X i + MvPolynomial.C (MilnorFibres.ConjugationExamples.om ^ 2) * MvPolynomial.X j)
```

Uses: [`MilnorFibres.ConjugationExamples.om`](#def-milnorfibres-conjugationexamples-om).

<a id="def-milnorfibres-conjugationexamples-z2-2"></a>
**`MilnorFibres.ConjugationExamples.Z2`** (line 207). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.ConjugationExamples.Z2 : {B : Type} → B → B → MvPolynomial B ℂ :=
fun {B : Type} (i j : B) ↦
  MvPolynomial.C (-Complex.I) *
    (MvPolynomial.X i + MvPolynomial.C MilnorFibres.ConjugationExamples.om * MvPolynomial.X j)
```

Uses: [`MilnorFibres.ConjugationExamples.om`](#def-milnorfibres-conjugationexamples-om).

<a id="def-milnorfibres-conjugationexamples-qc"></a>
**`MilnorFibres.ConjugationExamples.Qc`** (line 212). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.ConjugationExamples.Qc : {B : Type} → B → B → ℝ → MvPolynomial B ℂ :=
fun {B : Type} (i j : B) (c : ℝ) ↦
  MilnorFibres.ConjugationExamples.Z1 i j * MilnorFibres.ConjugationExamples.Z2 i j *
      (MilnorFibres.ConjugationExamples.Z1 i j ^ 3 + MilnorFibres.ConjugationExamples.Z2 i j ^ 3) *
    (MilnorFibres.ConjugationExamples.Z1 i j ^ 6 +
        MvPolynomial.C ↑c * MilnorFibres.ConjugationExamples.Z1 i j ^ 3 * MilnorFibres.ConjugationExamples.Z2 i j ^ 3 +
      MilnorFibres.ConjugationExamples.Z2 i j ^ 6)
```

Uses: [`MilnorFibres.ConjugationExamples.Z2`](#def-milnorfibres-conjugationexamples-z2-2), [`MilnorFibres.ConjugationExamples.Z1`](#def-milnorfibres-conjugationexamples-z1-2).

### File `MilnorFibres/ShortProofs/CrassMap.lean`

<a id="def-milnorfibres-crassmap-crass"></a>
**`MilnorFibres.CrassMap.crass`** (line 34). The component `g_l = u_l³ ∑_k (-1)^k (k+1)/(k+3) u_l^k S_{N-2-k}` of the map of Crass, `N = n + 1`, in his coordinates `u_1, …, u_{N-1}`.

```lean
def MilnorFibres.CrassMap.crass : (n : ℕ) → Fin n → MvPolynomial (Fin n) ℂ :=
fun (n : ℕ) (l : Fin n) ↦
  MvPolynomial.X l ^ 3 *
    ∑ k ∈ Finset.range n,
      MvPolynomial.C ((-1) ^ k * (↑k + 1) / (↑k + 3)) * MvPolynomial.X l ^ k * MvPolynomial.esymm (Fin n) ℂ (n - 1 - k)
```

<a id="def-milnorfibres-crassmap-uc"></a>
**`MilnorFibres.CrassMap.uc`** (line 195). The coordinates `u_l = x_l - x_N` of Crass on the vectors with sum `0`, given by the simple roots.

```lean
def MilnorFibres.CrassMap.uc : (n : ℕ) → (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ :=
fun (n : ℕ) ↦
  LinearMap.pi fun (l : Fin n) ↦ ∑ i : Fin n with l ≤ i, ↑(CLFOLDOPP.pr (CoxeterMatrix.A n) (F16.simpleRoot i))
```

Uses: [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `MilnorFibres/ShortProofs/DegreesInvariants.lean`

<a id="def-milnorfibres-degrees-cj"></a>
**`MilnorFibres.Degrees.cj`** (line 77). conjugation.

```lean
def MilnorFibres.Degrees.cj : {n : ℕ} → (Fin n → ℂ) → Fin n → ℂ :=
fun {n : ℕ} (x : Fin n → ℂ) (i : Fin n) ↦ (starRingEnd ℂ) (x i)
```

<a id="def-milnorfibres-degrees-fe"></a>
**`MilnorFibres.Degrees.FE`** (line 96). The fixed space `E_H` of a group `H` of pairs `(w, z)`, `(w, z) x = z w x`.

```lean
def MilnorFibres.Degrees.FE : {n : ℕ} → Subgroup ((NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) × ℂˣ) → Submodule ℂ (Fin n → ℂ) :=
fun {n : ℕ} (H : Subgroup ((NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) × ℂˣ)) ↦
  { carrier := {x : Fin n → ℂ | ∀ q ∈ H, ↑q.2 • (NCL.cmat q.1).mulVec x = x},
    add_mem' := @MilnorFibres.Degrees.FE._proof_1 n H, zero_mem' := MilnorFibres.Degrees.FE._proof_2 H,
    smul_mem' := MilnorFibres.Degrees.FE._proof_3 H }
```

Uses: [`NCL.cmat`](VERIFY.md#def-ncl-cmat), [`NCL.EV`](VERIFY.md#def-ncl-ev).

<a id="def-milnorfibres-degrees-eo"></a>
**`MilnorFibres.Degrees.eo`** (line 109). The order of the image of `H` in the scalars.

```lean
def MilnorFibres.Degrees.eo : {n : ℕ} → Subgroup ((NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) × ℂˣ) → ℕ :=
fun {n : ℕ} (H : Subgroup ((NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) × ℂˣ)) ↦
  Nat.card ↥(Subgroup.map (MonoidHom.snd (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n) ℂˣ) H)
```

Uses: [`NCL.EV`](VERIFY.md#def-ncl-ev).

### File `MilnorFibres/ShortProofs/EffectiveQuotient.lean`

<a id="def-conn-quot4-c4"></a>
**`CONN.Quot4.C4`** (line 39). The cyclic group of order four.

```lean
@[reducible] def CONN.Quot4.C4 : Type :=
Multiplicative (ZMod 4)
```

<a id="def-conn-quot4-fx"></a>
**`CONN.Quot4.Fx`** (line 113). `M(P)^H`.

```lean
@[reducible] def CONN.Quot4.Fx : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → Subgroup ↥(PT4.Grp.combAut v) → Type :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (H : Subgroup ↥(PT4.Grp.combAut v)) ↦
  { c : PT4.G.Cls v // ∀ h ∈ H, h • c = c }
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

<a id="def-conn-quot4-nact"></a>
**`CONN.Quot4.nAct`** (line 116). `N_G(H)` acts on `M(P)^H`.

```lean
@[instance_reducible] def CONN.Quot4.nAct : {V : Type} →
  {d : ℕ} →
    {v : V → Fin d → ℝ} →
      (H : Subgroup ↥(PT4.Grp.combAut v)) → MulAction (↥(Subgroup.normalizer ↑H)) (CONN.Quot4.Fx H) :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (H : Subgroup ↥(PT4.Grp.combAut v)) ↦
  { smul := fun (n : ↥(Subgroup.normalizer ↑H)) (c : CONN.Quot4.Fx H) ↦ ⟨↑n • ↑c, CONN.Quot4.nAct._proof_3 H n c⟩,
    mul_smul := CONN.Quot4.nAct._proof_4 H, one_smul := CONN.Quot4.nAct._proof_5 H }
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`CONN.Quot4.Fx`](#def-conn-quot4-fx), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

<a id="def-conn-quot4-kt"></a>
**`CONN.Quot4.Kt`** (line 124). `K`: the elements of `N_G(H)` that act trivially on `M(P)^H`.

```lean
@[reducible] def CONN.Quot4.Kt : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → (H : Subgroup ↥(PT4.Grp.combAut v)) → Subgroup ↥(Subgroup.normalizer ↑H) :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (H : Subgroup ↥(PT4.Grp.combAut v)) ↦
  (MulAction.toPermHom (↥(Subgroup.normalizer ↑H)) (CONN.Quot4.Fx H)).ker
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`CONN.Quot4.Fx`](#def-conn-quot4-fx), [`CONN.Quot4.nAct`](#def-conn-quot4-nact).

<a id="def-conn-quot4-kept"></a>
**`CONN.Quot4.Kept`** (line 131). The polytope `u` of dimension `d + 1` has the shape space `M(P)^H` with the group `N_G(H)/K`, and a facet of the type of `P` that this group keeps and whose restriction map is the inclusion into `M(P)`: `A` is a group of automorphisms of `u`, `α` an isomorphism of `N_G(H)/K` with `A`, `Φ` an equivariant homeomorphism of the shape space of `u` with `M(P)^H`, and `e` a marked facet of the type of `P`.

```lean
def CONN.Quot4.Kept : {V : Type} →
  {d : ℕ} → {v : V → Fin d → ℝ} → Subgroup ↥(PT4.Grp.combAut v) → {U : Type} → (U → Fin (d + 1) → ℝ) → Prop :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (H : Subgroup ↥(PT4.Grp.combAut v)) {U : Type} (u : U → Fin (d + 1) → ℝ) ↦
  ∃ (A : Subgroup ↥(PT4.Grp.combAut u)) (α : ↥(Subgroup.normalizer ↑H) ⧸ CONN.Quot4.Kt H ≃* ↥A) (Φ :
    PT4.G.Cls u ≃ₜ CONN.Quot4.Fx H) (e : V → U),
    (∀ (n : ↥(Subgroup.normalizer ↑H)) (c : PT4.G.Cls u), Φ (↑(α ↑n) • c) = n • Φ c) ∧
      (∀ a ∈ A, ∀ (i : V), ∃ (j : V), ↑a (e i) = e j) ∧ PT4.Mp.IsRes v u e fun (c : PT4.G.Cls u) ↦ ↑(Φ c)
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`CONN.Quot4.Kt`](#def-conn-quot4-kt), [`CONN.Quot4.Fx`](#def-conn-quot4-fx), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`CONN.Quot4.nAct`](#def-conn-quot4-nact), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

### File `MilnorFibres/ShortProofs/EmbeddedRetract.lean`

<a id="def-milnorfibres-embeddedretract-al"></a>
**`MilnorFibres.EmbeddedRetract.al`** (line 68). The angle `π / D`.

```lean
def MilnorFibres.EmbeddedRetract.al : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ℝ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Real.pi / (↑m * ↑χ.order + 2)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/EulerFibre.lean`

<a id="def-milnorfibres-ranktwoeuler-hn"></a>
**`MilnorFibres.RankTwoEuler.Hn`** (line 35). `H_n(X; ℤ)`, the integral singular homology.

```lean
@[reducible] def MilnorFibres.RankTwoEuler.Hn : ℕ → (X : Type) → [TopologicalSpace X] → ModuleCat ℤ :=
fun (n : ℕ) (X : Type) [TopologicalSpace X] ↦
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) n).obj ↧ℤ).obj ↧X
```

<a id="def-milnorfibres-ranktwoeuler-eulerchar"></a>
**`MilnorFibres.RankTwoEuler.eulerChar`** (line 39). The Euler characteristic of a space: the alternating sum of the ranks of its integral singular homology.

```lean
def MilnorFibres.RankTwoEuler.eulerChar : (X : Type) → [TopologicalSpace X] → ℤ :=
fun (X : Type) [TopologicalSpace X] ↦ ∑ᶠ (n : ℕ), (-1) ^ n * ↑(Module.finrank ℤ ↑(MilnorFibres.RankTwoEuler.Hn n X))
```

Uses: [`MilnorFibres.RankTwoEuler.Hn`](#def-milnorfibres-ranktwoeuler-hn).

### File `MilnorFibres/ShortProofs/EvaluationMap.lean`

<a id="def-milnorfibres-evaluationmap-eval"></a>
**`MilnorFibres.EvaluationMap.Eval`** (line 39). **Lemma A.17 for `X = V`**: the homeomorphism `u` is a holomorphic coordinate of the fan space without `0`, all charts of the complex structure are the charts that are holomorphic in `u`, and `u` carries the action `*` to the scalar multiplication.

```lean
structure MilnorFibres.EvaluationMap.Eval {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]
  {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ) (ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ))
  (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) (u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)) : Prop
number of parameters: 11
fields:
  MilnorFibres.EvaluationMap.Eval.zero : u 0 = 0
  MilnorFibres.EvaluationMap.Eval.atl : 𝒜 = PLZ5.At0 u
  MilnorFibres.EvaluationMap.Eval.star : ∀ (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)),
      u (PLZ5.stA χ m ro t z) = Complex.exp t • u z
constructor:
  MilnorFibres.EvaluationMap.Eval.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} {ro : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)}
    {𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))} {u : (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B → ℂ)}
    (zero : u 0 = 0) (atl : 𝒜 = PLZ5.At0 u)
    (star : ∀ (t : ℂ) (z : (B →₀ ℝ) × (B →₀ ℝ)), u (PLZ5.stA χ m ro t z) = Complex.exp t • u z) :
    MilnorFibres.EvaluationMap.Eval χ m ro 𝒜 u
```

Uses: [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`PLZ5.At0`](VERIFY-DEFINITIONS.md#def-plz5-at0), [`PLZ5.stA`](VERIFY-DEFINITIONS.md#def-plz5-sta), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `MilnorFibres/ShortProofs/EvenMapRemarks.lean`

<a id="def-milnorfibres-evenmapremarks-qf"></a>
**`MilnorFibres.EvenMapRemarks.Qf`** (line 49). The map `q`.

```lean
@[reducible] def MilnorFibres.EvenMapRemarks.Qf : {B : Type} → (B → MvPolynomial B ℂ) → (B → ℂ) → B → ℂ :=
fun {B : Type} (q : B → MvPolynomial B ℂ) (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)
```

<a id="def-milnorfibres-evenmapremarks-dq"></a>
**`MilnorFibres.EvenMapRemarks.Dq`** (line 319). `dq_x` on the quotients: the differential of the induced map of the projective space at `[x]`.

```lean
def MilnorFibres.EvenMapRemarks.Dq : {B : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {q : B → MvPolynomial B ℂ} →
        {n : ℕ} →
          (∀ (i : B), (q i).IsHomogeneous n) →
            (x : B → ℂ) → (B → ℂ) ⧸ ℂ ∙ x →ₗ[ℂ] (B → ℂ) ⧸ ℂ ∙ MilnorFibres.EvenMapRemarks.Qf q x :=
fun {B : Type} [Fintype B] [DecidableEq B] {q : B → MvPolynomial B ℂ} {n : ℕ} (hq : ∀ (i : B), (q i).IsHomogeneous n)
    (x : B → ℂ) ↦
  (ℂ ∙ x).mapQ (ℂ ∙ MilnorFibres.EvenMapRemarks.Qf q x) (↑(fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf q) x))
    (MilnorFibres.EvenMapRemarks.Dq._proof_1 hq x)
```

Uses: [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf).

### File `MilnorFibres/ShortProofs/FibreByInvariants.lean`

<a id="def-milnorfibres-fibrebyinvariants-pc"></a>
**`MilnorFibres.FibreByInvariants.pC`** (line 34). The basic invariant `p_i` as a complex polynomial.

```lean
def MilnorFibres.FibreByInvariants.pC : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} → PaperII.BasicInvariants cs → Fin (Fintype.card B) → MvPolynomial B ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (f : PaperII.BasicInvariants cs)
    (i : Fin (Fintype.card B)) ↦
  (MvPolynomial.map (algebraMap ℝ ℂ)) (f.generators i)
```

Uses: [`PaperII.BasicInvariants`](VERIFY-DEFINITIONS.md#def-paperii-basicinvariants).

### File `MilnorFibres/ShortProofs/FixedLine.lean`

<a id="def-milnorfibres-fixedline-fixd"></a>
**`MilnorFibres.FixedLine.Fixd`** (line 39). The fixed space of `H`.

```lean
def MilnorFibres.FixedLine.Fixd : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {cs : CoxeterSystem M W} → {D : ℕ} → Subgroup (MILROT.GG cs D) → Submodule ℂ (B → ℂ) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] {M : CoxeterMatrix B} [inst_2 : Group W]
    [inst_3 : Finite W] {cs : CoxeterSystem M W} {D : ℕ} (H : Subgroup (MILROT.GG cs D)) ↦
  { carrier := {z : B → ℂ | ∀ g ∈ H, g • z = z},
    add_mem' := @MilnorFibres.FixedLine.Fixd._proof_1 B W inst inst_1 M inst_2 inst_3 cs D H,
    zero_mem' := MilnorFibres.FixedLine.Fixd._proof_2 H, smul_mem' := MilnorFibres.FixedLine.Fixd._proof_3 H }
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg).

### File `MilnorFibres/ShortProofs/FixedSetLine.lean`

<a id="def-milnorfibres-fixedsetline-actd"></a>
**`MilnorFibres.FixedSetLine.actD`** (line 44). The action of `G = W × μ_D` on `|Δ|`.

```lean
@[reducible] def MilnorFibres.FixedSetLine.actD : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {m : ℕ} →
                  F16.IsIrreducible M →
                    2 ≤ m → MulAction (MILROT.GG cs (m * χ.order + 2)) (HXP3T95HT.R (MILROT.Kx χ m)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m) ↦
  inferInstance
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`MILROT.vtA`](VERIFY.md#def-milrot-vta), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-fixedsetline-scal"></a>
**`MilnorFibres.FixedSetLine.scal`** (line 50). The scalar `u` as an element of `G = W × μ_D`.

```lean
def MilnorFibres.FixedSetLine.scal : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {cs : CoxeterSystem M W} → {D : ℕ} → ↥(rootsOfUnity D ℂ) → MILROT.GG cs D :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} {D : ℕ} (u : ↥(rootsOfUnity D ℂ)) ↦ (1, u)
```

Uses: [`MILROT.GG`](VERIFY.md#def-milrot-gg).

<a id="def-milnorfibres-fixedsetline-fixd"></a>
**`MilnorFibres.FixedSetLine.FixD`** (line 53). `|Δ|^H`.

```lean
def MilnorFibres.FixedSetLine.FixD : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {m : ℕ} →
                  F16.IsIrreducible M →
                    2 ≤ m → Subgroup (MILROT.GG cs (m * χ.order + 2)) → Set (HXP3T95HT.R (MILROT.Kx χ m)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (hM : F16.IsIrreducible M) (hm2 : 2 ≤ m)
    (H : Subgroup (MILROT.GG cs (m * χ.order + 2))) ↦
  {x : HXP3T95HT.R (MILROT.Kx χ m) | ∀ g ∈ H, g • x = x}
```

Uses: [`F16.IsIrreducible`](VERIFY.md#def-f16-isirreducible), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MilnorFibres.FixedSetLine.actD`](#def-milnorfibres-fixedsetline-actd), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/FixedSetMaps.lean`

<a id="def-milnorfibres-fixedsetmaps-incl"></a>
**`MilnorFibres.FixedSetMaps.incl`** (line 32). The inclusion of the fixed set of `H` in the fixed set of a smaller group `K`.

```lean
def MilnorFibres.FixedSetMaps.incl : {G : Type} →
  [inst : Group G] →
    (A : Type) → [inst_1 : MulAction G A] → {K H : Subgroup G} → K ≤ H → ↑(N3REC.Fx H A) → ↑(N3REC.Fx K A) :=
fun {G : Type} [Group G] (A : Type) [MulAction G A] {K H : Subgroup G} (h : K ≤ H) (x : ↑(N3REC.Fx H A)) ↦
  ⟨↑x, MilnorFibres.FixedSetMaps.incl._proof_1 A h x⟩
```

Uses: [`N3REC.Fx`](VERIFY.md#def-n3rec-fx).

### File `MilnorFibres/ShortProofs/FlatIntegrals.lean`

<a id="def-milnorfibres-flatintegrals-motion"></a>
**`MilnorFibres.FlatIntegrals.Motion`** (line 48). `(Δ x, G x)`, `x ∈ U`, is a path with a branch of the square root of `φ x` along it, and it moves continuously with `x`.

```lean
structure MilnorFibres.FlatIntegrals.Motion {n : ℕ} (φ : (Fin n → ℂ) → ℂ → ℂ) (Pole : Set ℂ) (U : Set (Fin n → ℂ))
  (Δ G : (Fin n → ℂ) → ℝ → ℂ) : Prop
number of parameters: 6
fields:
  MilnorFibres.FlatIntegrals.Motion.Δc : ContinuousOn (fun (q : ℝ × (Fin n → ℂ)) ↦ Δ q.2 q.1) (Set.Icc 0 1 ×ˢ U)
  MilnorFibres.FlatIntegrals.Motion.Gc : ContinuousOn (fun (q : ℝ × (Fin n → ℂ)) ↦ G q.2 q.1) (Set.Icc 0 1 ×ˢ U)
  MilnorFibres.FlatIntegrals.Motion.path : ∀ x ∈ U, PLZ1.IsPath (φ x) Pole (Δ x) (G x) 0 1
constructor:
  MilnorFibres.FlatIntegrals.Motion.mk {n : ℕ} {φ : (Fin n → ℂ) → ℂ → ℂ} {Pole : Set ℂ} {U : Set (Fin n → ℂ)}
    {Δ G : (Fin n → ℂ) → ℝ → ℂ} (Δc : ContinuousOn (fun (q : ℝ × (Fin n → ℂ)) ↦ Δ q.2 q.1) (Set.Icc 0 1 ×ˢ U))
    (Gc : ContinuousOn (fun (q : ℝ × (Fin n → ℂ)) ↦ G q.2 q.1) (Set.Icc 0 1 ×ˢ U))
    (path : ∀ x ∈ U, PLZ1.IsPath (φ x) Pole (Δ x) (G x) 0 1) : MilnorFibres.FlatIntegrals.Motion φ Pole U Δ G
```

Uses: [`PLZ1.IsPath`](VERIFY-DEFINITIONS.md#def-plz1-ispath).

### File `MilnorFibres/ShortProofs/FlatScaling.lean`

<a id="def-milnorfibres-flatscaling-fl"></a>
**`MilnorFibres.FlatScaling.fl`** (line 39). `⟨x, w(x)⟩/κ`.

```lean
def MilnorFibres.FlatScaling.fl : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → ((B → ℂ) → B → ℂ) → (B → ℂ) → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (w : (B → ℂ) → B → ℂ) (x : B → ℂ) ↦
  2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M x) (w x)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`LOC6Z.bil`](VERIFY-DEFINITIONS.md#def-loc6z-bil), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-flatscaling-isbranch"></a>
**`MilnorFibres.FlatScaling.IsBranch`** (line 42). `w u` are the branches of a flat vector along the path `e^(ut) x`, `0 ≤ u ≤ 1`.

```lean
structure MilnorFibres.FlatScaling.IsBranch {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
  (cs : CoxeterSystem M W) (m : ℕ) (x : B → ℂ) (t : ℂ) (O : ℝ → Set (B → ℂ)) (w : ℝ → (B → ℂ) → B → ℂ) : Prop
number of parameters: 12
fields:
  MilnorFibres.FlatScaling.IsBranch.opn : ∀ u ∈ Set.Icc 0 1,
      IsOpen (O u) ∧ CLSOL.NoMirror cs (O u) ∧ Complex.exp (↑u * t) • x ∈ O u
  MilnorFibres.FlatScaling.IsBranch.flat : ∀ u ∈ Set.Icc 0 1, BOUNDM.IsFlatm cs m (w u) (O u)
  MilnorFibres.FlatScaling.IsBranch.cont : ∀ u ∈ Set.Icc 0 1,
      ∀ᶠ (u' : ℝ) in nhdsWithin u (Set.Icc 0 1), w u' =ᶠ[nhds (Complex.exp (↑u' * t) • x)] w u
constructor:
  MilnorFibres.FlatScaling.IsBranch.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W]
    {cs : CoxeterSystem M W} {m : ℕ} {x : B → ℂ} {t : ℂ} {O : ℝ → Set (B → ℂ)} {w : ℝ → (B → ℂ) → B → ℂ}
    (opn : ∀ u ∈ Set.Icc 0 1, IsOpen (O u) ∧ CLSOL.NoMirror cs (O u) ∧ Complex.exp (↑u * t) • x ∈ O u)
    (flat : ∀ u ∈ Set.Icc 0 1, BOUNDM.IsFlatm cs m (w u) (O u))
    (cont :
      ∀ u ∈ Set.Icc 0 1, ∀ᶠ (u' : ℝ) in nhdsWithin u (Set.Icc 0 1), w u' =ᶠ[nhds (Complex.exp (↑u' * t) • x)] w u) :
    MilnorFibres.FlatScaling.IsBranch cs m x t O w
```

Uses: [`CLSOL.NoMirror`](#def-clsol-nomirror), [`BOUNDM.IsFlatm`](VERIFY-DEFINITIONS.md#def-boundm-isflatm).

### File `MilnorFibres/ShortProofs/FoldingExamples.lean`

<a id="def-milnorfibres-foldingexamples-foldsto"></a>
**`MilnorFibres.FoldingExamples.FoldsTo`** (line 47). Proposition 8.12 applies to the diagram `MI` with the blocks `π` and the numbers `d`, and the group on `U` has the diagram `MJ`.

```lean
def MilnorFibres.FoldingExamples.FoldsTo : {I J : Type} →
  [Fintype I] →
    [DecidableEq I] → [Fintype J] → [DecidableEq J] → CoxeterMatrix I → CoxeterMatrix J → (I → J) → (I → ℝ) → Prop :=
fun {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (MI : CoxeterMatrix I) (MJ : CoxeterMatrix J)
    (π : I → J) (d : I → ℝ) ↦
  ∀ (E : Type) [inst_4 : NormedAddCommGroup E] [inst_5 : InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Φ : Set E)
    (a : I → E),
    FOLDU.IsRootSystem Φ →
      FOLDU.IsSimpleSystem Φ a →
        FOLDU.Irred (FOLDU.reflGroup Φ) →
          SETCMP.IsGram MI a →
            (∀ (j : J) (x : ↥(FOLDU.foldSpace a π d)),
                (FOLDU.coxElt a (FOLDU.blockList π j)) ↑x =
                  ↑((FOLDU.refl ⟨FOLDU.blockVec a π d j, MilnorFibres.FoldingExamples.FoldsTo._proof_1 π d E a j⟩) x)) ∧
              FOLDU.IsRootSystem (FOLDU.foldRoots a π d) ∧
                FOLDU.IsSimpleSystem (FOLDU.foldRoots a π d) (FOLDU.foldSimple a π d) ∧
                  Finite ↥(FOLDU.reflGroup (FOLDU.foldRoots a π d)) ∧
                    FOLDU.Irred (FOLDU.reflGroup (FOLDU.foldRoots a π d)) ∧
                      (∀ (j l : J),
                          j ≠ l →
                            orderOf (FOLDU.refl (FOLDU.foldSimple a π d j) * FOLDU.refl (FOLDU.foldSimple a π d l)) =
                              MJ.M j l) ∧
                        SETCMP.IsGram MJ (FOLDU.foldSimple a π d) ∧
                          ∀ (W' : Type) [inst_7 : Group W'] [inst_8 : Finite W'] (cs' : CoxeterSystem MI W') (W : Type)
                            [inst_9 : Group W] [inst_10 : Finite W] (cs : CoxeterSystem MJ W) (χ : F16.Bicolouring cs),
                            (∃ (χ' : F16.Bicolouring cs'), ∀ (i : I), χ'.colour i = χ.colour (π i)) ∧
                              ∀ (χ' : F16.Bicolouring cs'),
                                (∀ (i : I), χ'.colour i = χ.colour (π i)) →
                                  χ.order = χ'.order ∧
                                    ∀ (m : ℕ),
                                      1 ≤ m →
                                        ∀ (R' : ↑(CLCHART.Reg cs') → Set ((I → ℂ) → ℂ))
                                          (R : ↑(CLCHART.Reg cs) → Set ((J → ℂ) → ℂ)),
                                          Z3Flat.IsRl cs' χ' m R' →
                                            Z3Flat.IsRl cs χ m R →
                                              (∀ (x : J → ℂ) (y : I → ℂ),
                                                  (SETCMP.TC a) y =
                                                      FOLDU.incl ((SETCMP.TC (FOLDU.foldSimple a π d)) x) →
                                                    x ∈ Z3Flat.Sig cs χ m R → y ∈ Z3Flat.Sig cs' χ' m R') ∧
                                                ∀ (P : E × E → ℂ),
                                                  THMRED.IsForm ⊤ (m * χ'.order + 2) P →
                                                    (∀ g ∈ FOLDU.reflGroup Φ, ∀ (z : E × E), P (g z.1, g z.2) = P z) →
                                                      (∀ y ∈ Z3Flat.Sig cs' χ' m R',
                                                          y ≠ 0 → 0 < (P ((SETCMP.TC a) y)).re) →
                                                        (THMRED.IsForm ⊤ (m * χ.order + 2)
                                                            fun
                                                              (z :
                                                                ↥(FOLDU.foldSpace a π d) × ↥(FOLDU.foldSpace a π d)) ↦
                                                            P (FOLDU.incl z)) ∧
                                                          (∀ g ∈ FOLDU.reflGroup (FOLDU.foldRoots a π d),
                                                              ∀
                                                                (z :
                                                                  ↥(FOLDU.foldSpace a π d) × ↥(FOLDU.foldSpace a π d)),
                                                                P (FOLDU.incl (g z.1, g z.2)) = P (FOLDU.incl z)) ∧
                                                            ∀ x ∈ Z3Flat.Sig cs χ m R,
                                                              x ≠ 0 →
                                                                0 <
                                                                  (P
                                                                      (FOLDU.incl
                                                                        ((SETCMP.TC (FOLDU.foldSimple a π d)) x))).re
```

Uses: [`FOLDU.incl`](VERIFY-DEFINITIONS.md#def-foldu-incl), [`FOLDU.refl`](VERIFY.md#def-foldu-refl), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`SETCMP.TC`](VERIFY.md#def-setcmp-tc), [`THMRED.IsForm`](VERIFY.md#def-thmred-isform), [`FOLDU.IsRootSystem`](VERIFY.md#def-foldu-isrootsystem), [`Z3Flat.Sig`](VERIFY.md#def-z3flat-sig), [`FOLDU.blockVec`](VERIFY-DEFINITIONS.md#def-foldu-blockvec), [`Z3Flat.IsRl`](VERIFY.md#def-z3flat-isrl), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`FOLDU.coxElt`](VERIFY-DEFINITIONS.md#def-foldu-coxelt), [`FOLDU.foldRoots`](VERIFY-DEFINITIONS.md#def-foldu-foldroots), [`SETCMP.IsGram`](VERIFY.md#def-setcmp-isgram), [`FOLDU.foldSpace`](VERIFY-DEFINITIONS.md#def-foldu-foldspace), [`FOLDU.Irred`](VERIFY.md#def-foldu-irred), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`FOLDU.foldSimple`](VERIFY-DEFINITIONS.md#def-foldu-foldsimple), [`FOLDU.blockList`](VERIFY-DEFINITIONS.md#def-foldu-blocklist), [`FOLDU.IsSimpleSystem`](VERIFY.md#def-foldu-issimplesystem), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`FOLDU.reflGroup`](VERIFY.md#def-foldu-reflgroup).

<a id="def-milnorfibres-foldingexamples-pi6"></a>
**`MilnorFibres.FoldingExamples.pi6`** (line 136). The blocks `{1, 6}, {3, 5}, {4}, {2}` of `E_6` (numbers from 1; the chain is 1, 3, 4, 5, 6, and 2 is joined to 4).

```lean
def MilnorFibres.FoldingExamples.pi6 : Fin 6 → Fin 4 :=
![0, 3, 1, 2, 1, 0]
```

<a id="def-milnorfibres-foldingexamples-gold"></a>
**`MilnorFibres.FoldingExamples.gold`** (line 143). The golden ratio.

```lean
def MilnorFibres.FoldingExamples.gold : ℝ :=
(1 + √5) / 2
```

<a id="def-milnorfibres-foldingexamples-pi8"></a>
**`MilnorFibres.FoldingExamples.pi8`** (line 149). The blocks `{1, 8}, {3, 7}, {4, 6}, {2, 5}` of `E_8` (the chain is 1, 3, 4, 5, 6, 7, 8, and 2 is joined to 4).

```lean
def MilnorFibres.FoldingExamples.pi8 : Fin 8 → Fin 4 :=
![0, 3, 1, 2, 3, 2, 1, 0]
```

<a id="def-milnorfibres-foldingexamples-d8"></a>
**`MilnorFibres.FoldingExamples.d8`** (line 151). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.FoldingExamples.d8 : Fin 8 → ℝ :=
![MilnorFibres.FoldingExamples.gold, 1, MilnorFibres.FoldingExamples.gold, MilnorFibres.FoldingExamples.gold,
  MilnorFibres.FoldingExamples.gold, 1, 1, 1]
```

Uses: [`MilnorFibres.FoldingExamples.gold`](#def-milnorfibres-foldingexamples-gold).

### File `MilnorFibres/ShortProofs/FreeSummands.lean`

<a id="def-milnorfibres-freesummands-freesummand"></a>
**`MilnorFibres.FreeSummands.FreeSummand`** (line 28). `A[G]^r` is a direct summand of the `A[G]`-module `H`.

```lean
def MilnorFibres.FreeSummands.FreeSummand : {G : Type} →
  [inst : Group G] →
    (A : Type) →
      [inst_1 : CommRing A] →
        {H : Type} → [inst_2 : AddCommGroup H] → [inst_3 : _root_.Module A H] → Representation A G H → ℕ → Prop :=
fun {G : Type} [Group G] (A : Type) [CommRing A] {H : Type} [AddCommGroup H] [_root_.Module A H]
    (ρ : Representation A G H) (r : ℕ) ↦
  ∃ (i : (Fin r × G → A) →ₗ[A] H) (p : H →ₗ[A] Fin r × G → A),
    (∀ (g : G) (f : Fin r × G → A), (i fun (x : Fin r × G) ↦ f (x.1, g⁻¹ * x.2)) = (ρ g) (i f)) ∧
      (∀ (g : G) (h : H), p ((ρ g) h) = fun (x : Fin r × G) ↦ p h (x.1, g⁻¹ * x.2)) ∧ ∀ (f : Fin r × G → A), p (i f) = f
```

<a id="def-milnorfibres-freesummands-overq"></a>
**`MilnorFibres.FreeSummands.overQ`** (line 195). The representation on `ℚ ⊗ H`.

```lean
def MilnorFibres.FreeSummands.overQ : {Γ H : Type} →
  [inst : Group Γ] → [inst_1 : AddCommGroup H] → Representation ℤ Γ H → Representation ℚ Γ (TensorProduct ℤ ℚ H) :=
fun {Γ H : Type} [Group Γ] [AddCommGroup H] (ρ : Representation ℤ Γ H) ↦
  { toFun := fun (g : Γ) ↦ LinearMap.baseChange ℚ (ρ g), map_one' := MilnorFibres.FreeSummands.overQ._proof_4 ρ,
    map_mul' := MilnorFibres.FreeSummands.overQ._proof_5 ρ }
```

### File `MilnorFibres/ShortProofs/GenusOfSurface.lean`

<a id="def-milnorfibres-genusofsurface-plane"></a>
**`MilnorFibres.GenusOfSurface.Plane`** (line 55). The complex projective plane, with the quotient topology.

```lean
@[reducible] def MilnorFibres.GenusOfSurface.Plane : Type :=
Projectivization ℂ (Fin 3 → ℂ)
```

<a id="def-milnorfibres-genusofsurface-planecurve"></a>
**`MilnorFibres.GenusOfSurface.planeCurve`** (line 57). The zero set of the form `F` in the complex projective plane.

```lean
def MilnorFibres.GenusOfSurface.planeCurve : MvPolynomial (Fin 3) ℂ → Set MilnorFibres.GenusOfSurface.Plane :=
fun (F : MvPolynomial (Fin 3) ℂ) ↦
  {p : MilnorFibres.GenusOfSurface.Plane | (MvPolynomial.eval (Projectivization.rep p)) F = 0}
```

Uses: [`MilnorFibres.GenusOfSurface.Plane`](#def-milnorfibres-genusofsurface-plane).

<a id="def-milnorfibres-genusofsurface-infinity"></a>
**`MilnorFibres.GenusOfSurface.infinity`** (line 59). The line at infinity `x_2 = 0`.

```lean
def MilnorFibres.GenusOfSurface.infinity : Set MilnorFibres.GenusOfSurface.Plane :=
{p : MilnorFibres.GenusOfSurface.Plane | Projectivization.rep p 2 = 0}
```

Uses: [`MilnorFibres.GenusOfSurface.Plane`](#def-milnorfibres-genusofsurface-plane).

<a id="def-milnorfibres-genusofsurface-h1"></a>
**`MilnorFibres.GenusOfSurface.H1`** (line 61). The first singular homology with integral coefficients.

```lean
@[reducible] def MilnorFibres.GenusOfSurface.H1 : (T : Type) → [TopologicalSpace T] → ModuleCat ℤ :=
fun (T : Type) [TopologicalSpace T] ↦ ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj ↧ℤ).obj ↧T
```

<a id="def-milnorfibres-genusofsurface-hasgenus"></a>
**`MilnorFibres.GenusOfSurface.HasGenus`** (line 64). The genus read off from the homology: `H_1` is free of the rank `2g` (Hatcher, Algebraic Topology, Example 2.36).

```lean
def MilnorFibres.GenusOfSurface.HasGenus : (T : Type) → [TopologicalSpace T] → ℕ → Prop :=
fun (T : Type) [TopologicalSpace T] (g : ℕ) ↦
  Module.Free ℤ ↑(MilnorFibres.GenusOfSurface.H1 T) ∧ Module.finrank ℤ ↑(MilnorFibres.GenusOfSurface.H1 T) = 2 * g
```

Uses: [`MilnorFibres.GenusOfSurface.H1`](#def-milnorfibres-genusofsurface-h1).

<a id="def-milnorfibres-genusofsurface-degreegenus"></a>
**`MilnorFibres.GenusOfSurface.DegreeGenus`** (line 67). **CITED THEOREM (a hypothesis, never an axiom): the degree-genus formula.** N.

```lean
def MilnorFibres.GenusOfSurface.DegreeGenus : Prop :=
∀ (d : ℕ) (F : MvPolynomial (Fin 3) ℂ),
  1 ≤ d →
    F.IsHomogeneous d →
      (∀ (x : Fin 3 → ℂ), (∀ (i : Fin 3), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) F) = 0) → x = 0) →
        Module.Free ℤ ↑(MilnorFibres.GenusOfSurface.H1 ↑(MilnorFibres.GenusOfSurface.planeCurve F)) ∧
          Module.finrank ℤ ↑(MilnorFibres.GenusOfSurface.H1 ↑(MilnorFibres.GenusOfSurface.planeCurve F)) =
            (d - 1) * (d - 2)
```

Uses: [`MilnorFibres.GenusOfSurface.planeCurve`](#def-milnorfibres-genusofsurface-planecurve), [`MilnorFibres.GenusOfSurface.H1`](#def-milnorfibres-genusofsurface-h1), [`MilnorFibres.GenusOfSurface.Plane`](#def-milnorfibres-genusofsurface-plane).

### File `MilnorFibres/ShortProofs/GoodForms.lean`

<a id="def-milnorfibres-goodforms-fixe"></a>
**`MilnorFibres.GoodForms.fixE`** (line 91). The fixed space of a group of linear maps.

```lean
def MilnorFibres.GoodForms.fixE : {N : ℕ} → Subgroup ((Fin N → ℂ) ≃ₗ[ℂ] Fin N → ℂ) → Submodule ℂ (Fin N → ℂ) :=
fun {N : ℕ} (Γ : Subgroup ((Fin N → ℂ) ≃ₗ[ℂ] Fin N → ℂ)) ↦
  { carrier := {x : Fin N → ℂ | ∀ g ∈ Γ, g x = x}, add_mem' := @MilnorFibres.GoodForms.fixE._proof_1 N Γ,
    zero_mem' := MilnorFibres.GoodForms.fixE._proof_2 Γ, smul_mem' := MilnorFibres.GoodForms.fixE._proof_3 Γ }
```

### File `MilnorFibres/ShortProofs/GradientMap.lean`

<a id="def-milnorfibres-gradientmap-bl"></a>
**`MilnorFibres.GradientMap.bl`** (line 36). The bilinear form `⟨x, y⟩` on `V_ℂ`.

```lean
def MilnorFibres.GradientMap.bl : {B : Type} → [Fintype B] → CoxeterMatrix B → (B → ℂ) → (B → ℂ) → ℂ :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (x y : B → ℂ) ↦
  ∑ i : B, ∑ j : B, ↑(((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) * x i * y j
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `MilnorFibres/ShortProofs/Gradients.lean`

<a id="def-milnorfibres-gradients-v2"></a>
**`MilnorFibres.Gradients.V2`** (line 201). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def MilnorFibres.Gradients.V2 : Type :=
Fin 2 → ℂ
```

<a id="def-milnorfibres-gradients-e2"></a>
**`MilnorFibres.Gradients.E2`** (line 202). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def MilnorFibres.Gradients.E2 : Type :=
EuclideanSpace ℂ (Fin 2)
```

<a id="def-milnorfibres-gradients-s"></a>
**`MilnorFibres.Gradients.s`** (line 203). `x^2 + y^2`.

```lean
def MilnorFibres.Gradients.s : MvPolynomial (Fin 2) ℂ :=
MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
```

<a id="def-milnorfibres-gradients-f"></a>
**`MilnorFibres.Gradients.F`** (line 205). `x^10 + y^10`.

```lean
def MilnorFibres.Gradients.F : MvPolynomial (Fin 2) ℂ :=
MvPolynomial.X 0 ^ 10 + MvPolynomial.X 1 ^ 10
```

<a id="def-milnorfibres-gradients-q"></a>
**`MilnorFibres.Gradients.Q`** (line 207). `s^5 + s x^4 y^4`.

```lean
def MilnorFibres.Gradients.Q : MvPolynomial (Fin 2) ℂ :=
MilnorFibres.Gradients.s ^ 5 + MilnorFibres.Gradients.s * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4
```

Uses: [`MilnorFibres.Gradients.s`](#def-milnorfibres-gradients-s).

<a id="def-milnorfibres-gradients-grad"></a>
**`MilnorFibres.Gradients.grad`** (line 209). The gradient of `P` for the bilinear form `x x' + y y'`.

```lean
def MilnorFibres.Gradients.grad : MvPolynomial (Fin 2) ℂ → MilnorFibres.Gradients.V2 → MilnorFibres.Gradients.V2 :=
fun (P : MvPolynomial (Fin 2) ℂ) (x : MilnorFibres.Gradients.V2) (i : Fin 2) ↦
  (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P)
```

Uses: [`MilnorFibres.Gradients.V2`](#def-milnorfibres-gradients-v2).

<a id="def-milnorfibres-gradients-ang"></a>
**`MilnorFibres.Gradients.ang`** (line 211). The angular polynomial `x P_y - y P_x`.

```lean
def MilnorFibres.Gradients.ang : MvPolynomial (Fin 2) ℂ → MvPolynomial (Fin 2) ℂ :=
fun (P : MvPolynomial (Fin 2) ℂ) ↦
  MvPolynomial.X 0 * (MvPolynomial.pderiv 1) P - MvPolynomial.X 1 * (MvPolynomial.pderiv 0) P
```

<a id="def-milnorfibres-gradients-isg"></a>
**`MilnorFibres.Gradients.IsG`** (line 376). `x -> z (e_i x_{σ i})_i` with `σ` a permutation, signs `e_i` and `z^10 = 1`: the group `W x mu_D` for `W = B_2`, `D = 10`, acting on `C^2`.

```lean
def MilnorFibres.Gradients.IsG : (MilnorFibres.Gradients.E2 ≃ₗᵢ[ℂ] MilnorFibres.Gradients.E2) → Prop :=
fun (g : MilnorFibres.Gradients.E2 ≃ₗᵢ[ℂ] MilnorFibres.Gradients.E2) ↦
  ∃ (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℂ) (z : ℂ),
    (∀ (i : Fin 2), e i = 1 ∨ e i = -1) ∧
      z ^ 10 = 1 ∧ ∀ (x : MilnorFibres.Gradients.E2) (i : Fin 2), (g x).ofLp i = z * e i * x.ofLp (σ i)
```

Uses: [`MilnorFibres.Gradients.E2`](#def-milnorfibres-gradients-e2).

<a id="def-milnorfibres-gradients-g"></a>
**`MilnorFibres.Gradients.G`** (line 381). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.Gradients.G : Subgroup (MilnorFibres.Gradients.E2 ≃ₗᵢ[ℂ] MilnorFibres.Gradients.E2) :=
{ carrier := {g : MilnorFibres.Gradients.E2 ≃ₗᵢ[ℂ] MilnorFibres.Gradients.E2 | MilnorFibres.Gradients.IsG g},
  mul_mem' := @MilnorFibres.Gradients.G._proof_1, one_mem' := MilnorFibres.Gradients.G._proof_2,
  inv_mem' := @MilnorFibres.Gradients.G._proof_3 }
```

Uses: [`MilnorFibres.Gradients.E2`](#def-milnorfibres-gradients-e2), [`MilnorFibres.Gradients.IsG`](#def-milnorfibres-gradients-isg).

<a id="def-milnorfibres-gradients-dirs"></a>
**`MilnorFibres.Gradients.dirs`** (line 477). The points of `P^1` on which `P` (homogeneous) vanishes.

```lean
def MilnorFibres.Gradients.dirs : MvPolynomial (Fin 2) ℂ → Set (Projectivization ℂ MilnorFibres.Gradients.V2) :=
fun (P : MvPolynomial (Fin 2) ℂ) ↦ {l : Projectivization ℂ MilnorFibres.Gradients.V2 | (MvPolynomial.eval l.rep) P = 0}
```

Uses: [`MilnorFibres.Gradients.V2`](#def-milnorfibres-gradients-v2).

<a id="def-milnorfibres-gradients-sp"></a>
**`MilnorFibres.Gradients.sp`** (line 563). The signed permutation `x ↦ (e_i x_(σ i))_i`.

```lean
def MilnorFibres.Gradients.sp : Equiv.Perm (Fin 2) →
  (Fin 2 → ℂ) → MilnorFibres.Gradients.V2 → MilnorFibres.Gradients.V2 :=
fun (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℂ) (x : MilnorFibres.Gradients.V2) (i : Fin 2) ↦ e i * x (σ i)
```

Uses: [`MilnorFibres.Gradients.V2`](#def-milnorfibres-gradients-v2).

<a id="def-milnorfibres-gradients-issystem"></a>
**`MilnorFibres.Gradients.IsSystem`** (line 566). A system of `(W, 2)`: a map that commutes with the signed permutations, with homogeneous coordinates of degree `2·4 + 1`, and with the only zero `0`.

```lean
def MilnorFibres.Gradients.IsSystem : (MilnorFibres.Gradients.V2 → MilnorFibres.Gradients.V2) → Prop :=
fun (T : MilnorFibres.Gradients.V2 → MilnorFibres.Gradients.V2) ↦
  (∀ (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℂ),
      (∀ (i : Fin 2), e i = 1 ∨ e i = -1) →
        ∀ (x : MilnorFibres.Gradients.V2), T (MilnorFibres.Gradients.sp σ e x) = MilnorFibres.Gradients.sp σ e (T x)) ∧
    (∃ (p : Fin 2 → MvPolynomial (Fin 2) ℂ),
        (∀ (i : Fin 2), (p i).IsHomogeneous (2 * 4 + 1)) ∧
          ∀ (x : MilnorFibres.Gradients.V2) (i : Fin 2), T x i = (MvPolynomial.eval x) (p i)) ∧
      ∀ (x : MilnorFibres.Gradients.V2), T x = 0 ↔ x = 0
```

Uses: [`MilnorFibres.Gradients.sp`](#def-milnorfibres-gradients-sp), [`MilnorFibres.Gradients.V2`](#def-milnorfibres-gradients-v2).

<a id="def-milnorfibres-gradients-simple"></a>
**`MilnorFibres.Gradients.Simple`** (line 571). `x` is simple for `T`: the differential of `T` at `x` does not have the eigenvalue `1`.

```lean
def MilnorFibres.Gradients.Simple : (MilnorFibres.Gradients.V2 → MilnorFibres.Gradients.V2) →
  MilnorFibres.Gradients.V2 → Prop :=
fun (T : MilnorFibres.Gradients.V2 → MilnorFibres.Gradients.V2) (x : MilnorFibres.Gradients.V2) ↦
  ∀ (v : MilnorFibres.Gradients.V2), (fderiv ℂ T x) v = v → v = 0
```

Uses: [`MilnorFibres.Gradients.V2`](#def-milnorfibres-gradients-v2).

### File `MilnorFibres/ShortProofs/GraphQuotient.lean`

<a id="def-milnorfibres-planegraph-isgr"></a>
**`MilnorFibres.PlaneGraph.IsGr`** (line 28). The points `a i` and the paths `b j` on `[-1, 1]` are the vertices and the edges of a finite graph with the point set `X`.

```lean
def MilnorFibres.PlaneGraph.IsGr : {T : Type} →
  [TopologicalSpace T] → Set T → {v e : ℕ} → (Fin v → T) → (Fin e → ℝ → T) → Prop :=
fun {T : Type} [TopologicalSpace T] (X : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) ↦
  Function.Injective a ∧
    (∀ (j : Fin e), ContinuousOn (b j) (Set.Icc (-1) 1)) ∧
      (∀ (j : Fin e), ∀ t ∈ Set.Ioo (-1) 1, ∀ (j' : Fin e), ∀ t' ∈ Set.Ioo (-1) 1, b j t = b j' t' → j = j' ∧ t = t') ∧
        (∀ (i : Fin v) (j : Fin e), ∀ t ∈ Set.Ioo (-1) 1, a i ≠ b j t) ∧
          (∀ (j : Fin e), b j (-1) ∈ Set.range a ∧ b j 1 ∈ Set.range a) ∧
            X = Set.range a ∪ ⋃ (j : Fin e), b j '' Set.Icc (-1) 1
```

<a id="def-milnorfibres-planegraph-fingraph"></a>
**`MilnorFibres.PlaneGraph.FinGraph`** (line 35). `X` is a finite graph with `v` vertices and `e` edges.

```lean
def MilnorFibres.PlaneGraph.FinGraph : {T : Type} → [TopologicalSpace T] → Set T → ℕ → ℕ → Prop :=
fun {T : Type} [TopologicalSpace T] (X : Set T) (v e : ℕ) ↦
  ∃ (a : Fin v → T) (b : Fin e → ℝ → T), MilnorFibres.PlaneGraph.IsGr X a b
```

Uses: [`MilnorFibres.PlaneGraph.IsGr`](#def-milnorfibres-planegraph-isgr).

### File `MilnorFibres/ShortProofs/HeightGraph.lean`

<a id="def-milnorfibres-heightgraph-chain"></a>
**`MilnorFibres.HeightGraph.Chain`** (line 34). `v` is a value of `F(p) = ∫ √φ` along a path from `z₀` to `p` that can pass through zeros: the path is a finite sequence of pieces without zeros in their interiors, and on each piece a branch is chosen.

```lean
inductive MilnorFibres.HeightGraph.Chain : (ℂ → ℂ) → Set ℂ → ℂ → ℂ → ℂ → Prop
number of parameters: 3
constructors:
MilnorFibres.HeightGraph.Chain.one : ∀ {φ : ℂ → ℂ} {Pole : Set ℂ} {z₀ : ℂ} {δ g : ℝ → ℂ} {s t : ℝ},
  PLZ1.IsPath φ Pole δ g s t → δ s = z₀ → MilnorFibres.HeightGraph.Chain φ Pole z₀ (δ t) (PLZ1.val δ g s t)
MilnorFibres.HeightGraph.Chain.step : ∀ {φ : ℂ → ℂ} {Pole : Set ℂ} {z₀ z v : ℂ} {δ g : ℝ → ℂ} {s t : ℝ},
  MilnorFibres.HeightGraph.Chain φ Pole z₀ z v →
    φ z = 0 →
      PLZ1.IsPath φ Pole δ g s t → δ s = z → MilnorFibres.HeightGraph.Chain φ Pole z₀ (δ t) (v + PLZ1.val δ g s t)
```

Uses: [`PLZ1.IsPath`](VERIFY-DEFINITIONS.md#def-plz1-ispath), [`PLZ1.val`](VERIFY-DEFINITIONS.md#def-plz1-val).

<a id="def-milnorfibres-heightgraph-dir"></a>
**`MilnorFibres.HeightGraph.dir`** (line 298). The direction `exp(2πij/N)`.

```lean
def MilnorFibres.HeightGraph.dir : (N : ℕ) → Fin N → ℂ :=
fun (N : ℕ) (j : Fin N) ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (↑↑j / ↑N))
```

<a id="def-milnorfibres-heightgraph-gam"></a>
**`MilnorFibres.HeightGraph.Gam`** (line 379). The set `{u = 0}` in `ℂ \ 𝒫`.

```lean
def MilnorFibres.HeightGraph.Gam : {n : ℕ} → ℕ → (Fin n → ℂ) → Set ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦ {p : ℂ | p ∉ PLZ1.pole x ∧ PLZ1.upot (PLZ1.phi m x) (PLZ1.pole x) p = 0}
```

Uses: [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1.pole`](VERIFY-DEFINITIONS.md#def-plz1-pole), [`PLZ1.upot`](VERIFY-DEFINITIONS.md#def-plz1-upot).

<a id="def-milnorfibres-heightgraph-zer"></a>
**`MilnorFibres.HeightGraph.Zer`** (line 381). The zeros of `φ`, the vertices.

```lean
def MilnorFibres.HeightGraph.Zer : {n : ℕ} → ℕ → (Fin n → ℂ) → Set ℂ :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦ {p : ℂ | p ∉ PLZ1.pole x ∧ PLZ1.phi m x p = 0}
```

Uses: [`PLZ1.phi`](VERIFY-DEFINITIONS.md#def-plz1-phi), [`PLZ1.pole`](VERIFY-DEFINITIONS.md#def-plz1-pole).

<a id="def-milnorfibres-heightgraph-edges"></a>
**`MilnorFibres.HeightGraph.Edges`** (line 383). The edges: the components of `{u = 0}` without the zeros.

```lean
def MilnorFibres.HeightGraph.Edges : {n : ℕ} → ℕ → (Fin n → ℂ) → Set (Set ℂ) :=
fun {n : ℕ} (m : ℕ) (x : Fin n → ℂ) ↦
  {C : Set ℂ |
    ∃ p ∈ MilnorFibres.HeightGraph.Gam m x \ MilnorFibres.HeightGraph.Zer m x,
      C = connectedComponentIn (MilnorFibres.HeightGraph.Gam m x \ MilnorFibres.HeightGraph.Zer m x) p}
```

Uses: [`MilnorFibres.HeightGraph.Gam`](#def-milnorfibres-heightgraph-gam), [`MilnorFibres.HeightGraph.Zer`](#def-milnorfibres-heightgraph-zer).

### File `MilnorFibres/ShortProofs/Integrable.lean`

<a id="def-milnorfibres-integrable-van"></a>
**`MilnorFibres.Integrable.Van`** (line 58). The chosen roots that vanish on `X`.

```lean
def MilnorFibres.Integrable.Van : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → CoxeterSystem M W → Set (B →₀ ℝ) → Finset (B →₀ ℝ) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) (X : Set (B →₀ ℝ)) ↦
  {b ∈ CLHREAL.PR cs | ∀ v ∈ X, ((F16.CoxeterMatrix.geometricForm M) b) v = 0}
```

Uses: [`CLHREAL.PR`](#def-clhreal-pr), [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform).

<a id="def-milnorfibres-integrable-rfl-prime"></a>
**`MilnorFibres.Integrable.rfl'`** (line 63). The real reflection in the root `b`.

```lean
def MilnorFibres.Integrable.rfl' : {B : Type} → CoxeterMatrix B → (B →₀ ℝ) → (B →₀ ℝ) → B →₀ ℝ :=
fun {B : Type} (M : CoxeterMatrix B) (b v : B →₀ ℝ) ↦ v - (2 * ((F16.CoxeterMatrix.geometricForm M) b) v) • b
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform).

### File `MilnorFibres/ShortProofs/IterateRetraction.lean`

<a id="def-itretract-fam"></a>
**`ITRETRACT.Fam`** (line 63). A continuous family `T_t`, `0 ≤ t ≤ 1`, of `W`-maps of `V_C` with `T_0 = id`, that can be run back from each time `t1 ≠ 1`.

```lean
structure ITRETRACT.Fam {n : ℕ} (W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n))
  (T : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ) : Prop
number of parameters: 3
fields:
  ITRETRACT.Fam.cont : Continuous T
  ITRETRACT.Fam.zero : ∀ (y : Fin n → ℂ), T (0, y) = y
  ITRETRACT.Fam.equ : ∀ g ∈ W,
      ∀ (t : ↑unitInterval) (y : Fin n → ℂ), T (t, (NCL.cmat g).mulVec y) = (NCL.cmat g).mulVec (T (t, y))
  ITRETRACT.Fam.rev : ∀ (t1 : ↑unitInterval),
      t1 ≠ 1 →
        ∃ (R : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
          Continuous R ∧
            (∀ (y : Fin n → ℂ), R (0, y) = y) ∧
              (∀ (u : ↑unitInterval) (y : Fin n → ℂ), R (u, T (t1, y)) = T (unitInterval.symm u * t1, y)) ∧
                ∀ (y : Fin n → ℂ), T (t1, R (1, y)) = y
constructor:
  ITRETRACT.Fam.mk {n : ℕ} {W : Subgroup (NCL.EV n ≃ₗᵢ[ℝ] NCL.EV n)} {T : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ}
    (cont : Continuous T) (zero : ∀ (y : Fin n → ℂ), T (0, y) = y)
    (equ :
      ∀ g ∈ W, ∀ (t : ↑unitInterval) (y : Fin n → ℂ), T (t, (NCL.cmat g).mulVec y) = (NCL.cmat g).mulVec (T (t, y)))
    (rev :
      ∀ (t1 : ↑unitInterval),
        t1 ≠ 1 →
          ∃ (R : ↑unitInterval × (Fin n → ℂ) → Fin n → ℂ),
            Continuous R ∧
              (∀ (y : Fin n → ℂ), R (0, y) = y) ∧
                (∀ (u : ↑unitInterval) (y : Fin n → ℂ), R (u, T (t1, y)) = T (unitInterval.symm u * t1, y)) ∧
                  ∀ (y : Fin n → ℂ), T (t1, R (1, y)) = y) :
    ITRETRACT.Fam W T
```

Uses: [`NCL.cmat`](VERIFY.md#def-ncl-cmat), [`NCL.EV`](VERIFY.md#def-ncl-ev).

### File `MilnorFibres/ShortProofs/KeptExample.lean`

<a id="def-milnorfibres-keptexample-sph"></a>
**`MilnorFibres.KeptExample.Sph`** (line 84). The unit sphere of `ℂ²` in real coordinates.

```lean
def MilnorFibres.KeptExample.Sph : Set (Fin 4 → ℝ) :=
{x : Fin 4 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1}
```

<a id="def-milnorfibres-keptexample-gmap"></a>
**`MilnorFibres.KeptExample.gmap`** (line 86). `(z, w) ↦ (-z, i w)`.

```lean
def MilnorFibres.KeptExample.gmap : (Fin 4 → ℝ) → Fin 4 → ℝ :=
fun (x : Fin 4 → ℝ) ↦ ![-x 0, -x 1, -x 3, x 2]
```

<a id="def-milnorfibres-keptexample-fixs"></a>
**`MilnorFibres.KeptExample.FixS`** (line 118). The fixed set `M(P)^H`.

```lean
def MilnorFibres.KeptExample.FixS : {I : Type} →
  {r : ℕ} → {q : I → Fin r → ℝ} → Subgroup ↥(PT4.Grp.combAut q) → Set (PT4.G.Cls q) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H : Subgroup ↥(PT4.Grp.combAut q)) ↦ {c : PT4.G.Cls q | ∀ h ∈ H, h • c = c}
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

<a id="def-milnorfibres-keptexample-actn"></a>
**`MilnorFibres.KeptExample.actN`** (line 120). The normalizer acts on the fixed set.

```lean
@[instance_reducible] def MilnorFibres.KeptExample.actN : {I : Type} →
  {r : ℕ} →
    {q : I → Fin r → ℝ} →
      (H : Subgroup ↥(PT4.Grp.combAut q)) → MulAction ↥(Subgroup.normalizer ↑H) ↑(MilnorFibres.KeptExample.FixS H) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H : Subgroup ↥(PT4.Grp.combAut q)) ↦
  {
    smul := fun (n : ↥(Subgroup.normalizer ↑H)) (c : ↑(MilnorFibres.KeptExample.FixS H)) ↦
      ⟨↑n • ↑c, MilnorFibres.KeptExample.actN._proof_2 H n c⟩,
    mul_smul := MilnorFibres.KeptExample.actN._proof_3 H, one_smul := MilnorFibres.KeptExample.actN._proof_4 H }
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`MilnorFibres.KeptExample.FixS`](#def-milnorfibres-keptexample-fixs).

<a id="def-milnorfibres-keptexample-kr"></a>
**`MilnorFibres.KeptExample.Kr`** (line 130). `K`: the elements of `N(H)` that act trivially on `M(P)^H`.

```lean
def MilnorFibres.KeptExample.Kr : {I : Type} →
  {r : ℕ} → {q : I → Fin r → ℝ} → (H : Subgroup ↥(PT4.Grp.combAut q)) → Subgroup ↥(Subgroup.normalizer ↑H) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H : Subgroup ↥(PT4.Grp.combAut q)) ↦
  (MulAction.toPermHom ↥(Subgroup.normalizer ↑H) ↑(MilnorFibres.KeptExample.FixS H)).ker
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MilnorFibres.KeptExample.actN`](#def-milnorfibres-keptexample-actn), [`MilnorFibres.KeptExample.FixS`](#def-milnorfibres-keptexample-fixs).

<a id="def-milnorfibres-keptexample-described"></a>
**`MilnorFibres.KeptExample.Described`** (line 136). The properties before the example, for the polytope `v` of dimension `r + 1`.

```lean
def MilnorFibres.KeptExample.Described : {I : Type} →
  {r : ℕ} → {q : I → Fin r → ℝ} → Subgroup ↥(PT4.Grp.combAut q) → Prop :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H : Subgroup ↥(PT4.Grp.combAut q)) ↦
  ∃ (V : Type) (_ : Finite V) (v : V → Fin (r + 1) → ℝ) (e : I → V) (s :
    ↥(Subgroup.normalizer ↑H) ⧸ MilnorFibres.KeptExample.Kr H ≃* ↥(PT4.Grp.combAut v)) (θ :
    PT4.G.Cls v ≃ₜ ↑(MilnorFibres.KeptExample.FixS H)),
    PU6.IsPolytope v ∧
      (∀ (n : ↥(Subgroup.normalizer ↑H)) (c : PT4.G.Cls v), θ (s ↑n • c) = n • θ c) ∧
        (PT4.Mp.IsRes q v e fun (c : PT4.G.Cls v) ↦ ↑(θ c)) ∧
          ∀ (a : ↥(PT4.Grp.combAut v)) (i : I), ∃ (j : I), ↑a (e i) = e j
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MilnorFibres.KeptExample.actN`](#def-milnorfibres-keptexample-actn), [`MilnorFibres.KeptExample.Kr`](#def-milnorfibres-keptexample-kr), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`MilnorFibres.KeptExample.FixS`](#def-milnorfibres-keptexample-fixs), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope).

### File `MilnorFibres/ShortProofs/LevelOneRankTwo.lean`

<a id="def-milnorfibres-leveloneranktwo-e"></a>
**`MilnorFibres.LevelOneRankTwo.e`** (line 44). `e(x) = exp(ix)`.

```lean
def MilnorFibres.LevelOneRankTwo.e : ℝ → ℂ :=
fun (x : ℝ) ↦ Complex.exp (↑x * Complex.I)
```

<a id="def-milnorfibres-leveloneranktwo-f"></a>
**`MilnorFibres.LevelOneRankTwo.f`** (line 55). The good form `z₁ z₂ (z₁^h + z₂^h)` of level one.

```lean
def MilnorFibres.LevelOneRankTwo.f : ℕ → ℂ × ℂ → ℂ :=
fun (h : ℕ) (z : ℂ × ℂ) ↦ z.1 * z.2 * (z.1 ^ h + z.2 ^ h)
```

<a id="def-milnorfibres-leveloneranktwo-ev"></a>
**`MilnorFibres.LevelOneRankTwo.ev`** (line 57). The vector `e_t` of `V`: `z₁(e_t) = exp(πit/h)`, `z₂ = conj z₁`.

```lean
def MilnorFibres.LevelOneRankTwo.ev : ℕ → ℤ → ℂ × ℂ :=
fun (h : ℕ) (t : ℤ) ↦
  (MilnorFibres.LevelOneRankTwo.e (↑t * (Real.pi / ↑h)), MilnorFibres.LevelOneRankTwo.e (-(↑t * (Real.pi / ↑h))))
```

Uses: [`MilnorFibres.LevelOneRankTwo.e`](#def-milnorfibres-leveloneranktwo-e).

<a id="def-milnorfibres-leveloneranktwo-ze"></a>
**`MilnorFibres.LevelOneRankTwo.ze`** (line 59). `ζ = exp(πi/(h+2))`.

```lean
def MilnorFibres.LevelOneRankTwo.ze : ℕ → ℂ :=
fun (h : ℕ) ↦ MilnorFibres.LevelOneRankTwo.e (Real.pi / (↑h + 2))
```

Uses: [`MilnorFibres.LevelOneRankTwo.e`](#def-milnorfibres-leveloneranktwo-e).

<a id="def-milnorfibres-leveloneranktwo-c"></a>
**`MilnorFibres.LevelOneRankTwo.c`** (line 61). The coefficients `c_j`; the binomial number with `j - 1` is `0` for `j = 0`.

```lean
def MilnorFibres.LevelOneRankTwo.c : ℕ → ℕ → ℝ :=
fun (h j : ℕ) ↦
  2 * Real.cos (Real.pi * ↑j / (↑h + 2)) *
    (↑((h + 1).choose j) * Real.cos (Real.pi * ↑j / ↑h) +
      (if j = 0 then 0 else ↑((h + 1).choose (j - 1))) * Real.cos (Real.pi * (↑j - 2) / ↑h))
```

### File `MilnorFibres/ShortProofs/LevelOneSteps.lean`

<a id="def-milnorfibres-levelonesteps-rv"></a>
**`MilnorFibres.LevelOneSteps.rv`** (line 56). A real vector in `V_ℂ`.

```lean
def MilnorFibres.LevelOneSteps.rv : {B : Type} → (B →₀ ℝ) → B → ℂ :=
fun {B : Type} (v : B →₀ ℝ) (i : B) ↦ ↑(v i)
```

<a id="def-milnorfibres-levelonesteps-pt"></a>
**`MilnorFibres.LevelOneSteps.pt`** (line 58). The point `a ζ^t e_t + b ζ^{t'} e_{t'}`.

```lean
def MilnorFibres.LevelOneSteps.pt : {B : Type} → ℂ → (ℤ → B →₀ ℝ) → ℤ → ℤ → ℝ → ℝ → B → ℂ :=
fun {B : Type} (ζ : ℂ) (e : ℤ → B →₀ ℝ) (t t' : ℤ) (a b : ℝ) ↦
  ↑a • ζ ^ t • MilnorFibres.LevelOneSteps.rv (e t) + ↑b • ζ ^ t' • MilnorFibres.LevelOneSteps.rv (e t')
```

Uses: [`MilnorFibres.LevelOneSteps.rv`](#def-milnorfibres-levelonesteps-rv).

### File `MilnorFibres/ShortProofs/LocalSystem.lean`

<a id="def-milnorfibres-localsystem-flatfn"></a>
**`MilnorFibres.LocalSystem.FlatFn`** (line 48). The flat functions of level `m` on `U`: the functions `f(x) = ⟨x, w(x)⟩/κ` for the solutions `w` of `dw = Ω w` on `U`.

```lean
def MilnorFibres.LocalSystem.FlatFn : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → (U : Set (B → ℂ)) → Submodule ℂ (↑U → ℂ) :=
fun {B W : Type} [inst : Fintype B] [inst_1 : DecidableEq B] {M : CoxeterMatrix B} [inst_2 : Group W]
    [inst_3 : Finite W] (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (U : Set (B → ℂ)) ↦
  {
    carrier :=
      {f : ↑U → ℂ |
        ∃ (w : (B → ℂ) → B → ℂ),
          BOUNDM.IsFlatm cs m w U ∧ ∀ (x : ↑U), f x = 2 / (↑m * ↑χ.order + 2) * (LOC6Z.bil M ↑x) (w ↑x)},
    add_mem' := @MilnorFibres.LocalSystem.FlatFn._proof_2 B W inst inst_1 M inst_2 inst_3 cs χ m U,
    zero_mem' := MilnorFibres.LocalSystem.FlatFn._proof_3 cs χ m U,
    smul_mem' := MilnorFibres.LocalSystem.FlatFn._proof_4 cs χ m U }
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`BOUNDM.IsFlatm`](VERIFY-DEFINITIONS.md#def-boundm-isflatm), [`LOC6Z.bil`](VERIFY-DEFINITIONS.md#def-loc6z-bil), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-localsystem-res"></a>
**`MilnorFibres.LocalSystem.res`** (line 60). The restriction of functions.

```lean
def MilnorFibres.LocalSystem.res : {B : Type} → {U V : Set (B → ℂ)} → V ⊆ U → (↑U → ℂ) →ₗ[ℂ] ↑V → ℂ :=
fun {B : Type} {U V : Set (B → ℂ)} (h : V ⊆ U) ↦ LinearMap.funLeft ℂ ℂ (Set.inclusion h)
```

### File `MilnorFibres/ShortProofs/MarkedFaceText.lean`

<a id="def-milnorfibres-markedfacetext-fixs"></a>
**`MilnorFibres.MarkedFaceText.FixS`** (line 99). The fixed set `M(P)^H`.

```lean
def MilnorFibres.MarkedFaceText.FixS : {I : Type} →
  {r : ℕ} → {q : I → Fin r → ℝ} → Subgroup ↥(PT4.Grp.combAut q) → Set (PT4.G.Cls q) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H : Subgroup ↥(PT4.Grp.combAut q)) ↦ {c : PT4.G.Cls q | ∀ h ∈ H, h • c = c}
```

Uses: [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

<a id="def-milnorfibres-markedfacetext-actn"></a>
**`MilnorFibres.MarkedFaceText.actN`** (line 102). The normalizer acts on the fixed set.

```lean
@[instance_reducible] def MilnorFibres.MarkedFaceText.actN : {I : Type} →
  {r : ℕ} →
    {q : I → Fin r → ℝ} →
      (H : Subgroup ↥(PT4.Grp.combAut q)) → MulAction ↥(Subgroup.normalizer ↑H) ↑(MilnorFibres.MarkedFaceText.FixS H) :=
fun {I : Type} {r : ℕ} {q : I → Fin r → ℝ} (H : Subgroup ↥(PT4.Grp.combAut q)) ↦
  {
    smul := fun (n : ↥(Subgroup.normalizer ↑H)) (c : ↑(MilnorFibres.MarkedFaceText.FixS H)) ↦
      ⟨↑n • ↑c, MilnorFibres.MarkedFaceText.actN._proof_2 H n c⟩,
    mul_smul := MilnorFibres.MarkedFaceText.actN._proof_3 H, one_smul := MilnorFibres.MarkedFaceText.actN._proof_4 H }
```

Uses: [`MilnorFibres.MarkedFaceText.FixS`](#def-milnorfibres-markedfacetext-fixs), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

### File `MilnorFibres/ShortProofs/NoSymmetricForm.lean`

<a id="def-milnorfibres-nosymmetricform-isreal"></a>
**`MilnorFibres.NoSymmetricForm.IsReal`** (line 25). There is a basis in which all matrices are real.

```lean
def MilnorFibres.NoSymmetricForm.IsReal.{u_1, u_2} : {G : Type u_1} →
  {V : Type u_2} →
    [inst : Group G] → [inst_1 : AddCommGroup V] → [inst_2 : _root_.Module ℂ V] → Representation ℂ G V → Prop :=
fun {G : Type u_1} {V : Type u_2} [Group G] [AddCommGroup V] [_root_.Module ℂ V] (ρ : Representation ℂ G V) ↦
  ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ V), ∀ (g : G) (i j : Fin n), ((b.repr ((ρ g) (b j))) i).im = 0
```

<a id="def-milnorfibres-nosymmetricform-irr"></a>
**`MilnorFibres.NoSymmetricForm.Irr`** (line 29). A stable subspace is `0` or `V`.

```lean
def MilnorFibres.NoSymmetricForm.Irr.{u_1, u_2} : {G : Type u_1} →
  {V : Type u_2} →
    [inst : Group G] → [inst_1 : AddCommGroup V] → [inst_2 : _root_.Module ℂ V] → Representation ℂ G V → Prop :=
fun {G : Type u_1} {V : Type u_2} [Group G] [AddCommGroup V] [_root_.Module ℂ V] (ρ : Representation ℂ G V) ↦
  Nontrivial V ∧ ∀ (U : Submodule ℂ V), (∀ (g : G), ∀ x ∈ U, (ρ g) x ∈ U) → U = ⊥ ∨ U = ⊤
```

### File `MilnorFibres/ShortProofs/OddFormula.lean`

<a id="def-milnorfibres-oddformula-formula"></a>
**`MilnorFibres.OddFormula.Formula`** (line 35). There is a period map, and for the cone of each period map the four parts of Theorem 4.1 hold.

```lean
def MilnorFibres.OddFormula.Formula : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → ℕ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  ∃! st : B → B,
    (∀ (i : B),
        ((F16.CoxeterSystem.geometricRepresentation cs) (FUSSPL.Fw χ ↑χ.order)) (F16.simpleRoot i) =
          -F16.simpleRoot (st i)) ∧
      (∃ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ) ∧
        ∀ (R : ↑(CLCHART.Reg cs) → Set ((B → ℂ) → ℂ)) (Ψ : CLCHART.VC cs ≃ₜ CLCHART.VC cs),
          MilnorFibres.PeriodStages.IsPeriodMap cs χ st m R Ψ → MilnorFibres.CriterionPrinted.Parts cs χ st m Ψ
```

Uses: [`MilnorFibres.CriterionPrinted.Parts`](VERIFY.md#def-milnorfibres-criterionprinted-parts), [`CLCHART.Reg`](VERIFY.md#def-clchart-reg), [`MilnorFibres.PeriodStages.IsPeriodMap`](VERIFY.md#def-milnorfibres-periodstages-isperiodmap), [`FUSSPL.Fw`](VERIFY.md#def-fusspl-fw), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

### File `MilnorFibres/ShortProofs/OnePolytope.lean`

<a id="def-milnorfibres-onepolytope-clauses"></a>
**`MilnorFibres.OnePolytope.Clauses`** (line 45). The clauses of Example 10.4 for the polytope `P` with the vertex list `v` and the isomorphism `s : G ≃ Aut(P)`; `Cx X` says that the space `X` with an action of `G` is equivariantly homotopy equivalent to the complex.

```lean
def MilnorFibres.OnePolytope.Clauses : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {a b : B} →
              (∀ (i : B), i = a ∨ i = b) →
                a ≠ b →
                  (cs : CoxeterSystem M W) →
                    (D : ℕ) →
                      ℕ →
                        ((X : Type) → [TopologicalSpace X] → [MulAction (MILROT.GG cs D) X] → Prop) →
                          {V : Type} →
                            [Fintype V] → (v : V → Fin 4 → ℝ) → MILROT.GG cs D ≃* ↥(PT4.Grp.combAut v) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {a b : B}
    (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W) (D N : ℕ)
    (Cx : (X : Type) → [TopologicalSpace X] → [MulAction (MILROT.GG cs D) X] → Prop) {V : Type} [Fintype V]
    (v : V → Fin 4 → ℝ) (s : MILROT.GG cs D ≃* ↥(PT4.Grp.combAut v)) ↦
  Nat.card ↥(PT4.Grp.combAut v) = 48 ∧
    (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs D Q) ∧
      (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q),
          ∃ (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev), ∀ (g : MILROT.GG cs D) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
        (MilnorFibres.GenusOfSurface.DegreeGenus →
            ∃ (j : PT4.G.Cls v → MilnorFibres.GenusOfSurface.Plane),
              Topology.IsEmbedding j ∧
                (∃ (A : ChartedSpace ℂ ↑(closure (Set.range j))),
                    MilnorFibres.ClosedSurface.IsClosedRiemannSurface (↑(closure (Set.range j))) A) ∧
                  MilnorFibres.GenusOfSurface.HasGenus (↑(closure (Set.range j))) 21 ∧
                    Set.range j = closure (Set.range j) \ MilnorFibres.GenusOfSurface.infinity ∧
                      (closure (Set.range j) ∩ MilnorFibres.GenusOfSurface.infinity).ncard = 8) ∧
          Cx (PT4.G.Cls v) ∧
            (∃ (hQ : MILROT.IsGood cs D (MilnorFibres.TypeATwo.Q0 a b)) (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev) (E :
                PT4.G.Cls0 v ≃ₜ MilnorFibres.SphereQuotient.SQ hB hab cs MilnorFibres.RankTwoQuotient.Zerᶜ),
                (∀ (g : MILROT.GG cs D) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
                  ∀ (w : PT4.G.Real v),
                    ∃ (t : ↑MilnorFibres.RankTwoQuotient.Zerᶜ),
                      ↑t =
                          ↑(((MilnorFibres.TypeATwo.T hB hab) ↑(Θ (PT4.G.cl w))).1 /
                              ((MilnorFibres.TypeATwo.T hB hab) ↑(Θ (PT4.G.cl w))).2) ∧
                        E (PT4.G.cl0 w) =
                          Quot.mk (fun (s s' : ↑MilnorFibres.RankTwoQuotient.Zerᶜ) ↦ ∃ (w : W), SMul.smul w ↑s = ↑s')
                            t) ∧
              Nonempty (PT4.G.Cls0 v ≃ₜ MilnorFibres.TypeATwo.Ann) ∧
                (∀ (H : Subgroup (MILROT.GG cs D)),
                    H ≠ ⊥ →
                      ((∃ (c : PT4.G.Cls v), ∀ h ∈ H, s h • c = c) ↔
                        ∃ (r : W) (ζ : ↥(rootsOfUnity D ℂ)),
                          cs.IsReflection r ∧ (↑↑ζ = 1 ∨ ↑↑ζ = -1) ∧ H = Subgroup.zpowers (CONN.gw cs D r ζ))) ∧
                  {H : Subgroup (MILROT.GG cs D) | H ≠ ⊥ ∧ ∃ (c : PT4.G.Cls v), ∀ h ∈ H, s h • c = c}.ncard = 6 ∧
                    ∀ (r : W) (ζ : ↥(rootsOfUnity D ℂ)),
                      cs.IsReflection r →
                        ↑↑ζ = 1 ∨ ↑↑ζ = -1 →
                          ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q) (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev),
                            (∀ (g : MILROT.GG cs D) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) →
                              (∃ (y : B → ℂ),
                                  y ≠ 0 ∧
                                    (∀ (z : B → ℂ), CONN.gw cs D r ζ • z = z ↔ ∃ (c : ℂ), z = c • y) ∧
                                      ∀ (c : ℂ), (MvPolynomial.eval (c • y)) Q = c ^ 8) ∧
                                Nat.card { y : ↥hQ.Lev // CONN.gw cs D r ζ • y = y } = 8 ∧
                                  (∀ (g : MILROT.GG cs D),
                                      g ∈ Subgroup.normalizer ↑(Subgroup.zpowers (CONN.gw cs D r ζ)) ↔
                                        g.1 = 1 ∨ g.1 = r) ∧
                                    Nat.card ↥(Subgroup.normalizer ↑(Subgroup.zpowers (CONN.gw cs D r ζ))) = 16 ∧
                                      (∀ (y y' : ↥hQ.Lev),
                                          CONN.gw cs D r ζ • y = y →
                                            CONN.gw cs D r ζ • y' = y' →
                                              ∃ g ∈ Subgroup.normalizer ↑(Subgroup.zpowers (CONN.gw cs D r ζ)),
                                                g • y = y') ∧
                                        ∃ (V' : Type) (x : Fintype V') (v' : V' → Fin 5 → ℝ) (e : V → V') (res :
                                          PT4.G.Cls v' → PT4.G.Cls v),
                                          N < Fintype.card V' ∧
                                            PU6.IsPolytope v' ∧
                                              PT4.Mp.IsRes v v' e res ∧
                                                Nat.card ↥(PT4.Grp.combAut v') = 16 ∧
                                                  Nat.card (PT4.G.Cls v') = 8 ∧
                                                    Nat.card (PT4.G.Cls0 v') = 1 ∧
                                                      Function.Injective res ∧
                                                        (fun (c : PT4.G.Cls v') ↦ Θ (res c)) '' Set.univ =
                                                          {y : ↥hQ.Lev | CONN.gw cs D r ζ • y = y}
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`MilnorFibres.RankTwoQuotient.Zer`](#def-milnorfibres-ranktwoquotient-zer), [`MilnorFibres.GenusOfSurface.HasGenus`](#def-milnorfibres-genusofsurface-hasgenus), [`MilnorFibres.ClosedSurface.IsClosedRiemannSurface`](#def-milnorfibres-closedsurface-isclosedriemannsurface), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`MilnorFibres.GenusOfSurface.infinity`](#def-milnorfibres-genusofsurface-infinity), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres), [`PT4.G.Cls0`](VERIFY.md#def-pt4-g-cls0), [`MilnorFibres.GenusOfSurface.DegreeGenus`](#def-milnorfibres-genusofsurface-degreegenus), [`PT4.G.Real`](VERIFY.md#def-pt4-g-real), [`PT4.G.instTopologicalSpaceCls0`](VERIFY.md#def-pt4-g-insttopologicalspacecls0), [`PT4.G.cl0`](VERIFY.md#def-pt4-g-cl0), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`CONN.viaS`](VERIFY.md#def-conn-vias), [`MilnorFibres.SphereQuotient.SQ`](#def-milnorfibres-spherequotient-sq), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MilnorFibres.SphereQuotient.sphereAct`](#def-milnorfibres-spherequotient-sphereact), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MilnorFibres.TypeATwo.Ann`](#def-milnorfibres-typeatwo-ann), [`MilnorFibres.TypeATwo.Q0`](#def-milnorfibres-typeatwo-q0), [`MilnorFibres.TypeATwo.T`](#def-milnorfibres-typeatwo-t), [`PT4.G.cl`](VERIFY.md#def-pt4-g-cl), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`CONN.gw`](VERIFY.md#def-conn-gw), [`MilnorFibres.GenusOfSurface.Plane`](#def-milnorfibres-genusofsurface-plane), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope).

### File `MilnorFibres/ShortProofs/ParkingRemark.lean`

<a id="def-milnorfibres-parkingremark-qf"></a>
**`MilnorFibres.ParkingRemark.Qf`** (line 287). The map `q`.

```lean
@[reducible] def MilnorFibres.ParkingRemark.Qf : {B : Type} → (B → MvPolynomial B ℂ) → (B → ℂ) → B → ℂ :=
fun {B : Type} (q : B → MvPolynomial B ℂ) (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i)
```

### File `MilnorFibres/ShortProofs/PeriodCone.lean`

<a id="def-milnorfibres-periodcone-rayset"></a>
**`MilnorFibres.PeriodCone.raySet`** (line 43). Two points are on the same ray.

```lean
def MilnorFibres.PeriodCone.raySet : {G : Type} →
  [inst : Group G] →
    {Z : Type} →
      [inst_1 : NormedAddCommGroup Z] →
        [NormedSpace ℝ Z] → [inst_3 : DistribMulAction G Z] → (C : SubMulAction G Z) → Setoid ↥C :=
fun {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z]
    (C : SubMulAction G Z) ↦
  { r := fun (z z' : ↥C) ↦ ∃ (r : ℝ), 0 < r ∧ ↑z' = r • ↑z, iseqv := MilnorFibres.PeriodCone.raySet._proof_1 C }
```

<a id="def-milnorfibres-periodcone-ray"></a>
**`MilnorFibres.PeriodCone.Ray`** (line 49). The space `C / ℝ_{>0}` of the rays of `C`, with the quotient topology.

```lean
def MilnorFibres.PeriodCone.Ray : {G : Type} →
  [inst : Group G] →
    {Z : Type} →
      [inst_1 : NormedAddCommGroup Z] → [NormedSpace ℝ Z] → [inst_3 : DistribMulAction G Z] → SubMulAction G Z → Type :=
fun {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z]
    (C : SubMulAction G Z) ↦
  Quotient (MilnorFibres.PeriodCone.raySet C)
```

Uses: [`MilnorFibres.PeriodCone.raySet`](#def-milnorfibres-periodcone-rayset).

<a id="def-milnorfibres-periodcone-insttopologicalspaceray"></a>
**`MilnorFibres.PeriodCone.instTopologicalSpaceRay`** (line 51). An instance: `TopologicalSpace (MilnorFibres.PeriodCone.Ray C)`.

```lean
@[instance_reducible] def MilnorFibres.PeriodCone.instTopologicalSpaceRay : {G : Type} →
  [inst : Group G] →
    {Z : Type} →
      [inst_1 : NormedAddCommGroup Z] →
        [inst_2 : NormedSpace ℝ Z] →
          [inst_3 : DistribMulAction G Z] → (C : SubMulAction G Z) → TopologicalSpace (MilnorFibres.PeriodCone.Ray C) :=
fun {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z]
    (C : SubMulAction G Z) ↦
  { IsOpen := MilnorFibres.PeriodCone.instTopologicalSpaceRay._aux_1 C,
    isOpen_univ := MilnorFibres.PeriodCone.instTopologicalSpaceRay._proof_3 C,
    isOpen_inter := MilnorFibres.PeriodCone.instTopologicalSpaceRay._proof_4 C,
    isOpen_sUnion := MilnorFibres.PeriodCone.instTopologicalSpaceRay._proof_5 C }
```

Uses: [`MilnorFibres.PeriodCone.Ray`](#def-milnorfibres-periodcone-ray).

<a id="def-milnorfibres-periodcone-ray-mk"></a>
**`MilnorFibres.PeriodCone.Ray.mk`** (line 52). The ray of a point.

```lean
def MilnorFibres.PeriodCone.Ray.mk : {G : Type} →
  [inst : Group G] →
    {Z : Type} →
      [inst_1 : NormedAddCommGroup Z] →
        [inst_2 : NormedSpace ℝ Z] →
          [inst_3 : DistribMulAction G Z] → {C : SubMulAction G Z} → ↥C → MilnorFibres.PeriodCone.Ray C :=
fun {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z]
    {C : SubMulAction G Z} (z : ↥C) ↦
  ⟦z⟧
```

Uses: [`MilnorFibres.PeriodCone.raySet`](#def-milnorfibres-periodcone-rayset), [`MilnorFibres.PeriodCone.Ray`](#def-milnorfibres-periodcone-ray).

<a id="def-milnorfibres-periodcone-instmulactionray"></a>
**`MilnorFibres.PeriodCone.instMulActionRay`** (line 56). `G` acts on the rays.

```lean
@[instance_reducible] def MilnorFibres.PeriodCone.instMulActionRay : {G : Type} →
  [inst : Group G] →
    {Z : Type} →
      [inst_1 : NormedAddCommGroup Z] →
        [inst_2 : NormedSpace ℝ Z] →
          [inst_3 : DistribMulAction G Z] →
            [SMulCommClass G ℝ Z] → (C : SubMulAction G Z) → MulAction G (MilnorFibres.PeriodCone.Ray C) :=
fun {G : Type} [Group G] {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [DistribMulAction G Z]
    [SMulCommClass G ℝ Z] (C : SubMulAction G Z) ↦
  { smul := fun (g : G) ↦ Quotient.map (fun (z : ↥C) ↦ g • z) (MilnorFibres.PeriodCone.instMulActionRay._proof_2 C g),
    mul_smul := MilnorFibres.PeriodCone.instMulActionRay._proof_3 C,
    one_smul := MilnorFibres.PeriodCone.instMulActionRay._proof_4 C }
```

Uses: [`MilnorFibres.PeriodCone.raySet`](#def-milnorfibres-periodcone-rayset), [`MilnorFibres.PeriodCone.Ray`](#def-milnorfibres-periodcone-ray).

### File `MilnorFibres/ShortProofs/PeriodMap.lean`

<a id="def-milnorfibres-periodmap-localmodels"></a>
**`MilnorFibres.PeriodMap.LocalModels`** (line 42). **The local models of Lemma A.16.** At each point `z₀ ≠ 0` there is a holomorphic chart `φ` that commutes with the stabiliser of `z₀`, whose value at `z₀` has no larger stabiliser, and in which the flat charts are affine functions of a frame of flat functions.

```lean
def MilnorFibres.PeriodMap.LocalModels : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        [Finite W] →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs → (B → B) → ℕ → Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)) → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (𝒜 : Set (OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ))) ↦
  ∀ (z₀ : (B →₀ ℝ) × (B →₀ ℝ)),
    z₀ ≠ 0 →
      ∃ φ ∈ 𝒜,
        z₀ ∈ φ.source ∧
          (∀ (w : W),
              (FUSSRAY.wL cs w) z₀ = z₀ →
                ∀ᶠ (z : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z₀, ↑φ ((FUSSRAY.wL cs w) z) = (LINEZ.gC cs w) (↑φ z)) ∧
            (∀ (w : W), (LINEZ.gC cs w) (↑φ z₀) = ↑φ z₀ → (FUSSRAY.wL cs w) z₀ = z₀) ∧
              ∀ (c : OpenPartialHomeomorph ((B →₀ ℝ) × (B →₀ ℝ)) (B → ℂ)),
                PLZ5.FlatCh cs χ st m c →
                  ∀ z ∈ c.source,
                    z ∈ φ.source →
                      ∃ (G : (B → ℂ) → B → ℂ),
                        ENDN.IsFramem cs χ m G (↑φ z) ∧
                          ∃ (L : Matrix B B ℂ) (L' : Matrix B B ℂ) (b : B → ℂ) (b' : B → ℂ),
                            (∀ᶠ (y : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z, ↑c y = L.mulVec (G (↑φ y)) + b) ∧
                              ∀ᶠ (y : (B →₀ ℝ) × (B →₀ ℝ)) in nhds z, G (↑φ y) = L'.mulVec (↑c y) + b'
```

Uses: [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`ENDN.IsFramem`](VERIFY-DEFINITIONS.md#def-endn-isframem), [`FUSSRAY.wL`](VERIFY.md#def-fussray-wl), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.FlatCh`](VERIFY-DEFINITIONS.md#def-plz5-flatch).

### File `MilnorFibres/ShortProofs/PeriodStages.lean`

<a id="def-milnorfibres-periodstages-conj"></a>
**`MilnorFibres.PeriodStages.Conj`** (line 94). The text of Proposition 6.6 for the cone `KC` of the map `Φ'`; the action of `W × Dih` on `V_ℂ` exists and is unique, and so does the one on the complex, for both signs of the rotation.

```lean
def MilnorFibres.PeriodStages.Conj : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  (∃! AC : MulAction (PLDIH.DG cs (m * χ.order + 2)) (B → ℂ), PLDIH.IsCj cs (m * χ.order + 2) AC) ∧
    (∀ (s : Bool), ∃! a : MulAction (PLDIH.DG cs (m * χ.order + 2)) (MILROT.VT χ m), PLDIH.IsDih χ m s a) ∧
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

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`PLDIH.IsCj`](VERIFY.md#def-pldih-iscj), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`PLDIH.IsDih`](VERIFY.md#def-pldih-isdih), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.instDecidableEqVT`](VERIFY.md#def-milrot-instdecidableeqvt), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`SETCMP.KC`](VERIFY.md#def-setcmp-kc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`N3REC.ractR`](VERIFY.md#def-n3rec-ractr), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`PLDIH.DG`](VERIFY.md#def-pldih-dg), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-periodstages-onezero"></a>
**`MilnorFibres.PeriodStages.OneZero`** (line 132). The text of Lemma 7.3 for the cone of the map `Φ'`: each model `E` of `V_ℂ`, each `H` with `dim E_H = 2`.

```lean
def MilnorFibres.PeriodStages.OneZero : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  ∀ (E : Type) [inst_4 : NormedAddCommGroup E] [inst_5 : InnerProductSpace ℂ E] [inst_6 : FiniteDimensional ℂ E]
    [inst_7 : DistribMulAction (Fr1G3.GD χ m) E] [inst_8 : N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E),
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

Uses: [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1Pl.Uc`](VERIFY-DEFINITIONS.md#def-fr1pl-uc), [`Z3Planes.Face`](VERIFY-DEFINITIONS.md#def-z3planes-face), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`Fr1G3.ds`](#def-fr1g3-ds), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`Fr1Pl.Kp`](VERIFY-DEFINITIONS.md#def-fr1pl-kp), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-periodstages-special"></a>
**`MilnorFibres.PeriodStages.Special`** (line 149). The text of Lemma 7.4 for the cone of the map `Φ'`.

```lean
def MilnorFibres.PeriodStages.Special : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  ∀ (E : Type) [inst_4 : NormedAddCommGroup E] [inst_5 : InnerProductSpace ℂ E] [inst_6 : FiniteDimensional ℂ E]
    [inst_7 : DistribMulAction (Fr1G3.GD χ m) E] [inst_8 : N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E),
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
                    N3RATL.PolF (m * χ.order + 2) g →
                      g ⟨x, MilnorFibres.PeriodStages.Special._proof_2 cs χ m E H x hs⟩ = 0)
```

Uses: [`N3REC.Nm`](VERIFY-DEFINITIONS.md#def-n3rec-nm), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.Closed`](#def-fr1g3-closed), [`Z3Planes.InX`](VERIFY-DEFINITIONS.md#def-z3planes-inx), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`N3RATL.ehDist`](VERIFY-DEFINITIONS.md#def-n3ratl-ehdist), [`Fr1G3.dm`](#def-fr1g3-dm), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Z3Planes.SpL`](VERIFY-DEFINITIONS.md#def-z3planes-spl), [`N3REC.Nq`](VERIFY-DEFINITIONS.md#def-n3rec-nq), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-periodstages-planestage"></a>
**`MilnorFibres.PeriodStages.PlaneStage`** (line 160). The text of Lemma 7.6 for the cone of the map `Φ'`.

```lean
def MilnorFibres.PeriodStages.PlaneStage : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → CLCHART.VC cs ≃ₜ CLCHART.VC cs → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) ↦
  ∀ (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)),
    Fr1G3.IsFull A →
      ∀ [inst_4 : N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)] (E : Type) [inst_5 : NormedAddCommGroup E]
        [inst_6 : InnerProductSpace ℂ E] [inst_7 : FiniteDimensional ℂ E] [inst_8 : DistribMulAction (Fr1G3.GD χ m) E]
        [inst_9 : N3RATL.UA (Fr1G3.GD χ m) E] (L : ROTHOM.VC B ≃ₗ[ℂ] E),
        Fr1G3.IsVC L →
          ∀ (f : E → ℂ) [inst_10 : N3RATL.Iv (Fr1G3.GD χ m) f],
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

Uses: [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`N3RATL.lvAct`](VERIFY.md#def-n3ratl-lvact), [`Fr1G3.instFintypeVA`](VERIFY.md#def-fr1g3-instfintypeva), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`Fr1G3.Closed`](#def-fr1g3-closed), [`AbstractSimplicialComplex.instTopologicalSpaceRealization`](#def-abstractsimplicialcomplex-insttopologicalspacerealization), [`Z3Planes.InX`](VERIFY-DEFINITIONS.md#def-z3planes-inx), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`N3REC.ChC`](VERIFY-DEFINITIONS.md#def-n3rec-chc), [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3RATL.instTopologicalSpaceLv`](VERIFY.md#def-n3ratl-insttopologicalspacelv), [`Fr1G3.dm`](#def-fr1g3-dm), [`N3RATL.Lv`](VERIFY.md#def-n3ratl-lv), [`N3RATL.Iv`](VERIFY.md#def-n3ratl-iv), [`N3RATL.EH`](VERIFY-DEFINITIONS.md#def-n3ratl-eh), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Z3Stage.StP`](VERIFY-DEFINITIONS.md#def-z3stage-stp), [`N3RATL.PolF`](VERIFY.md#def-n3ratl-polf), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`N3REC.ractO`](VERIFY-DEFINITIONS.md#def-n3rec-racto), [`Fr1G3.Xc`](#def-fr1g3-xc), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`Z3Planes.SpL`](VERIFY-DEFINITIONS.md#def-z3planes-spl), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order).

<a id="def-milnorfibres-periodstages-models"></a>
**`MilnorFibres.PeriodStages.Models`** (line 173). The objects over which Lemmas 7.3, 7.4 and 7.6 quantify exist: a unitary model `E` of `V_ℂ`, and the action `A` of the group on the vertices, which keeps the faces.

```lean
def MilnorFibres.PeriodStages.Models : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → [Finite W] → (cs : CoxeterSystem M W) → F16.Bicolouring cs → (B → B) → ℕ → Prop :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) ↦
  (∃ (E : Type) (x : NormedAddCommGroup E) (x_1 : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E) (x_3 :
      DistribMulAction (Fr1G3.GD χ m) E) (_ : N3RATL.UA (Fr1G3.GD χ m) E) (L : ROTHOM.VC B ≃ₗ[ℂ] E), Fr1G3.IsVC L) ∧
    ∃ (A : Fr1G3.GD χ m →* Equiv.Perm (N3Cor.Vx cs χ m)), Fr1G3.IsFull A ∧ N3REC.GInv (Fr1G3.GD χ m) (Fr1G3.KA A)
```

Uses: [`Fr1G3.VA`](VERIFY.md#def-fr1g3-va), [`Fr1G3.instDecidableEqVA`](VERIFY.md#def-fr1g3-instdecidableeqva), [`ROTHOM.VC`](VERIFY.md#def-rothom-vc), [`Fr1G3.IsFull`](VERIFY.md#def-fr1g3-isfull), [`Fr1G3.instMulActionGDVA`](VERIFY.md#def-fr1g3-instmulactiongdva), [`Fr1G3.IsVC`](VERIFY.md#def-fr1g3-isvc), [`Fr1G3.KA`](VERIFY.md#def-fr1g3-ka), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`N3RATL.UA`](VERIFY.md#def-n3ratl-ua), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`Fr1G3.dg`](VERIFY.md#def-fr1g3-dg), [`Fr1G3.GD`](VERIFY.md#def-fr1g3-gd), [`N3Cor.Vx`](VERIFY.md#def-n3cor-vx).

### File `MilnorFibres/ShortProofs/PlaneFaces.lean`

<a id="def-milnorfibres-planegraph-pface"></a>
**`MilnorFibres.PlaneGraph.PFace`** (line 31). The faces of a set: the components of its complement.

```lean
def MilnorFibres.PlaneGraph.PFace : {T : Type} → [TopologicalSpace T] → Set T → Set (Set T) :=
fun {T : Type} [TopologicalSpace T] (X : Set T) ↦ {C : Set T | ∃ l ∈ Xᶜ, C = connectedComponentIn Xᶜ l}
```

<a id="def-milnorfibres-planegraph-discface"></a>
**`MilnorFibres.PlaneGraph.DiscFace`** (line 34). The face `F` of the graph with the vertices `a` and the edges `b` is an open disc, and its boundary is a closed walk.

```lean
def MilnorFibres.PlaneGraph.DiscFace : {T : Type} →
  [TopologicalSpace T] → Set T → {v e : ℕ} → (Fin v → T) → (Fin e → ℝ → T) → Prop :=
fun {T : Type} [TopologicalSpace T] (F : Set T) {v e : ℕ} (a : Fin v → T) (b : Fin e → ℝ → T) ↦
  ∃ (f : ℂ → T),
    ContinuousOn f (Metric.closedBall 0 1) ∧
      f '' Metric.closedBall 0 1 = closure F ∧
        f '' Metric.ball 0 1 = F ∧
          (Topology.IsEmbedding fun (z : ↑(Metric.ball 0 1)) ↦ f ↑z) ∧
            ∃ (n : ℕ) (t : ℕ → ℝ),
              t 0 = 0 ∧
                t n = 2 * Real.pi ∧
                  ∀ k < n,
                    t k < t (k + 1) ∧
                      ((∃ (j : Fin e) (φ : ℝ → ℝ),
                          ContinuousOn φ (Set.Icc (t k) (t (k + 1))) ∧
                            Set.BijOn φ (Set.Icc (t k) (t (k + 1))) (Set.Icc (-1) 1) ∧
                              ∀ s ∈ Set.Icc (t k) (t (k + 1)), f (Complex.exp (↑s * Complex.I)) = b j (φ s)) ∨
                        ∃ (i : Fin v), ∀ s ∈ Set.Icc (t k) (t (k + 1)), f (Complex.exp (↑s * Complex.I)) = a i)
```

<a id="def-milnorfibres-planegraph-schoenfliesfaces"></a>
**`MilnorFibres.PlaneGraph.SchoenfliesFaces`** (line 42). **cited**: the faces of a connected finite graph in the sphere `ℙ(V)` are open discs with closed walks as boundaries (Schoenflies; Mohar and Thomassen, Graphs on Surfaces, 2001, Chapter 2).

```lean
def MilnorFibres.PlaneGraph.SchoenfliesFaces : (V : Type) → [inst : NormedAddCommGroup V] → [NormedSpace ℂ V] → Prop :=
fun (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] ↦
  Module.finrank ℂ V = 2 →
    ∀ (X : Set (Projectivization ℂ V)) (v e : ℕ) (a : Fin v → Projectivization ℂ V)
      (b : Fin e → ℝ → Projectivization ℂ V),
      MilnorFibres.PlaneGraph.IsGr X a b →
        IsConnected X → ∀ F ∈ MilnorFibres.PlaneGraph.PFace X, MilnorFibres.PlaneGraph.DiscFace F a b
```

Uses: [`MilnorFibres.PlaneGraph.DiscFace`](#def-milnorfibres-planegraph-discface), [`MilnorFibres.PlaneGraph.IsGr`](#def-milnorfibres-planegraph-isgr), [`MilnorFibres.PlaneGraph.PFace`](#def-milnorfibres-planegraph-pface).

### File `MilnorFibres/ShortProofs/PlaneGraph.lean`

<a id="def-milnorfibres-planegraph-lines"></a>
**`MilnorFibres.PlaneGraph.Lines`** (line 164). The lines of a complex vector space that contain a point of `K`.

```lean
def MilnorFibres.PlaneGraph.Lines : {V : Type} →
  [inst : AddCommGroup V] → [inst_1 : _root_.Module ℂ V] → Set V → Set (Projectivization ℂ V) :=
fun {V : Type} [AddCommGroup V] [_root_.Module ℂ V] (K : Set V) ↦
  {l : Projectivization ℂ V | ∃ x ∈ K, ∃ (h : x ≠ 0), l = Projectivization.mk ℂ x h}
```

### File `MilnorFibres/ShortProofs/PreimageOfSphere.lean`

<a id="def-milnorfibres-preimageofsphere-zr"></a>
**`MilnorFibres.PreimageOfSphere.Zr`** (line 34). The inverse image `Z_r` of the unit sphere of `V` under the iterate `q^r`.

```lean
def MilnorFibres.PreimageOfSphere.Zr : {B : Type} →
  [Fintype B] → CoxeterMatrix B → (B → MvPolynomial B ℂ) → ℕ → Set (B → ℂ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) (q : B → MvPolynomial B ℂ) (r : ℕ) ↦
  {z : B → ℂ |
    (∀ (i : B), ((fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))^[r] z i).im = 0) ∧
      ∑ i : B,
          ∑ j : B,
            ↑(((F16.CoxeterMatrix.geometricForm M) (F16.simpleRoot i)) (F16.simpleRoot j)) *
                (fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))^[r] z i *
              (fun (z : B → ℂ) (i : B) ↦ (MvPolynomial.eval z) (q i))^[r] z j =
        1}
```

Uses: [`F16.CoxeterMatrix.geometricForm`](VERIFY.md#def-f16-coxetermatrix-geometricform), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot).

### File `MilnorFibres/ShortProofs/ProjectiveComplement.lean`

<a id="def-projq-mu"></a>
**`PROJQ.mu`** (line 42). The element `(1, ζ)`.

```lean
def PROJQ.mu : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {D : ℕ} → (cs : CoxeterSystem M W) → ↥(rootsOfUnity D ℂ) → MILROT.GG cs D :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {D : ℕ} (cs : CoxeterSystem M W) (ζ : ↥(rootsOfUnity D ℂ)) ↦ (1, ζ)
```

Uses: [`MILROT.GG`](VERIFY.md#def-milrot-gg).

<a id="def-projq-qm"></a>
**`PROJQ.QM`** (line 46). The space `X/μ_D` with the quotient topology, for a space `X` with an action of `W × μ_D`.

```lean
@[reducible] def PROJQ.QM : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → (cs : CoxeterSystem M W) → (D : ℕ) → (X : Type) → [MulAction (MILROT.GG cs D) X] → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) (X : Type)
    [MulAction (MILROT.GG cs D) X] ↦
  Quot fun (x y : X) ↦ ∃ (ζ : ↥(rootsOfUnity D ℂ)), PROJQ.mu cs ζ • x = y
```

Uses: [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`PROJQ.mu`](#def-projq-mu), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg).

<a id="def-projq-wo"></a>
**`PROJQ.wo`** (line 48). The element `(w, 1)`.

```lean
def PROJQ.wo : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → (D : ℕ) → W → MILROT.GG cs D :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) (w : W) ↦ (w, 1)
```

Uses: [`MILROT.GG`](VERIFY.md#def-milrot-gg).

<a id="def-projq-wact"></a>
**`PROJQ.wAct`** (line 50). `W` acts on `X/μ_D` by `w [x] = [(w, 1) x]`.

```lean
@[instance_reducible] def PROJQ.wAct : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              {D : ℕ} → (X : Type) → [inst_2 : MulAction (MILROT.GG cs D) X] → MulAction W (PROJQ.QM cs D X) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}
    (X : Type) [MulAction (MILROT.GG cs D) X] ↦
  {
    smul := fun (w : W) ↦
      Quot.lift
        (fun (x : X) ↦
          Quot.mk (fun (x y : X) ↦ ∃ (ζ : ↥(rootsOfUnity D ℂ)), PROJQ.mu cs ζ • x = y) (PROJQ.wo cs D w • x))
        (PROJQ.wAct._proof_1 X w),
    mul_smul := PROJQ.wAct._proof_2 X, one_smul := PROJQ.wAct._proof_3 X }
```

Uses: [`PROJQ.QM`](#def-projq-qm), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`PROJQ.mu`](#def-projq-mu), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`PROJQ.wo`](#def-projq-wo).

<a id="def-projq-nz"></a>
**`PROJQ.NZ`** (line 91). The points `z` of `V_C` with `Q z ≠ 0`.

```lean
@[reducible] def PROJQ.NZ : {B : Type} → MvPolynomial B ℂ → Type :=
fun {B : Type} (Q : MvPolynomial B ℂ) ↦ { z : B → ℂ // (MvPolynomial.eval z) Q ≠ 0 }
```

<a id="def-projq-pc"></a>
**`PROJQ.PC`** (line 93). The complement of `{Q = 0}` in the projective space of `V_C`: the lines `ℂ z` with `Q z ≠ 0`, with the quotient topology.

```lean
@[reducible] def PROJQ.PC : {B : Type} → MvPolynomial B ℂ → Type :=
fun {B : Type} (Q : MvPolynomial B ℂ) ↦ Quot fun (x y : PROJQ.NZ Q) ↦ ∃ (t : ℂ), t ≠ 0 ∧ t • ↑x = ↑y
```

Uses: [`PROJQ.NZ`](#def-projq-nz).

<a id="def-projq-pact"></a>
**`PROJQ.pAct`** (line 110). `W` acts on the complement by `w [z] = [w z]`.

```lean
@[instance_reducible] def PROJQ.pAct : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              {D : ℕ} → {Q : MvPolynomial B ℂ} → MILROT.IsGood cs D Q → MulAction W (PROJQ.PC Q) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}
    {Q : MvPolynomial B ℂ} (hQ : MILROT.IsGood cs D Q) ↦
  {
    smul := fun (w : W) ↦
      Quot.lift
        (fun (x : PROJQ.NZ Q) ↦
          Quot.mk (fun (x y : PROJQ.NZ Q) ↦ ∃ (t : ℂ), t ≠ 0 ∧ t • ↑x = ↑y)
            ⟨(LINEZ.gC cs w) ↑x, PROJQ.pAct._proof_1 hQ w x⟩)
        (PROJQ.pAct._proof_2 hQ w),
    mul_smul := PROJQ.pAct._proof_3 hQ, one_smul := PROJQ.pAct._proof_4 hQ }
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`PROJQ.NZ`](#def-projq-nz), [`PROJQ.PC`](#def-projq-pc), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood).

### File `MilnorFibres/ShortProofs/PuncturedSurface.lean`

<a id="def-milnorfibres-puncturedsurface-nd"></a>
**`MilnorFibres.PuncturedSurface.nd`** (line 58). The numbering of the two nodes.

```lean
def MilnorFibres.PuncturedSurface.nd : {B : Type} →
  [DecidableEq B] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → B ≃ Fin 2 :=
fun {B : Type} [DecidableEq B] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) ↦
  { toFun := fun (i : B) ↦ if i = a then 0 else 1, invFun := fun (j : Fin 2) ↦ if j = 0 then a else b,
    left_inv := MilnorFibres.PuncturedSurface.nd._proof_2 hB hab,
    right_inv := MilnorFibres.PuncturedSurface.nd._proof_3 hab }
```

### File `MilnorFibres/ShortProofs/QuadricCotangent.lean`

<a id="def-milnorfibres-quadriccotangent-quad"></a>
**`MilnorFibres.QuadricCotangent.Quad`** (line 26). The quadric `⟨y,y⟩ = 1`, with `y = a + i b`.

```lean
def MilnorFibres.QuadricCotangent.Quad.{u_2} : (V : Type u_2) →
  [inst : NormedAddCommGroup V] → [InnerProductSpace ℝ V] → Set (V × V) :=
fun (V : Type u_2) [NormedAddCommGroup V] [InnerProductSpace ℝ V] ↦
  {y : V × V | ‖y.1‖ ^ 2 - ‖y.2‖ ^ 2 = 1 ∧ inner ℝ y.1 y.2 = 0}
```

<a id="def-milnorfibres-quadriccotangent-cot"></a>
**`MilnorFibres.QuadricCotangent.CoT`** (line 28). The cotangent bundle of the unit sphere of `V`.

```lean
def MilnorFibres.QuadricCotangent.CoT.{u_2} : (V : Type u_2) →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → Set (V × (V →L[ℝ] ℝ)) :=
fun (V : Type u_2) [NormedAddCommGroup V] [InnerProductSpace ℝ V] ↦ {p : V × (V →L[ℝ] ℝ) | ‖p.1‖ = 1 ∧ p.2 p.1 = 0}
```

<a id="def-milnorfibres-quadriccotangent-tocot"></a>
**`MilnorFibres.QuadricCotangent.toCoT`** (line 64). The map `(a, b) ↦ (a/|a|, ⟨b, ·⟩)`.

```lean
def MilnorFibres.QuadricCotangent.toCoT.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] → [inst_1 : InnerProductSpace ℝ V] → V × V → V × (V →L[ℝ] ℝ) :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (y : V × V) ↦ (‖y.1‖⁻¹ • y.1, (innerSL ℝ) y.2)
```

<a id="def-milnorfibres-quadriccotangent-ofcot"></a>
**`MilnorFibres.QuadricCotangent.ofCoT`** (line 66). The map `(u, ⟨v, ·⟩) ↦ (√(1+|v|²) u, v)`.

```lean
def MilnorFibres.QuadricCotangent.ofCoT.{u_1} : {V : Type u_1} →
  [inst : NormedAddCommGroup V] →
    [inst_1 : InnerProductSpace ℝ V] → [FiniteDimensional ℝ V] → V × (V →L[ℝ] ℝ) → V × V :=
fun {V : Type u_1} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (p : V × (V →L[ℝ] ℝ)) ↦
  (√(1 + ‖(InnerProductSpace.toDual ℝ V).symm p.2‖ ^ 2) • p.1, (InnerProductSpace.toDual ℝ V).symm p.2)
```

### File `MilnorFibres/ShortProofs/QuotedCycles.lean`

<a id="def-milnorfibres-quotedcycles-crit"></a>
**`MilnorFibres.QuotedCycles.Crit`** (line 48). The vectors `x ≠ 0` whose points `[x]` are critical points of the map `[x] ↦ [f(x)]`: its differential `V/ℂx → V/ℂf(x)` at `[x]` is not surjective.

```lean
def MilnorFibres.QuotedCycles.Crit : {ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] → {f : ι → MvPolynomial ι ℂ} → {d : ℕ} → (∀ (i : ι), (f i).IsHomogeneous d) → Set (ι → ℂ) :=
fun {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ (i : ι), (f i).IsHomogeneous d) ↦
  {x : ι → ℂ | x ≠ 0 ∧ ¬Function.Surjective ⇑(MilnorFibres.EvenMapRemarks.Dq hf x)}
```

Uses: [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf), [`MilnorFibres.EvenMapRemarks.Dq`](#def-milnorfibres-evenmapremarks-dq).

<a id="def-milnorfibres-quotedcycles-postcrit"></a>
**`MilnorFibres.QuotedCycles.PostCrit`** (line 51). The vectors over the post-critical set `⋃_{j ≥ 1} F^j(C_F)` of the map `F[x] = [f(x)]`.

```lean
def MilnorFibres.QuotedCycles.PostCrit : {ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] → {f : ι → MvPolynomial ι ℂ} → {d : ℕ} → (∀ (i : ι), (f i).IsHomogeneous d) → Set (ι → ℂ) :=
fun {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ (i : ι), (f i).IsHomogeneous d) ↦
  ⋃ (j : ℕ), (MilnorFibres.EvenMapRemarks.Qf f)^[j + 1] '' MilnorFibres.QuotedCycles.Crit hf
```

Uses: [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf), [`MilnorFibres.QuotedCycles.Crit`](#def-milnorfibres-quotedcycles-crit).

<a id="def-milnorfibres-quotedcycles-pcf"></a>
**`MilnorFibres.QuotedCycles.PCF`** (line 54). `F` is post-critically finite: the post-critical set is a proper algebraic subset of the projective space, the zero set of homogeneous polynomials.

```lean
def MilnorFibres.QuotedCycles.PCF : {ι : Type} →
  [Fintype ι] → [DecidableEq ι] → {f : ι → MvPolynomial ι ℂ} → {d : ℕ} → (∀ (i : ι), (f i).IsHomogeneous d) → Prop :=
fun {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ (i : ι), (f i).IsHomogeneous d) ↦
  ∃ (S : Set (MvPolynomial ι ℂ)),
    (∀ P ∈ S, ∃ (e : ℕ), P.IsHomogeneous e) ∧
      (∃ (x : ι → ℂ), x ≠ 0 ∧ ∃ P ∈ S, (MvPolynomial.eval x) P ≠ 0) ∧
        ∀ (y : ι → ℂ), y ≠ 0 → (y ∈ MilnorFibres.QuotedCycles.PostCrit hf ↔ ∀ P ∈ S, (MvPolynomial.eval y) P = 0)
```

Uses: [`MilnorFibres.QuotedCycles.PostCrit`](#def-milnorfibres-quotedcycles-postcrit).

<a id="def-milnorfibres-quotedcycles-dcyc"></a>
**`MilnorFibres.QuotedCycles.Dcyc`** (line 66). The differential of `F^a` at the point `[p]`, where `f^a(p) = p`: the map of `V/ℂp` that `d(f^a)_p` induces.

```lean
def MilnorFibres.QuotedCycles.Dcyc : {ι : Type} →
  [Fintype ι] →
    [DecidableEq ι] →
      {f : ι → MvPolynomial ι ℂ} →
        {d : ℕ} →
          (∀ (i : ι), (f i).IsHomogeneous d) →
            {a : ℕ} → {p : ι → ℂ} → (MilnorFibres.EvenMapRemarks.Qf f)^[a] p = p → Module.End ℂ ((ι → ℂ) ⧸ ℂ ∙ p) :=
fun {ι : Type} [Fintype ι] [DecidableEq ι] {f : ι → MvPolynomial ι ℂ} {d : ℕ} (hf : ∀ (i : ι), (f i).IsHomogeneous d)
    {a : ℕ} {p : ι → ℂ} (hp : (MilnorFibres.EvenMapRemarks.Qf f)^[a] p = p) ↦
  (ℂ ∙ p).mapQ (ℂ ∙ p) (↑(fderiv ℂ (MilnorFibres.EvenMapRemarks.Qf f)^[a] p))
    (MilnorFibres.QuotedCycles.iter_span hf hp)
```

Uses: [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf).

<a id="def-milnorfibres-quotedcycles-leall"></a>
**`MilnorFibres.QuotedCycles.LeAll`** (line 70). **CITED HYPOTHESIS.** V.

```lean
def MilnorFibres.QuotedCycles.LeAll : Prop :=
∀ (ι : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] (d : ℕ) (f : ι → MvPolynomial ι ℂ)
  (hf : ∀ (i : ι), (f i).IsHomogeneous d),
  2 ≤ Fintype.card ι →
    2 ≤ d →
      (∀ (x : ι → ℂ), MilnorFibres.EvenMapRemarks.Qf f x = 0 → x = 0) →
        MilnorFibres.QuotedCycles.PCF hf →
          ∀ (a : ℕ) (p : ι → ℂ) (hp : (MilnorFibres.EvenMapRemarks.Qf f)^[a] p = p),
            1 ≤ a → p ≠ 0 → ∀ (μ : ℂ), (MilnorFibres.QuotedCycles.Dcyc hf hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖
```

Uses: [`MilnorFibres.QuotedCycles.Dcyc`](#def-milnorfibres-quotedcycles-dcyc), [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf), [`MilnorFibres.QuotedCycles.PCF`](#def-milnorfibres-quotedcycles-pcf).

<a id="def-milnorfibres-quotedcycles-leplane"></a>
**`MilnorFibres.QuotedCycles.LePlane`** (line 75). **CITED HYPOTHESIS.** V.

```lean
def MilnorFibres.QuotedCycles.LePlane : Prop :=
∀ (ι : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] (d : ℕ) (f : ι → MvPolynomial ι ℂ)
  (hf : ∀ (i : ι), (f i).IsHomogeneous d),
  Fintype.card ι = 3 →
    2 ≤ d →
      (∀ (x : ι → ℂ), MilnorFibres.EvenMapRemarks.Qf f x = 0 → x = 0) →
        MilnorFibres.QuotedCycles.PCF hf →
          ∀ (a : ℕ) (p : ι → ℂ) (hp : (MilnorFibres.EvenMapRemarks.Qf f)^[a] p = p),
            1 ≤ a → p ≠ 0 → ∀ (μ : ℂ), (MilnorFibres.QuotedCycles.Dcyc hf hp).HasEigenvalue μ → μ = 0 ∨ 1 < ‖μ‖
```

Uses: [`MilnorFibres.QuotedCycles.Dcyc`](#def-milnorfibres-quotedcycles-dcyc), [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf), [`MilnorFibres.QuotedCycles.PCF`](#def-milnorfibres-quotedcycles-pcf).

<a id="def-milnorfibres-quotedcycles-leoutside"></a>
**`MilnorFibres.QuotedCycles.LeOutside`** (line 80). **CITED HYPOTHESIS.** The same paper of Le (2022), Theorem 2: "Let `f` be a post-critically algebraic endomorphism of `CP^n` of degree `d ≥ 2` and `λ` be an eigenvalue of `f` along a periodic cycle outside the post-critical set.

```lean
def MilnorFibres.QuotedCycles.LeOutside : Prop :=
∀ (ι : Type) [inst : Fintype ι] [inst_1 : DecidableEq ι] (d : ℕ) (f : ι → MvPolynomial ι ℂ)
  (hf : ∀ (i : ι), (f i).IsHomogeneous d),
  2 ≤ Fintype.card ι →
    2 ≤ d →
      (∀ (x : ι → ℂ), MilnorFibres.EvenMapRemarks.Qf f x = 0 → x = 0) →
        MilnorFibres.QuotedCycles.PCF hf →
          ∀ (a : ℕ) (p : ι → ℂ) (hp : (MilnorFibres.EvenMapRemarks.Qf f)^[a] p = p),
            1 ≤ a →
              p ≠ 0 →
                (∀ (j : ℕ), (MilnorFibres.EvenMapRemarks.Qf f)^[j] p ∉ MilnorFibres.QuotedCycles.PostCrit hf) →
                  ∀ (μ : ℂ), (MilnorFibres.QuotedCycles.Dcyc hf hp).HasEigenvalue μ → 1 < ‖μ‖
```

Uses: [`MilnorFibres.QuotedCycles.Dcyc`](#def-milnorfibres-quotedcycles-dcyc), [`MilnorFibres.EvenMapRemarks.Qf`](#def-milnorfibres-evenmapremarks-qf), [`MilnorFibres.QuotedCycles.PostCrit`](#def-milnorfibres-quotedcycles-postcrit), [`MilnorFibres.QuotedCycles.PCF`](#def-milnorfibres-quotedcycles-pcf).

### File `MilnorFibres/ShortProofs/QuotientByW.lean`

<a id="def-milnorfibres-quotientbyw-w1"></a>
**`MilnorFibres.QuotientByW.W1`** (line 137). `W × 1` in `W × μ_D`.

```lean
def MilnorFibres.QuotientByW.W1 : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → (cs : CoxeterSystem M W) → (D : ℕ) → Subgroup (MILROT.GG cs D) :=
fun {B W : Type} {M : CoxeterMatrix B} [inst : Group W] (cs : CoxeterSystem M W) (D : ℕ) ↦
  { carrier := {g : MILROT.GG cs D | g.2 = 1}, mul_mem' := @MilnorFibres.QuotientByW.W1._proof_1 B W M inst cs D,
    one_mem' := MilnorFibres.QuotientByW.W1._proof_2 cs D,
    inv_mem' := @MilnorFibres.QuotientByW.W1._proof_3 B W M inst cs D }
```

Uses: [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg).

<a id="def-milnorfibres-quotientbyw-qw"></a>
**`MilnorFibres.QuotientByW.QW`** (line 144). The space `X/W` with the quotient topology.

```lean
@[reducible] def MilnorFibres.QuotientByW.QW : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → (cs : CoxeterSystem M W) → (D : ℕ) → (X : Type) → [MulAction (MILROT.GG cs D) X] → Type :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) (X : Type)
    [MulAction (MILROT.GG cs D) X] ↦
  Quot fun (x y : X) ↦ ∃ g ∈ MilnorFibres.QuotientByW.W1 cs D, g • x = y
```

Uses: [`MilnorFibres.QuotientByW.W1`](#def-milnorfibres-quotientbyw-w1), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg).

<a id="def-milnorfibres-quotientbyw-mu"></a>
**`MilnorFibres.QuotientByW.mu`** (line 146). The element `(1, ζ)`.

```lean
def MilnorFibres.QuotientByW.mu : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] → {D : ℕ} → (cs : CoxeterSystem M W) → ↥(rootsOfUnity D ℂ) → MILROT.GG cs D :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] {D : ℕ} (cs : CoxeterSystem M W) (ζ : ↥(rootsOfUnity D ℂ)) ↦ (1, ζ)
```

Uses: [`MILROT.GG`](VERIFY.md#def-milrot-gg).

<a id="def-milnorfibres-quotientbyw-qact"></a>
**`MilnorFibres.QuotientByW.qAct`** (line 149). `μ_D` acts on `X/W` by `ζ [x] = [(1, ζ) x]`.

```lean
@[instance_reducible] def MilnorFibres.QuotientByW.qAct : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            {cs : CoxeterSystem M W} →
              {D : ℕ} →
                (X : Type) →
                  [inst_2 : MulAction (MILROT.GG cs D) X] →
                    MulAction (↥(rootsOfUnity D ℂ)) (MilnorFibres.QuotientByW.QW cs D X) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W} {D : ℕ}
    (X : Type) [MulAction (MILROT.GG cs D) X] ↦
  {
    smul := fun (ζ : ↥(rootsOfUnity D ℂ)) ↦
      Quot.lift
        (fun (x : X) ↦
          Quot.mk (fun (x y : X) ↦ ∃ g ∈ MilnorFibres.QuotientByW.W1 cs D, g • x = y)
            (MilnorFibres.QuotientByW.mu cs ζ • x))
        (MilnorFibres.QuotientByW.qAct._proof_2 X ζ),
    mul_smul := MilnorFibres.QuotientByW.qAct._proof_3 X, one_smul := MilnorFibres.QuotientByW.qAct._proof_4 X }
```

Uses: [`MilnorFibres.QuotientByW.QW`](#def-milnorfibres-quotientbyw-qw), [`MilnorFibres.QuotientByW.W1`](#def-milnorfibres-quotientbyw-w1), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`MilnorFibres.QuotientByW.mu`](#def-milnorfibres-quotientbyw-mu).

<a id="def-milnorfibres-quotientbyw-lab"></a>
**`MilnorFibres.QuotientByW.Lab`** (line 194). The `m`-labels: the vertices of the complex of the `m`-clusters.

```lean
def MilnorFibres.QuotientByW.Lab : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} → [inst : Group W] → [Finite W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → Type :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  { a : (B →₀ ℝ) × ℕ // ∃ f ∈ P1OF.gammaP χ m, a ∈ f }
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`P1OF.gammaP`](VERIFY.md#def-p1of-gammap).

<a id="def-milnorfibres-quotientbyw-instfintypelab"></a>
**`MilnorFibres.QuotientByW.instFintypeLab`** (line 199). An instance: `Fintype (MilnorFibres.QuotientByW.Lab χ m)`.

```lean
@[instance_reducible] def MilnorFibres.QuotientByW.instFintypeLab : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} → (χ : F16.Bicolouring cs) → (m : ℕ) → Fintype (MilnorFibres.QuotientByW.Lab χ m) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Fintype.ofFinite (MilnorFibres.QuotientByW.Lab χ m)
```

Uses: [`MilnorFibres.QuotientByW.Lab`](#def-milnorfibres-quotientbyw-lab), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-milnorfibres-quotientbyw-instdecidableeqlab"></a>
**`MilnorFibres.QuotientByW.instDecidableEqLab`** (line 200). An instance: `DecidableEq (MilnorFibres.QuotientByW.Lab χ m)`.

```lean
@[instance_reducible] def MilnorFibres.QuotientByW.instDecidableEqLab : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) → (m : ℕ) → DecidableEq (MilnorFibres.QuotientByW.Lab χ m) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  Classical.decEq (MilnorFibres.QuotientByW.Lab χ m)
```

Uses: [`MilnorFibres.QuotientByW.Lab`](#def-milnorfibres-quotientbyw-lab), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

<a id="def-milnorfibres-quotientbyw-lv"></a>
**`MilnorFibres.QuotientByW.lv`** (line 201). A label as a pair (root, colour).

```lean
def MilnorFibres.QuotientByW.lv : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        [inst_2 : Finite W] →
          {cs : CoxeterSystem M W} →
            (χ : F16.Bicolouring cs) → (m : ℕ) → MilnorFibres.QuotientByW.Lab χ m → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) (a : MilnorFibres.QuotientByW.Lab χ m) ↦
  ↑a
```

Uses: [`MilnorFibres.QuotientByW.Lab`](#def-milnorfibres-quotientbyw-lab), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`P1OF.gammaP`](VERIFY.md#def-p1of-gammap).

<a id="def-milnorfibres-quotientbyw-clus"></a>
**`MilnorFibres.QuotientByW.Clus`** (line 203). The generalized cluster complex on the `m`-labels: its facets are the `m`-clusters.

```lean
def MilnorFibres.QuotientByW.Clus : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) → (m : ℕ) → Finset (Finset (MilnorFibres.QuotientByW.Lab χ m)) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) (m : ℕ) ↦
  {s : Finset (MilnorFibres.QuotientByW.Lab χ m) | Finset.image (MilnorFibres.QuotientByW.lv χ m) s ∈ P1OF.gammaP χ m}
```

Uses: [`MilnorFibres.QuotientByW.lv`](#def-milnorfibres-quotientbyw-lv), [`MilnorFibres.QuotientByW.Lab`](#def-milnorfibres-quotientbyw-lab), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MilnorFibres.QuotientByW.instFintypeLab`](#def-milnorfibres-quotientbyw-instfintypelab), [`P1OF.gammaP`](VERIFY.md#def-p1of-gammap).

<a id="def-milnorfibres-quotientbyw-lab-2"></a>
**`MilnorFibres.QuotientByW.lab`** (line 256). The `m`-label of a vertex.

```lean
def MilnorFibres.QuotientByW.lab : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              {χ : F16.Bicolouring cs} → {m : ℕ} → MILROT.VT χ m → MilnorFibres.QuotientByW.Lab χ m :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    {χ : F16.Bicolouring cs} {m : ℕ} (v : MILROT.VT χ m) ↦
  ⟨((MILROT.vv v).root, (MILROT.vv v).colour), MilnorFibres.QuotientByW.lab._proof_1 v⟩
```

Uses: [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`MilnorFibres.QuotientByW.Lab`](#def-milnorfibres-quotientbyw-lab), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`P1OF.gammaP`](VERIFY.md#def-p1of-gammap).

<a id="def-milnorfibres-quotientbyw-rotl"></a>
**`MilnorFibres.QuotientByW.rotL`** (line 310). The rotation on the pairs (root, colour), by its formula.

```lean
def MilnorFibres.QuotientByW.rotL : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] → {cs : CoxeterSystem M W} → F16.Bicolouring cs → ℕ → (B →₀ ℝ) × ℕ → (B →₀ ℝ) × ℕ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs) (m : ℕ)
    (a : (B →₀ ℝ) × ℕ) ↦
  ((R3EVEN.fuR χ m { root := a.1, colour := a.2, pt := 0 }).root,
    (R3EVEN.fuR χ m { root := a.1, colour := a.2, pt := 0 }).colour)
```

Uses: [`FUSS.FussVtx`](VERIFY.md#def-fuss-fussvtx), [`R3EVEN.fuR`](VERIFY.md#def-r3even-fur), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `MilnorFibres/ShortProofs/RankOne.lean`

<a id="def-milnorfibres-rankone-d"></a>
**`MilnorFibres.RankOne.D`** (line 42). The degree `D = mh + 2`, with `h = 2`.

```lean
def MilnorFibres.RankOne.D : ℕ → ℕ :=
fun (m : ℕ) ↦ m * 2 + 2
```

<a id="def-milnorfibres-rankone-ze"></a>
**`MilnorFibres.RankOne.ze`** (line 44). `ζ = exp(πi/D)`.

```lean
def MilnorFibres.RankOne.ze : ℕ → ℂ :=
fun (m : ℕ) ↦ Complex.exp (↑Real.pi * Complex.I / ↑(MilnorFibres.RankOne.D m))
```

Uses: [`MilnorFibres.RankOne.D`](#def-milnorfibres-rankone-d).

<a id="def-milnorfibres-rankone-sg"></a>
**`MilnorFibres.RankOne.sg`** (line 46). The action of `W = {1, -1}` on `V = ℝ`: the number `±1`.

```lean
def MilnorFibres.RankOne.sg : ℤˣ → ℝ :=
fun (u : ℤˣ) ↦ ↑↑u
```

<a id="def-milnorfibres-rankone-al"></a>
**`MilnorFibres.RankOne.al`** (line 48). The simple root, `⟨α, α⟩ = 2`.

```lean
def MilnorFibres.RankOne.al : ℝ :=
√2
```

<a id="def-milnorfibres-rankone-om"></a>
**`MilnorFibres.RankOne.om`** (line 50). The dual vector `ω₁`, `⟨ω₁, α⟩ = 1`.

```lean
def MilnorFibres.RankOne.om : ℝ :=
(√2)⁻¹
```

<a id="def-milnorfibres-rankone-f"></a>
**`MilnorFibres.RankOne.F`** (line 57). `F_t`, given by `F_0 = 1` and `F_{t+1} = F_t c_t` (`F_zero`, `F_succ`).

```lean
def MilnorFibres.RankOne.F : Fin 2 → ℤ → ℤˣ :=
fun (t₀ : Fin 2) (t : ℤ) ↦ (-1) ^ ((t + 1 - ↑↑t₀) / 2)
```

<a id="def-milnorfibres-rankone-place"></a>
**`MilnorFibres.RankOne.Place`** (line 59). A place: a pair `(t, 1)` with `1 ∈ I_t`.

```lean
@[reducible] def MilnorFibres.RankOne.Place : Fin 2 → Type :=
fun (t₀ : Fin 2) ↦ { t : ℤ // (t - ↑↑t₀) % 2 = 0 }
```

<a id="def-milnorfibres-rankone-d-2"></a>
**`MilnorFibres.RankOne.d`** (line 62). `d_x = F_t α`.

```lean
def MilnorFibres.RankOne.d : {t₀ : Fin 2} → MilnorFibres.RankOne.Place t₀ → ℝ :=
fun {t₀ : Fin 2} (x : MilnorFibres.RankOne.Place t₀) ↦
  MilnorFibres.RankOne.sg (MilnorFibres.RankOne.F t₀ ↑x) * MilnorFibres.RankOne.al
```

Uses: [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.al`](#def-milnorfibres-rankone-al), [`MilnorFibres.RankOne.F`](#def-milnorfibres-rankone-f).

<a id="def-milnorfibres-rankone-l"></a>
**`MilnorFibres.RankOne.l`** (line 64). `l_x = F_t ω₁`.

```lean
def MilnorFibres.RankOne.l : {t₀ : Fin 2} → MilnorFibres.RankOne.Place t₀ → ℝ :=
fun {t₀ : Fin 2} (x : MilnorFibres.RankOne.Place t₀) ↦
  MilnorFibres.RankOne.sg (MilnorFibres.RankOne.F t₀ ↑x) * MilnorFibres.RankOne.om
```

Uses: [`MilnorFibres.RankOne.om`](#def-milnorfibres-rankone-om), [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.F`](#def-milnorfibres-rankone-f).

<a id="def-milnorfibres-rankone-br"></a>
**`MilnorFibres.RankOne.br`** (line 66). `x[r] = (t + rh, 1)`.

```lean
def MilnorFibres.RankOne.br : {t₀ : Fin 2} → ℤ → MilnorFibres.RankOne.Place t₀ → MilnorFibres.RankOne.Place t₀ :=
fun {t₀ : Fin 2} (r : ℤ) (x : MilnorFibres.RankOne.Place t₀) ↦ ⟨↑x + r * 2, MilnorFibres.RankOne.br._proof_2 r x⟩
```

Uses: [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place).

<a id="def-milnorfibres-rankone-shk"></a>
**`MilnorFibres.RankOne.shk`** (line 68). The `k`-th power of the shift, `t ↦ t + kD`.

```lean
def MilnorFibres.RankOne.shk : ℕ → {t₀ : Fin 2} → ℤ → MilnorFibres.RankOne.Place t₀ → MilnorFibres.RankOne.Place t₀ :=
fun (m : ℕ) {t₀ : Fin 2} (k : ℤ) (x : MilnorFibres.RankOne.Place t₀) ↦
  ⟨↑x + k * ↑(MilnorFibres.RankOne.D m), MilnorFibres.RankOne.shk._proof_1 m k x⟩
```

Uses: [`MilnorFibres.RankOne.D`](#def-milnorfibres-rankone-d), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place).

<a id="def-milnorfibres-rankone-labs"></a>
**`MilnorFibres.RankOne.labS`** (line 75). `m`-labels: the orbits of the shift.

```lean
def MilnorFibres.RankOne.labS : ℕ → (t₀ : Fin 2) → Setoid (MilnorFibres.RankOne.Place t₀) :=
fun (m : ℕ) (t₀ : Fin 2) ↦
  { r := fun (x x' : MilnorFibres.RankOne.Place t₀) ↦ ∃ (k : ℤ), x' = MilnorFibres.RankOne.shk m k x,
    iseqv := MilnorFibres.RankOne.labS._proof_1 m t₀ }
```

Uses: [`MilnorFibres.RankOne.shk`](#def-milnorfibres-rankone-shk), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place).

<a id="def-milnorfibres-rankone-label"></a>
**`MilnorFibres.RankOne.Label`** (line 80). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankOne.Label : ℕ → Fin 2 → Type :=
fun (m : ℕ) (t₀ : Fin 2) ↦ Quotient (MilnorFibres.RankOne.labS m t₀)
```

Uses: [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.labS`](#def-milnorfibres-rankone-labs).

<a id="def-milnorfibres-rankone-lab"></a>
**`MilnorFibres.RankOne.lab`** (line 82). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankOne.lab : (m : ℕ) →
  {t₀ : Fin 2} → MilnorFibres.RankOne.Place t₀ → MilnorFibres.RankOne.Label m t₀ :=
fun (m : ℕ) {t₀ : Fin 2} (x : MilnorFibres.RankOne.Place t₀) ↦ ⟦x⟧
```

Uses: [`MilnorFibres.RankOne.Label`](#def-milnorfibres-rankone-label), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.labS`](#def-milnorfibres-rankone-labs).

<a id="def-milnorfibres-rankone-compat"></a>
**`MilnorFibres.RankOne.Compat`** (line 84). Two different labels are compatible if `⟨d_y, l_x⟩ = 0` for lifts `x`, `y` with `0 ≤ t_x - t_y ≤ D - 1`.

```lean
def MilnorFibres.RankOne.Compat : {m : ℕ} →
  {t₀ : Fin 2} → MilnorFibres.RankOne.Label m t₀ → MilnorFibres.RankOne.Label m t₀ → Prop :=
fun {m : ℕ} {t₀ : Fin 2} (L L' : MilnorFibres.RankOne.Label m t₀) ↦
  L ≠ L' ∧
    ∃ (x : MilnorFibres.RankOne.Place t₀) (y : MilnorFibres.RankOne.Place t₀),
      MilnorFibres.RankOne.lab m x = L ∧
        MilnorFibres.RankOne.lab m y = L' ∧
          0 ≤ ↑x - ↑y ∧
            ↑x - ↑y ≤ ↑(MilnorFibres.RankOne.D m) - 1 ∧ MilnorFibres.RankOne.d y * MilnorFibres.RankOne.l x = 0
```

Uses: [`MilnorFibres.RankOne.d`](#def-milnorfibres-rankone-d-2), [`MilnorFibres.RankOne.lab`](#def-milnorfibres-rankone-lab), [`MilnorFibres.RankOne.D`](#def-milnorfibres-rankone-d), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.Label`](#def-milnorfibres-rankone-label), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place).

<a id="def-milnorfibres-rankone-iscluster"></a>
**`MilnorFibres.RankOne.IsCluster`** (line 86). An `m`-cluster: a maximal set of pairwise compatible labels.

```lean
def MilnorFibres.RankOne.IsCluster : {m : ℕ} → {t₀ : Fin 2} → Set (MilnorFibres.RankOne.Label m t₀) → Prop :=
fun {m : ℕ} {t₀ : Fin 2} (C : Set (MilnorFibres.RankOne.Label m t₀)) ↦
  C.Pairwise MilnorFibres.RankOne.Compat ∧
    ∀ (C' : Set (MilnorFibres.RankOne.Label m t₀)), C'.Pairwise MilnorFibres.RankOne.Compat → C ⊆ C' → C' = C
```

Uses: [`MilnorFibres.RankOne.Label`](#def-milnorfibres-rankone-label), [`MilnorFibres.RankOne.Compat`](#def-milnorfibres-rankone-compat).

<a id="def-milnorfibres-rankone-pair"></a>
**`MilnorFibres.RankOne.Pair`** (line 90). The pairs of a place `x` and a vector `y ∈ W l_x`.

```lean
@[reducible] def MilnorFibres.RankOne.Pair : Fin 2 → Type :=
fun (t₀ : Fin 2) ↦
  { p : MilnorFibres.RankOne.Place t₀ × ℝ // ∃ (u : ℤˣ), p.2 = MilnorFibres.RankOne.sg u * MilnorFibres.RankOne.l p.1 }
```

Uses: [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place).

<a id="def-milnorfibres-rankone-vers"></a>
**`MilnorFibres.RankOne.verS`** (line 124). The relation given by `[sh x; (-1)^m y] = [x; y]`.

```lean
def MilnorFibres.RankOne.verS : ℕ → (t₀ : Fin 2) → Setoid (MilnorFibres.RankOne.Pair t₀) :=
fun (m : ℕ) (t₀ : Fin 2) ↦
  {
    r := fun (p q : MilnorFibres.RankOne.Pair t₀) ↦
      ∃ (k : ℤ),
        (↑q).1 = MilnorFibres.RankOne.shk m k (↑p).1 ∧ (↑q).2 = MilnorFibres.RankOne.sg ((-1) ^ (↑m * k)) * (↑p).2,
    iseqv := MilnorFibres.RankOne.verS._proof_1 m t₀ }
```

Uses: [`MilnorFibres.RankOne.shk`](#def-milnorfibres-rankone-shk), [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-vertex"></a>
**`MilnorFibres.RankOne.Vertex`** (line 132). The vertices of `CPF^(m)(W)`: the classes `[x; y]`.

```lean
def MilnorFibres.RankOne.Vertex : ℕ → Fin 2 → Type :=
fun (m : ℕ) (t₀ : Fin 2) ↦ Quotient (MilnorFibres.RankOne.verS m t₀)
```

Uses: [`MilnorFibres.RankOne.verS`](#def-milnorfibres-rankone-vers), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-mk"></a>
**`MilnorFibres.RankOne.mk`** (line 135). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankOne.mk : (m : ℕ) →
  {t₀ : Fin 2} → MilnorFibres.RankOne.Pair t₀ → MilnorFibres.RankOne.Vertex m t₀ :=
fun (m : ℕ) {t₀ : Fin 2} (p : MilnorFibres.RankOne.Pair t₀) ↦ ⟦p⟧
```

Uses: [`MilnorFibres.RankOne.Vertex`](#def-milnorfibres-rankone-vertex), [`MilnorFibres.RankOne.verS`](#def-milnorfibres-rankone-vers), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-wp"></a>
**`MilnorFibres.RankOne.wP`** (line 137). The action of `W`: `u [x; y] = [x; u y]`.

```lean
def MilnorFibres.RankOne.wP : {t₀ : Fin 2} → ℤˣ → MilnorFibres.RankOne.Pair t₀ → MilnorFibres.RankOne.Pair t₀ :=
fun {t₀ : Fin 2} (u : ℤˣ) (p : MilnorFibres.RankOne.Pair t₀) ↦
  ⟨((↑p).1, MilnorFibres.RankOne.sg u * (↑p).2), MilnorFibres.RankOne.wP._proof_1 u p⟩
```

Uses: [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-wv"></a>
**`MilnorFibres.RankOne.wV`** (line 139). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankOne.wV : (m : ℕ) →
  {t₀ : Fin 2} → ℤˣ → MilnorFibres.RankOne.Vertex m t₀ → MilnorFibres.RankOne.Vertex m t₀ :=
fun (m : ℕ) {t₀ : Fin 2} (u : ℤˣ) ↦ Quotient.map (MilnorFibres.RankOne.wP u) (MilnorFibres.RankOne.wV._proof_1 m u)
```

Uses: [`MilnorFibres.RankOne.Vertex`](#def-milnorfibres-rankone-vertex), [`MilnorFibres.RankOne.verS`](#def-milnorfibres-rankone-vers), [`MilnorFibres.RankOne.wP`](#def-milnorfibres-rankone-wp), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-rp"></a>
**`MilnorFibres.RankOne.RP`** (line 141). The rotation: `R [x; y] = [x[-1]; -y]`.

```lean
def MilnorFibres.RankOne.RP : {t₀ : Fin 2} → MilnorFibres.RankOne.Pair t₀ → MilnorFibres.RankOne.Pair t₀ :=
fun {t₀ : Fin 2} (p : MilnorFibres.RankOne.Pair t₀) ↦
  ⟨(MilnorFibres.RankOne.br (-1) (↑p).1, -(↑p).2), MilnorFibres.RankOne.RP._proof_1 p⟩
```

Uses: [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.br`](#def-milnorfibres-rankone-br), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-rv"></a>
**`MilnorFibres.RankOne.RV`** (line 149). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankOne.RV : (m : ℕ) →
  {t₀ : Fin 2} → MilnorFibres.RankOne.Vertex m t₀ → MilnorFibres.RankOne.Vertex m t₀ :=
fun (m : ℕ) {t₀ : Fin 2} ↦ Quotient.map MilnorFibres.RankOne.RP (MilnorFibres.RankOne.RV._proof_1 m)
```

Uses: [`MilnorFibres.RankOne.Vertex`](#def-milnorfibres-rankone-vertex), [`MilnorFibres.RankOne.verS`](#def-milnorfibres-rankone-vers), [`MilnorFibres.RankOne.RP`](#def-milnorfibres-rankone-rp), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-rhp"></a>
**`MilnorFibres.RankOne.rhP`** (line 170). `ρ₁ [x; y] = ζ^(m t_x) y`.

```lean
def MilnorFibres.RankOne.rhP : ℕ → {t₀ : Fin 2} → MilnorFibres.RankOne.Pair t₀ → ℂ :=
fun (m : ℕ) {t₀ : Fin 2} (p : MilnorFibres.RankOne.Pair t₀) ↦ MilnorFibres.RankOne.ze m ^ (↑m * ↑(↑p).1) * ↑(↑p).2
```

Uses: [`MilnorFibres.RankOne.ze`](#def-milnorfibres-rankone-ze), [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-rh"></a>
**`MilnorFibres.RankOne.rh`** (line 172). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankOne.rh : (m : ℕ) → {t₀ : Fin 2} → MilnorFibres.RankOne.Vertex m t₀ → ℂ :=
fun (m : ℕ) {t₀ : Fin 2} ↦ Quotient.lift (MilnorFibres.RankOne.rhP m) (MilnorFibres.RankOne.rh._proof_1 m)
```

Uses: [`MilnorFibres.RankOne.Vertex`](#def-milnorfibres-rankone-vertex), [`MilnorFibres.RankOne.verS`](#def-milnorfibres-rankone-vers), [`MilnorFibres.RankOne.rhP`](#def-milnorfibres-rankone-rhp), [`MilnorFibres.RankOne.Pair`](#def-milnorfibres-rankone-pair).

<a id="def-milnorfibres-rankone-facet"></a>
**`MilnorFibres.RankOne.facet`** (line 293). The facet `[C, u]` for the window `[s, s + D - 1]`.

```lean
def MilnorFibres.RankOne.facet : (m : ℕ) →
  {t₀ : Fin 2} → ℤ → Set (MilnorFibres.RankOne.Label m t₀) → ℤˣ → Set (MilnorFibres.RankOne.Vertex m t₀) :=
fun (m : ℕ) {t₀ : Fin 2} (s : ℤ) (C : Set (MilnorFibres.RankOne.Label m t₀)) (u : ℤˣ) ↦
  {v : MilnorFibres.RankOne.Vertex m t₀ |
    ∃ (a : MilnorFibres.RankOne.Place t₀),
      s ≤ ↑a ∧
        ↑a ≤ s + ↑(MilnorFibres.RankOne.D m) - 1 ∧
          MilnorFibres.RankOne.lab m a ∈ C ∧
            v =
              MilnorFibres.RankOne.mk m
                ⟨(a, MilnorFibres.RankOne.sg u * MilnorFibres.RankOne.l a), MilnorFibres.RankOne.facet._proof_1 u a⟩}
```

Uses: [`MilnorFibres.RankOne.Vertex`](#def-milnorfibres-rankone-vertex), [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.lab`](#def-milnorfibres-rankone-lab), [`MilnorFibres.RankOne.D`](#def-milnorfibres-rankone-d), [`MilnorFibres.RankOne.l`](#def-milnorfibres-rankone-l), [`MilnorFibres.RankOne.mk`](#def-milnorfibres-rankone-mk), [`MilnorFibres.RankOne.Label`](#def-milnorfibres-rankone-label), [`MilnorFibres.RankOne.Place`](#def-milnorfibres-rankone-place).

<a id="def-milnorfibres-rankone-isgood"></a>
**`MilnorFibres.RankOne.IsGood`** (line 371). Definition 2.4 for `n = 1`: `P` is homogeneous of degree `D`, invariant under `W = {1, -1}`, and its only critical point is `0`.

```lean
def MilnorFibres.RankOne.IsGood : ℕ → MvPolynomial (Fin 1) ℂ → Prop :=
fun (m : ℕ) (P : MvPolynomial (Fin 1) ℂ) ↦
  P.IsHomogeneous (MilnorFibres.RankOne.D m) ∧
    (∀ (u : ℤˣ) (x : Fin 1 → ℂ),
        (MvPolynomial.eval fun (i : Fin 1) ↦ ↑(MilnorFibres.RankOne.sg u) * x i) P = (MvPolynomial.eval x) P) ∧
      ∀ (x : Fin 1 → ℂ), (∀ (i : Fin 1), (MvPolynomial.eval x) ((MvPolynomial.pderiv i) P) = 0) ↔ x = 0
```

Uses: [`MilnorFibres.RankOne.sg`](#def-milnorfibres-rankone-sg), [`MilnorFibres.RankOne.D`](#def-milnorfibres-rankone-d).

### File `MilnorFibres/ShortProofs/RankTwoComplex.lean`

<a id="def-milnorfibres-ranktwocomplex-w"></a>
**`MilnorFibres.RankTwoComplex.W`** (line 28). The group `W = S_3`.

```lean
@[reducible] def MilnorFibres.RankTwoComplex.W : Type :=
Equiv.Perm (Fin 3)
```

<a id="def-milnorfibres-ranktwocomplex-vec"></a>
**`MilnorFibres.RankTwoComplex.Vec`** (line 30). The vectors of `V = {v ∈ ℚ³ : v_0 + v_1 + v_2 = 0}`, multiplied by 3.

```lean
@[reducible] def MilnorFibres.RankTwoComplex.Vec : Type :=
Fin 3 → ℤ
```

<a id="def-milnorfibres-ranktwocomplex-act"></a>
**`MilnorFibres.RankTwoComplex.act`** (line 32). `W` permutes the coordinates.

```lean
def MilnorFibres.RankTwoComplex.act : MilnorFibres.RankTwoComplex.W →
  MilnorFibres.RankTwoComplex.Vec → MilnorFibres.RankTwoComplex.Vec :=
fun (w : MilnorFibres.RankTwoComplex.W) (v : MilnorFibres.RankTwoComplex.Vec) (i : Fin 3) ↦ v (w⁻¹ i)
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w).

<a id="def-milnorfibres-ranktwocomplex-dot"></a>
**`MilnorFibres.RankTwoComplex.dot`** (line 34). The inner product, in the scale of the coroots and three times the weights.

```lean
def MilnorFibres.RankTwoComplex.dot : MilnorFibres.RankTwoComplex.Vec → MilnorFibres.RankTwoComplex.Vec → ℤ :=
fun (v w : MilnorFibres.RankTwoComplex.Vec) ↦ ∑ i : Fin 3, v i * w i
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec).

<a id="def-milnorfibres-ranktwocomplex-c"></a>
**`MilnorFibres.RankTwoComplex.c`** (line 36). The simple reflections; the colours are `I_0 = {0}` and `I_1 = {1}`.

```lean
def MilnorFibres.RankTwoComplex.c : ℤ → MilnorFibres.RankTwoComplex.W :=
fun (t : ℤ) ↦ if t % 2 = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
```

Uses: [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w).

<a id="def-milnorfibres-ranktwocomplex-alpha"></a>
**`MilnorFibres.RankTwoComplex.alpha`** (line 38). The simple roots.

```lean
def MilnorFibres.RankTwoComplex.alpha : ℤ → MilnorFibres.RankTwoComplex.Vec :=
fun (t : ℤ) ↦ if t % 2 = 0 then ![1, -1, 0] else ![0, 1, -1]
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec).

<a id="def-milnorfibres-ranktwocomplex-omega3"></a>
**`MilnorFibres.RankTwoComplex.omega3`** (line 40). Three times the dual basis.

```lean
def MilnorFibres.RankTwoComplex.omega3 : ℤ → MilnorFibres.RankTwoComplex.Vec :=
fun (t : ℤ) ↦ if t % 2 = 0 then ![2, -1, -1] else ![1, 1, -2]
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec).

<a id="def-milnorfibres-ranktwocomplex-gam"></a>
**`MilnorFibres.RankTwoComplex.gam`** (line 42). The Coxeter element.

```lean
def MilnorFibres.RankTwoComplex.gam : MilnorFibres.RankTwoComplex.W :=
MilnorFibres.RankTwoComplex.c 0 * MilnorFibres.RankTwoComplex.c 1
```

Uses: [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.c`](#def-milnorfibres-ranktwocomplex-c).

<a id="def-milnorfibres-ranktwocomplex-f"></a>
**`MilnorFibres.RankTwoComplex.F`** (line 44). `F_t`, with `F_0 = 1` and `F_{t+1} = F_t c_t` (`F_zero`, `F_succ`).

```lean
def MilnorFibres.RankTwoComplex.F : ℤ → MilnorFibres.RankTwoComplex.W :=
fun (t : ℤ) ↦ MilnorFibres.RankTwoComplex.gam ^ (t / 2) * if t % 2 = 0 then 1 else MilnorFibres.RankTwoComplex.c 0
```

Uses: [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.c`](#def-milnorfibres-ranktwocomplex-c), [`MilnorFibres.RankTwoComplex.gam`](#def-milnorfibres-ranktwocomplex-gam).

<a id="def-milnorfibres-ranktwocomplex-d"></a>
**`MilnorFibres.RankTwoComplex.d`** (line 60). `d_x = F_t α_i`.

```lean
def MilnorFibres.RankTwoComplex.d : ℤ → MilnorFibres.RankTwoComplex.Vec :=
fun (x : ℤ) ↦ MilnorFibres.RankTwoComplex.act (MilnorFibres.RankTwoComplex.F x) (MilnorFibres.RankTwoComplex.alpha x)
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.alpha`](#def-milnorfibres-ranktwocomplex-alpha), [`MilnorFibres.RankTwoComplex.F`](#def-milnorfibres-ranktwocomplex-f), [`MilnorFibres.RankTwoComplex.act`](#def-milnorfibres-ranktwocomplex-act).

<a id="def-milnorfibres-ranktwocomplex-l"></a>
**`MilnorFibres.RankTwoComplex.l`** (line 62). `l_x = F_t ω_i`, multiplied by 3.

```lean
def MilnorFibres.RankTwoComplex.l : ℤ → MilnorFibres.RankTwoComplex.Vec :=
fun (x : ℤ) ↦ MilnorFibres.RankTwoComplex.act (MilnorFibres.RankTwoComplex.F x) (MilnorFibres.RankTwoComplex.omega3 x)
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.F`](#def-milnorfibres-ranktwocomplex-f), [`MilnorFibres.RankTwoComplex.act`](#def-milnorfibres-ranktwocomplex-act), [`MilnorFibres.RankTwoComplex.omega3`](#def-milnorfibres-ranktwocomplex-omega3).

<a id="def-milnorfibres-ranktwocomplex-labs"></a>
**`MilnorFibres.RankTwoComplex.labS`** (line 91). The `2`-labels: the orbits of the shift.

```lean
def MilnorFibres.RankTwoComplex.labS : Setoid ℤ :=
{ r := fun (x x' : ℤ) ↦ ∃ (k : ℤ), x' = x + k * 8, iseqv := MilnorFibres.RankTwoComplex.labS._proof_1 }
```

<a id="def-milnorfibres-ranktwocomplex-label"></a>
**`MilnorFibres.RankTwoComplex.Label`** (line 95). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankTwoComplex.Label : Type :=
Quotient MilnorFibres.RankTwoComplex.labS
```

Uses: [`MilnorFibres.RankTwoComplex.labS`](#def-milnorfibres-ranktwocomplex-labs).

<a id="def-milnorfibres-ranktwocomplex-lab"></a>
**`MilnorFibres.RankTwoComplex.lab`** (line 96). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankTwoComplex.lab : ℤ → MilnorFibres.RankTwoComplex.Label :=
fun (x : ℤ) ↦ ⟦x⟧
```

Uses: [`MilnorFibres.RankTwoComplex.labS`](#def-milnorfibres-ranktwocomplex-labs), [`MilnorFibres.RankTwoComplex.Label`](#def-milnorfibres-ranktwocomplex-label).

<a id="def-milnorfibres-ranktwocomplex-compat"></a>
**`MilnorFibres.RankTwoComplex.Compat`** (line 97). Two different labels are compatible if `⟨d_y, l_x⟩ = 0` for lifts `x`, `y` with `0 ≤ t_x - t_y ≤ D - 1 = 7`.

```lean
def MilnorFibres.RankTwoComplex.Compat : MilnorFibres.RankTwoComplex.Label → MilnorFibres.RankTwoComplex.Label → Prop :=
fun (L L' : MilnorFibres.RankTwoComplex.Label) ↦
  L ≠ L' ∧
    ∃ (x : ℤ) (y : ℤ),
      MilnorFibres.RankTwoComplex.lab x = L ∧
        MilnorFibres.RankTwoComplex.lab y = L' ∧
          0 ≤ x - y ∧
            x - y ≤ 7 ∧
              MilnorFibres.RankTwoComplex.dot (MilnorFibres.RankTwoComplex.d y) (MilnorFibres.RankTwoComplex.l x) = 0
```

Uses: [`MilnorFibres.RankTwoComplex.l`](#def-milnorfibres-ranktwocomplex-l), [`MilnorFibres.RankTwoComplex.Label`](#def-milnorfibres-ranktwocomplex-label), [`MilnorFibres.RankTwoComplex.lab`](#def-milnorfibres-ranktwocomplex-lab), [`MilnorFibres.RankTwoComplex.d`](#def-milnorfibres-ranktwocomplex-d), [`MilnorFibres.RankTwoComplex.dot`](#def-milnorfibres-ranktwocomplex-dot).

<a id="def-milnorfibres-ranktwocomplex-iscluster"></a>
**`MilnorFibres.RankTwoComplex.IsCluster`** (line 99). A `2`-cluster: a maximal set of pairwise compatible labels.

```lean
def MilnorFibres.RankTwoComplex.IsCluster : Set MilnorFibres.RankTwoComplex.Label → Prop :=
fun (C : Set MilnorFibres.RankTwoComplex.Label) ↦
  C.Pairwise MilnorFibres.RankTwoComplex.Compat ∧
    ∀ (C' : Set MilnorFibres.RankTwoComplex.Label), C'.Pairwise MilnorFibres.RankTwoComplex.Compat → C ⊆ C' → C' = C
```

Uses: [`MilnorFibres.RankTwoComplex.Compat`](#def-milnorfibres-ranktwocomplex-compat), [`MilnorFibres.RankTwoComplex.Label`](#def-milnorfibres-ranktwocomplex-label).

<a id="def-milnorfibres-ranktwocomplex-pair"></a>
**`MilnorFibres.RankTwoComplex.Pair`** (line 102). The pairs of a place `x` and a vector `y ∈ W l_x`.

```lean
@[reducible] def MilnorFibres.RankTwoComplex.Pair : Type :=
{ p : ℤ × MilnorFibres.RankTwoComplex.Vec //
  ∃ (u : MilnorFibres.RankTwoComplex.W), p.2 = MilnorFibres.RankTwoComplex.act u (MilnorFibres.RankTwoComplex.l p.1) }
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.l`](#def-milnorfibres-ranktwocomplex-l), [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.act`](#def-milnorfibres-ranktwocomplex-act).

<a id="def-milnorfibres-ranktwocomplex-vers"></a>
**`MilnorFibres.RankTwoComplex.verS`** (line 104). The relation given by `[sh x; (-1)^2 y] = [x; y]`.

```lean
def MilnorFibres.RankTwoComplex.verS : Setoid MilnorFibres.RankTwoComplex.Pair :=
{ r := fun (p q : MilnorFibres.RankTwoComplex.Pair) ↦ ∃ (k : ℤ), (↑q).1 = (↑p).1 + k * 8 ∧ (↑q).2 = (↑p).2,
  iseqv := MilnorFibres.RankTwoComplex.verS._proof_1 }
```

Uses: [`MilnorFibres.RankTwoComplex.Pair`](#def-milnorfibres-ranktwocomplex-pair), [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.l`](#def-milnorfibres-ranktwocomplex-l), [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.act`](#def-milnorfibres-ranktwocomplex-act).

<a id="def-milnorfibres-ranktwocomplex-vertex"></a>
**`MilnorFibres.RankTwoComplex.Vertex`** (line 108). The vertices of `CPF^(2)(S_3)`: the classes `[x; y]`.

```lean
def MilnorFibres.RankTwoComplex.Vertex : Type :=
Quotient MilnorFibres.RankTwoComplex.verS
```

Uses: [`MilnorFibres.RankTwoComplex.Pair`](#def-milnorfibres-ranktwocomplex-pair), [`MilnorFibres.RankTwoComplex.verS`](#def-milnorfibres-ranktwocomplex-vers).

<a id="def-milnorfibres-ranktwocomplex-mk"></a>
**`MilnorFibres.RankTwoComplex.mk`** (line 110). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankTwoComplex.mk : MilnorFibres.RankTwoComplex.Pair → MilnorFibres.RankTwoComplex.Vertex :=
fun (p : MilnorFibres.RankTwoComplex.Pair) ↦ ⟦p⟧
```

Uses: [`MilnorFibres.RankTwoComplex.Pair`](#def-milnorfibres-ranktwocomplex-pair), [`MilnorFibres.RankTwoComplex.Vertex`](#def-milnorfibres-ranktwocomplex-vertex), [`MilnorFibres.RankTwoComplex.verS`](#def-milnorfibres-ranktwocomplex-vers).

<a id="def-milnorfibres-ranktwocomplex-facet"></a>
**`MilnorFibres.RankTwoComplex.facet`** (line 111). The facet `[C, u] = {[a; u l_a] : a a lift in [s, s + 7] of a label of C}`.

```lean
def MilnorFibres.RankTwoComplex.facet : ℤ →
  Set MilnorFibres.RankTwoComplex.Label → MilnorFibres.RankTwoComplex.W → Set MilnorFibres.RankTwoComplex.Vertex :=
fun (s : ℤ) (C : Set MilnorFibres.RankTwoComplex.Label) (u : MilnorFibres.RankTwoComplex.W) ↦
  {v : MilnorFibres.RankTwoComplex.Vertex |
    ∃ (a : ℤ),
      s ≤ a ∧
        a ≤ s + 7 ∧
          MilnorFibres.RankTwoComplex.lab a ∈ C ∧
            v =
              MilnorFibres.RankTwoComplex.mk
                ⟨(a, MilnorFibres.RankTwoComplex.act u (MilnorFibres.RankTwoComplex.l a)),
                  MilnorFibres.RankTwoComplex.facet._proof_1 u a⟩}
```

Uses: [`MilnorFibres.RankTwoComplex.Vec`](#def-milnorfibres-ranktwocomplex-vec), [`MilnorFibres.RankTwoComplex.l`](#def-milnorfibres-ranktwocomplex-l), [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.mk`](#def-milnorfibres-ranktwocomplex-mk), [`MilnorFibres.RankTwoComplex.Vertex`](#def-milnorfibres-ranktwocomplex-vertex), [`MilnorFibres.RankTwoComplex.Label`](#def-milnorfibres-ranktwocomplex-label), [`MilnorFibres.RankTwoComplex.act`](#def-milnorfibres-ranktwocomplex-act), [`MilnorFibres.RankTwoComplex.lab`](#def-milnorfibres-ranktwocomplex-lab).

<a id="def-milnorfibres-ranktwocomplex-facets"></a>
**`MilnorFibres.RankTwoComplex.Facets`** (line 282). The facets of `CPF^(2)(S_3)`, for the window that begins at `s`.

```lean
def MilnorFibres.RankTwoComplex.Facets : ℤ → Set (Set MilnorFibres.RankTwoComplex.Vertex) :=
fun (s : ℤ) ↦
  {A : Set MilnorFibres.RankTwoComplex.Vertex |
    ∃ (C : Set MilnorFibres.RankTwoComplex.Label) (u : MilnorFibres.RankTwoComplex.W),
      MilnorFibres.RankTwoComplex.IsCluster C ∧ A = MilnorFibres.RankTwoComplex.facet s C u}
```

Uses: [`MilnorFibres.RankTwoComplex.IsCluster`](#def-milnorfibres-ranktwocomplex-iscluster), [`MilnorFibres.RankTwoComplex.W`](#def-milnorfibres-ranktwocomplex-w), [`MilnorFibres.RankTwoComplex.Vertex`](#def-milnorfibres-ranktwocomplex-vertex), [`MilnorFibres.RankTwoComplex.Label`](#def-milnorfibres-ranktwocomplex-label), [`MilnorFibres.RankTwoComplex.facet`](#def-milnorfibres-ranktwocomplex-facet).

### File `MilnorFibres/ShortProofs/RankTwoEven.lean`

<a id="def-milnorfibres-ranktwoeven-ongraph"></a>
**`MilnorFibres.RankTwoEven.OnGraph`** (line 85). The graph `|t⁴ + 2t| = |2t³ + 1|` in the sphere without the zeros of `P`.

```lean
def MilnorFibres.RankTwoEven.OnGraph : ↑MilnorFibres.RankTwoQuotient.Zerᶜ → Prop :=
fun (s : ↑MilnorFibres.RankTwoQuotient.Zerᶜ) ↦ ∃ t ∈ MilnorFibres.RankTwoGraph.Gam, ↑s = ↑t
```

Uses: [`MilnorFibres.RankTwoQuotient.Zer`](#def-milnorfibres-ranktwoquotient-zer), [`MilnorFibres.RankTwoGraph.Gam`](#def-milnorfibres-ranktwograph-gam-2).

### File `MilnorFibres/ShortProofs/RankTwoFlat.lean`

<a id="def-milnorfibres-ranktwoflat-om"></a>
**`MilnorFibres.RankTwoFlat.om`** (line 42). `ω = exp(2πi/3)`.

```lean
def MilnorFibres.RankTwoFlat.om : ℂ :=
{ re := -1 / 2, im := √3 / 2 }
```

<a id="def-milnorfibres-ranktwoflat-tt"></a>
**`MilnorFibres.RankTwoFlat.TT`** (line 69). The coordinates: `α_a ↦ (i, -i)`, `α_b ↦ (iω, -iω²)`.

```lean
def MilnorFibres.RankTwoFlat.TT : {B : Type} → B → B → (B → ℂ) →ₗ[ℂ] MilnorFibres.RankTwoQuotient.V2 :=
fun {B : Type} (a b : B) ↦
  {
    toFun := fun (z : B → ℂ) ↦
      (Complex.I * (z a + MilnorFibres.RankTwoFlat.om * z b),
        -Complex.I * (z a + MilnorFibres.RankTwoFlat.om ^ 2 * z b)),
    map_add' := MilnorFibres.RankTwoFlat.TT._proof_1 a b, map_smul' := MilnorFibres.RankTwoFlat.TT._proof_2 a b }
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoFlat.om`](#def-milnorfibres-ranktwoflat-om).

<a id="def-milnorfibres-ranktwoflat-ts"></a>
**`MilnorFibres.RankTwoFlat.TS`** (line 74). The inverse coordinates.

```lean
def MilnorFibres.RankTwoFlat.TS : {B : Type} → [DecidableEq B] → B → B → MilnorFibres.RankTwoQuotient.V2 →ₗ[ℂ] B → ℂ :=
fun {B : Type} [DecidableEq B] (a b : B) ↦
  {
    toFun := fun (w : MilnorFibres.RankTwoQuotient.V2) (i : B) ↦
      if i = a then
        (MilnorFibres.RankTwoFlat.om ^ 2 * w.1 + MilnorFibres.RankTwoFlat.om * w.2) /
          (Complex.I * (MilnorFibres.RankTwoFlat.om ^ 2 - MilnorFibres.RankTwoFlat.om))
      else (w.1 + w.2) / (Complex.I * (MilnorFibres.RankTwoFlat.om - MilnorFibres.RankTwoFlat.om ^ 2)),
    map_add' := MilnorFibres.RankTwoFlat.TS._proof_1 a, map_smul' := MilnorFibres.RankTwoFlat.TS._proof_2 a }
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoFlat.om`](#def-milnorfibres-ranktwoflat-om).

<a id="def-milnorfibres-ranktwoflat-t"></a>
**`MilnorFibres.RankTwoFlat.T`** (line 103). The coordinates as a linear homeomorphism.

```lean
def MilnorFibres.RankTwoFlat.T : {B : Type} →
  [Fintype B] →
    [DecidableEq B] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → (B → ℂ) ≃L[ℂ] MilnorFibres.RankTwoQuotient.V2 :=
fun {B : Type} [Fintype B] [DecidableEq B] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) ↦
  (LinearEquiv.ofLinear (MilnorFibres.RankTwoFlat.TT a b) (MilnorFibres.RankTwoFlat.TS a b)
      (MilnorFibres.RankTwoFlat.T._proof_10 hab) (MilnorFibres.RankTwoFlat.T._proof_11 hB hab)).toContinuousLinearEquiv
```

Uses: [`MilnorFibres.RankTwoFlat.TT`](#def-milnorfibres-ranktwoflat-tt), [`MilnorFibres.RankTwoFlat.TS`](#def-milnorfibres-ranktwoflat-ts), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

### File `MilnorFibres/ShortProofs/RankTwoForm.lean`

<a id="def-milnorfibres-ranktwoform-v2"></a>
**`MilnorFibres.RankTwoForm.V2`** (line 43). The source file has no comment on this definition; its meaning is the text below.

```lean
@[reducible] def MilnorFibres.RankTwoForm.V2 : Type :=
Fin 2 → ℂ
```

<a id="def-milnorfibres-ranktwoform-lin"></a>
**`MilnorFibres.RankTwoForm.lin`** (line 44). The linear form `a_0 z_1 + a_1 z_2`.

```lean
def MilnorFibres.RankTwoForm.lin : MilnorFibres.RankTwoForm.V2 → MvPolynomial (Fin 2) ℂ :=
fun (a : MilnorFibres.RankTwoForm.V2) ↦
  MvPolynomial.C (a 0) * MvPolynomial.X 0 + MvPolynomial.C (a 1) * MvPolynomial.X 1
```

Uses: [`MilnorFibres.RankTwoForm.V2`](#def-milnorfibres-ranktwoform-v2).

<a id="def-milnorfibres-ranktwoform-det"></a>
**`MilnorFibres.RankTwoForm.det`** (line 47). The determinant of two linear forms; they are proportional if and only if it is `0`.

```lean
def MilnorFibres.RankTwoForm.det : MilnorFibres.RankTwoForm.V2 → MilnorFibres.RankTwoForm.V2 → ℂ :=
fun (a b : MilnorFibres.RankTwoForm.V2) ↦ a 0 * b 1 - a 1 * b 0
```

Uses: [`MilnorFibres.RankTwoForm.V2`](#def-milnorfibres-ranktwoform-v2).

<a id="def-milnorfibres-ranktwoform-curve"></a>
**`MilnorFibres.RankTwoForm.curve`** (line 202). The form `P(z_1, z_2) - w^D` in three variables.

```lean
def MilnorFibres.RankTwoForm.curve : ℕ → MvPolynomial (Fin 2) ℂ → MvPolynomial (Fin 3) ℂ :=
fun (D : ℕ) (P : MvPolynomial (Fin 2) ℂ) ↦ (MvPolynomial.rename Fin.castSucc) P - MvPolynomial.X 2 ^ D
```

<a id="def-milnorfibres-ranktwoform-zeros"></a>
**`MilnorFibres.RankTwoForm.zeros`** (line 235). The points of the projective line at which the form is `0`: the points of the curve with `w = 0`.

```lean
def MilnorFibres.RankTwoForm.zeros : MvPolynomial (Fin 2) ℂ → Set (Projectivization ℂ MilnorFibres.RankTwoForm.V2) :=
fun (P : MvPolynomial (Fin 2) ℂ) ↦
  {l : Projectivization ℂ MilnorFibres.RankTwoForm.V2 | (MvPolynomial.eval l.rep) P = 0}
```

Uses: [`MilnorFibres.RankTwoForm.V2`](#def-milnorfibres-ranktwoform-v2).

### File `MilnorFibres/ShortProofs/RankTwoGraph.lean`

<a id="def-milnorfibres-ranktwograph-gam-2"></a>
**`MilnorFibres.RankTwoGraph.Gam`** (line 30). The set `|t⁴ + 2t| = |2t³ + 1|`.

```lean
def MilnorFibres.RankTwoGraph.Gam : Set ℂ :=
{t : ℂ | ‖t ^ 4 + 2 * t‖ = ‖2 * t ^ 3 + 1‖}
```

<a id="def-milnorfibres-ranktwograph-g"></a>
**`MilnorFibres.RankTwoGraph.G`** (line 35). `G(r) = r³ + r⁻³ - 3(r + r⁻¹)`.

```lean
def MilnorFibres.RankTwoGraph.G : ℝ → ℝ :=
fun (r : ℝ) ↦ r ^ 3 + r⁻¹ ^ 3 - 3 * (r + r⁻¹)
```

<a id="def-milnorfibres-ranktwograph-g-prime"></a>
**`MilnorFibres.RankTwoGraph.G'`** (line 65). The function `G` from `[1, ∞)` to `[-4, ∞)`.

```lean
def MilnorFibres.RankTwoGraph.G' : ↑(Set.Ici 1) → ↑(Set.Ici (-4)) :=
fun (r : ↑(Set.Ici 1)) ↦ ⟨MilnorFibres.RankTwoGraph.G ↑r, MilnorFibres.RankTwoGraph.G'._proof_2 r⟩
```

Uses: [`MilnorFibres.RankTwoGraph.G`](#def-milnorfibres-ranktwograph-g).

<a id="def-milnorfibres-ranktwograph-gh"></a>
**`MilnorFibres.RankTwoGraph.Gh`** (line 86). The source file has no comment on this definition; its meaning is the text below.

```lean
def MilnorFibres.RankTwoGraph.Gh : ↑(Set.Ici 1) ≃ₜ ↑(Set.Ici (-4)) :=
(StrictMono.orderIsoOfSurjective MilnorFibres.RankTwoGraph.G' MilnorFibres.RankTwoGraph.G'_mono
    MilnorFibres.RankTwoGraph.G'_surj).toHomeomorph
```

Uses: [`MilnorFibres.RankTwoGraph.G'`](#def-milnorfibres-ranktwograph-g-prime).

<a id="def-milnorfibres-ranktwograph-r"></a>
**`MilnorFibres.RankTwoGraph.R`** (line 87). `R(u)` is the number `r ≥ 1` with `G(r) = -4u`, for `u ≤ 1`.

```lean
def MilnorFibres.RankTwoGraph.R : ℝ → ℝ :=
fun (u : ℝ) ↦ ↑(MilnorFibres.RankTwoGraph.Gh.symm ⟨max (-4) (-4 * u), MilnorFibres.RankTwoGraph.R._proof_1 u⟩)
```

Uses: [`MilnorFibres.RankTwoGraph.Gh`](#def-milnorfibres-ranktwograph-gh).

<a id="def-milnorfibres-ranktwograph-e"></a>
**`MilnorFibres.RankTwoGraph.E`** (line 192). `E(x) = exp(2πi x/3)`.

```lean
def MilnorFibres.RankTwoGraph.E : ℝ → ℂ :=
fun (x : ℝ) ↦ Complex.exp (↑(2 * Real.pi * x / 3) * Complex.I)
```

<a id="def-milnorfibres-ranktwograph-rad"></a>
**`MilnorFibres.RankTwoGraph.rad`** (line 284). The radii `1`, `R` and `1/R`.

```lean
def MilnorFibres.RankTwoGraph.rad : Fin 3 → ℝ → ℝ :=
fun (j : Fin 3) (u : ℝ) ↦ ![1, MilnorFibres.RankTwoGraph.R u, (MilnorFibres.RankTwoGraph.R u)⁻¹] j
```

Uses: [`MilnorFibres.RankTwoGraph.R`](#def-milnorfibres-ranktwograph-r).

<a id="def-milnorfibres-ranktwograph-gam"></a>
**`MilnorFibres.RankTwoGraph.gam`** (line 312). The arc with the radius `j` in the sector `k`.

```lean
def MilnorFibres.RankTwoGraph.gam : Fin 3 × Fin 3 → ℝ → ℂ :=
fun (e : Fin 3 × Fin 3) (x : ℝ) ↦
  ↑(MilnorFibres.RankTwoGraph.rad e.1 (Real.cos (2 * Real.pi * x))) * MilnorFibres.RankTwoGraph.E (↑↑e.2 + x)
```

Uses: [`MilnorFibres.RankTwoGraph.E`](#def-milnorfibres-ranktwograph-e), [`MilnorFibres.RankTwoGraph.rad`](#def-milnorfibres-ranktwograph-rad).

### File `MilnorFibres/ShortProofs/RankTwoQuotient.lean`

<a id="def-milnorfibres-ranktwoquotient-v2"></a>
**`MilnorFibres.RankTwoQuotient.V2`** (line 36). The space `V_ℂ` with the coordinates `(z_1, z_2)`.

```lean
@[reducible] def MilnorFibres.RankTwoQuotient.V2 : Type :=
ℂ × ℂ
```

<a id="def-milnorfibres-ranktwoquotient-q"></a>
**`MilnorFibres.RankTwoQuotient.q`** (line 38). The map `q = (z_1⁴ + 2 z_1 z_2³, z_2⁴ + 2 z_1³ z_2)`.

```lean
def MilnorFibres.RankTwoQuotient.q : MilnorFibres.RankTwoQuotient.V2 → MilnorFibres.RankTwoQuotient.V2 :=
fun (z : MilnorFibres.RankTwoQuotient.V2) ↦ (z.1 ^ 4 + 2 * z.1 * z.2 ^ 3, z.2 ^ 4 + 2 * z.1 ^ 3 * z.2)
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-ranktwoquotient-v"></a>
**`MilnorFibres.RankTwoQuotient.V`** (line 40). The real space `V`: `z_2` is the conjugate of `z_1`.

```lean
def MilnorFibres.RankTwoQuotient.V : Set MilnorFibres.RankTwoQuotient.V2 :=
{z : MilnorFibres.RankTwoQuotient.V2 | z.2 = (starRingEnd ℂ) z.1}
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-ranktwoquotient-refl"></a>
**`MilnorFibres.RankTwoQuotient.refl`** (line 42). The reflections of `W = S_3`.

```lean
def MilnorFibres.RankTwoQuotient.refl : ℂ → MilnorFibres.RankTwoQuotient.V2 → MilnorFibres.RankTwoQuotient.V2 :=
fun (ξ : ℂ) (z : MilnorFibres.RankTwoQuotient.V2) ↦ (ξ * z.2, ξ⁻¹ * z.1)
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-ranktwoquotient-p"></a>
**`MilnorFibres.RankTwoQuotient.P`** (line 44). The form `⟨q, q⟩`; the bilinear form is `⟨z, w⟩ = (c/2)(z_1 w_2 + z_2 w_1)` with a positive number `c`.

```lean
def MilnorFibres.RankTwoQuotient.P : ℝ → MilnorFibres.RankTwoQuotient.V2 → ℂ :=
fun (c : ℝ) (z : MilnorFibres.RankTwoQuotient.V2) ↦
  ↑c * ((MilnorFibres.RankTwoQuotient.q z).1 * (MilnorFibres.RankTwoQuotient.q z).2)
```

Uses: [`MilnorFibres.RankTwoQuotient.q`](#def-milnorfibres-ranktwoquotient-q), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-ranktwoquotient-fib"></a>
**`MilnorFibres.RankTwoQuotient.Fib`** (line 160). The Milnor fibre `{P = 1}`.

```lean
@[reducible] def MilnorFibres.RankTwoQuotient.Fib : ℝ → Type :=
fun (c : ℝ) ↦ { z : MilnorFibres.RankTwoQuotient.V2 // MilnorFibres.RankTwoQuotient.P c z = 1 }
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoQuotient.P`](#def-milnorfibres-ranktwoquotient-p).

<a id="def-milnorfibres-ranktwoquotient-orb"></a>
**`MilnorFibres.RankTwoQuotient.orb`** (line 162). The orbits of `μ_8`.

```lean
def MilnorFibres.RankTwoQuotient.orb : (c : ℝ) → Setoid (MilnorFibres.RankTwoQuotient.Fib c) :=
fun (c : ℝ) ↦
  { r := fun (z z' : MilnorFibres.RankTwoQuotient.Fib c) ↦ ∃ (w : ℂ), w ^ 8 = 1 ∧ ↑z' = w • ↑z,
    iseqv := MilnorFibres.RankTwoQuotient.orb._proof_1 c }
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoQuotient.P`](#def-milnorfibres-ranktwoquotient-p), [`MilnorFibres.RankTwoQuotient.Fib`](#def-milnorfibres-ranktwoquotient-fib).

<a id="def-milnorfibres-ranktwoquotient-ratio"></a>
**`MilnorFibres.RankTwoQuotient.ratio`** (line 170). The ratio `t = z_1/z_2` of a point `≠ 0`, in the sphere `ℂ ∪ {∞}`.

```lean
def MilnorFibres.RankTwoQuotient.ratio : MilnorFibres.RankTwoQuotient.V2 → OnePoint ℂ :=
fun (z : MilnorFibres.RankTwoQuotient.V2) ↦ if z.2 = 0 then OnePoint.infty else ↑(z.1 / z.2)
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-ranktwoquotient-zer"></a>
**`MilnorFibres.RankTwoQuotient.Zer`** (line 172). The points `0`, `∞` and the solutions of `t³ = -2` and `t³ = -1/2`.

```lean
def MilnorFibres.RankTwoQuotient.Zer : Set (OnePoint ℂ) :=
insert OnePoint.infty ((fun (t : ℂ) ↦ ↑t) '' {t : ℂ | t = 0 ∨ t ^ 3 = -2 ∨ t ^ 3 = -(1 / 2)})
```

<a id="def-milnorfibres-ranktwoquotient-tm"></a>
**`MilnorFibres.RankTwoQuotient.tm`** (line 242). The map of the fibre to the sphere without the zeros of `P`.

```lean
def MilnorFibres.RankTwoQuotient.tm : {c : ℝ} →
  0 < c → MilnorFibres.RankTwoQuotient.Fib c → ↑MilnorFibres.RankTwoQuotient.Zerᶜ :=
fun {c : ℝ} (hc : 0 < c) (z : MilnorFibres.RankTwoQuotient.Fib c) ↦
  ⟨MilnorFibres.RankTwoQuotient.ratio ↑z, MilnorFibres.RankTwoQuotient.tm._proof_1 hc z⟩
```

Uses: [`MilnorFibres.RankTwoQuotient.ratio`](#def-milnorfibres-ranktwoquotient-ratio), [`MilnorFibres.RankTwoQuotient.Zer`](#def-milnorfibres-ranktwoquotient-zer), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.RankTwoQuotient.P`](#def-milnorfibres-ranktwoquotient-p), [`MilnorFibres.RankTwoQuotient.Fib`](#def-milnorfibres-ranktwoquotient-fib).

### File `MilnorFibres/ShortProofs/RealGoodForms.lean`

<a id="def-milnorfibres-realgoodforms-invforms"></a>
**`MilnorFibres.RealGoodForms.InvForms`** (line 30). The real vector space of the invariant forms of degree `D` with real coefficients.

```lean
def MilnorFibres.RealGoodForms.InvForms : {B W : Type} →
  [Fintype B] → {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → ℕ → Submodule ℝ (MvPolynomial B ℝ) :=
fun {B W : Type} [inst : Fintype B] {M : CoxeterMatrix B} [inst_1 : Group W] (cs : CoxeterSystem M W) (D : ℕ) ↦
  {
    carrier :=
      {P : MvPolynomial B ℝ |
        P.IsHomogeneous D ∧
          ∀ (w : W) (z : B → ℂ), (MvPolynomial.aeval ((LINEZ.gC cs w) z)) P = (MvPolynomial.aeval z) P},
    add_mem' := @MilnorFibres.RealGoodForms.InvForms._proof_1 B W inst M inst_1 cs D,
    zero_mem' := MilnorFibres.RealGoodForms.InvForms._proof_2 cs D,
    smul_mem' := MilnorFibres.RealGoodForms.InvForms._proof_3 cs D }
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`LINEZ.gC`](VERIFY.md#def-linez-gc).

### File `MilnorFibres/ShortProofs/RealHypersurface.lean`

<a id="def-milnorfibres-realhypersurface-onlyzero"></a>
**`MilnorFibres.RealHypersurface.OnlyZero`** (line 25). The only critical point of the real form `P` in `ℂ^n` is `0`.

```lean
def MilnorFibres.RealHypersurface.OnlyZero : {B : Type} → [Fintype B] → MvPolynomial B ℝ → Prop :=
fun {B : Type} [Fintype B] (P : MvPolynomial B ℝ) ↦
  ∀ (x : B → ℂ), (∀ (i : B), (MvPolynomial.aeval x) ((MvPolynomial.pderiv i) P) = 0) → x = 0
```

<a id="def-milnorfibres-realhypersurface-lin"></a>
**`MilnorFibres.RealHypersurface.lin`** (line 84). The form with the coefficient vector `c`.

```lean
def MilnorFibres.RealHypersurface.lin : {B ι : Type} →
  [Fintype ι] → (ι → MvPolynomial B ℝ) → (ι → ℝ) → MvPolynomial B ℝ :=
fun {B ι : Type} [Fintype ι] (b : ι → MvPolynomial B ℝ) (c : ι → ℝ) ↦ ∑ k : ι, MvPolynomial.C (c k) * b k
```

### File `MilnorFibres/ShortProofs/RealQuadric.lean`

<a id="def-milnorfibres-realquadric-quad"></a>
**`MilnorFibres.RealQuadric.Quad`** (line 38). `{x : ⟨x, x⟩ = 1}`.

```lean
def MilnorFibres.RealQuadric.Quad : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℂ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦ {x : B → ℂ | 2 * (LOC6Z.bil M x) x = 1}
```

Uses: [`LOC6Z.bil`](VERIFY-DEFINITIONS.md#def-loc6z-bil).

<a id="def-milnorfibres-realquadric-realsphere"></a>
**`MilnorFibres.RealQuadric.RealSphere`** (line 41). The unit sphere of `V`.

```lean
def MilnorFibres.RealQuadric.RealSphere : {B : Type} → [Fintype B] → CoxeterMatrix B → Set (B → ℂ) :=
fun {B : Type} [Fintype B] (M : CoxeterMatrix B) ↦ {x : B → ℂ | x ∈ MilnorFibres.RealQuadric.Quad M ∧ MILROT.cjv x = x}
```

Uses: [`MilnorFibres.RealQuadric.Quad`](#def-milnorfibres-realquadric-quad), [`MILROT.cjv`](VERIFY.md#def-milrot-cjv).

<a id="def-milnorfibres-realquadric-rev"></a>
**`MilnorFibres.RealQuadric.reV`** (line 44). The vector of `V` of the real parts of the coordinates.

```lean
def MilnorFibres.RealQuadric.reV : {B : Type} → [Fintype B] → (B → ℂ) → B →₀ ℝ :=
fun {B : Type} [Fintype B] (x : B → ℂ) ↦ Finsupp.equivFunOnFinite.symm fun (i : B) ↦ (x i).re
```

<a id="def-milnorfibres-realquadric-imv"></a>
**`MilnorFibres.RealQuadric.imV`** (line 46). The vector of `V` of the imaginary parts of the coordinates.

```lean
def MilnorFibres.RealQuadric.imV : {B : Type} → [Fintype B] → (B → ℂ) → B →₀ ℝ :=
fun {B : Type} [Fintype B] (x : B → ℂ) ↦ Finsupp.equivFunOnFinite.symm fun (i : B) ↦ (x i).im
```

### File `MilnorFibres/ShortProofs/RotationQuotient.lean`

<a id="def-projq-cpl"></a>
**`PROJQ.Cpl`** (line 46). The complement of the hypersurface `{Q = 0}` in the projective space of `V_ℂ`, with the topology of a subspace.

```lean
@[reducible] def PROJQ.Cpl : {B : Type} → MvPolynomial B ℂ → Type :=
fun {B : Type} (Q : MvPolynomial B ℂ) ↦ { l : Projectivization ℂ (B → ℂ) // (MvPolynomial.eval l.rep) Q ≠ 0 }
```

### File `MilnorFibres/ShortProofs/SThreeAnnulus.lean`

<a id="def-milnorfibres-typeatwo-l1"></a>
**`MilnorFibres.TypeATwo.l1`** (line 39). The first coordinate as a polynomial.

```lean
def MilnorFibres.TypeATwo.l1 : {B : Type} → B → B → MvPolynomial B ℂ :=
fun {B : Type} (a b : B) ↦
  MvPolynomial.C Complex.I * (MvPolynomial.X a + MvPolynomial.C MilnorFibres.TypeATwo.om * MvPolynomial.X b)
```

Uses: [`MilnorFibres.TypeATwo.om`](#def-milnorfibres-typeatwo-om).

<a id="def-milnorfibres-typeatwo-l2"></a>
**`MilnorFibres.TypeATwo.l2`** (line 41). The second coordinate as a polynomial.

```lean
def MilnorFibres.TypeATwo.l2 : {B : Type} → B → B → MvPolynomial B ℂ :=
fun {B : Type} (a b : B) ↦
  MvPolynomial.C (-Complex.I) * (MvPolynomial.X a + MvPolynomial.C (MilnorFibres.TypeATwo.om ^ 2) * MvPolynomial.X b)
```

Uses: [`MilnorFibres.TypeATwo.om`](#def-milnorfibres-typeatwo-om).

<a id="def-milnorfibres-typeatwo-q0"></a>
**`MilnorFibres.TypeATwo.Q0`** (line 43). The form `P` of Example 1.3 in the coordinates of the simple roots.

```lean
def MilnorFibres.TypeATwo.Q0 : {B : Type} → B → B → MvPolynomial B ℂ :=
fun {B : Type} (a b : B) ↦
  (MilnorFibres.TypeATwo.l1 a b ^ 4 +
      MvPolynomial.C 2 * (MilnorFibres.TypeATwo.l1 a b * MilnorFibres.TypeATwo.l2 a b ^ 3)) *
    (MilnorFibres.TypeATwo.l2 a b ^ 4 +
      MvPolynomial.C 2 * (MilnorFibres.TypeATwo.l1 a b ^ 3 * MilnorFibres.TypeATwo.l2 a b))
```

Uses: [`MilnorFibres.TypeATwo.l2`](#def-milnorfibres-typeatwo-l2), [`MilnorFibres.TypeATwo.l1`](#def-milnorfibres-typeatwo-l1).

<a id="def-milnorfibres-typeatwo-ann"></a>
**`MilnorFibres.TypeATwo.Ann`** (line 282). The open annulus.

```lean
@[reducible] def MilnorFibres.TypeATwo.Ann : Type :=
{ s : ℂ // 1 < ‖s‖ ∧ ‖s‖ < 2 }
```

### File `MilnorFibres/ShortProofs/ShapesOfSThree.lean`

<a id="def-milnorfibres-typeatwo-statement"></a>
**`MilnorFibres.TypeATwo.Statement`** (line 169). The statement of Example 10.4 for the degree `D`, with the actions `A` on the complex.

```lean
def MilnorFibres.TypeATwo.Statement : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] →
            (cs : CoxeterSystem M W) →
              (D : ℕ) → ℕ → ((X : Type) → [TopologicalSpace X] → [MulAction (MILROT.GG cs D) X] → Prop) → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W)
    (D N : ℕ) (Cx : (X : Type) → [TopologicalSpace X] → [MulAction (MILROT.GG cs D) X] → Prop) ↦
  ∃ (V : Type) (x : Fintype V) (v : V → Fin 4 → ℝ) (s : MILROT.GG cs D ≃* ↥(PT4.Grp.combAut v)),
    N < Fintype.card V ∧
      PU6.IsPolytope v ∧
        Nat.card ↥(PT4.Grp.combAut v) = 48 ∧
          (∃ (Q : MvPolynomial B ℂ), MILROT.IsGood cs D Q) ∧
            (∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q),
                ∃ (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev), ∀ (g : MILROT.GG cs D) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) ∧
              Cx (PT4.G.Cls v) ∧
                Nonempty (PT4.G.Cls0 v ≃ₜ MilnorFibres.TypeATwo.Ann) ∧
                  (∀ (H : Subgroup (MILROT.GG cs D)),
                      H ≠ ⊥ →
                        ((∃ (c : PT4.G.Cls v), ∀ h ∈ H, s h • c = c) ↔
                          ∃ (r : W) (ζ : ↥(rootsOfUnity D ℂ)),
                            cs.IsReflection r ∧ (↑↑ζ = 1 ∨ ↑↑ζ = -1) ∧ H = Subgroup.zpowers (CONN.gw cs D r ζ))) ∧
                    {H : Subgroup (MILROT.GG cs D) | H ≠ ⊥ ∧ ∃ (c : PT4.G.Cls v), ∀ h ∈ H, s h • c = c}.ncard = 6 ∧
                      ∀ (r : W) (ζ : ↥(rootsOfUnity D ℂ)),
                        cs.IsReflection r →
                          ↑↑ζ = 1 ∨ ↑↑ζ = -1 →
                            ∀ (Q : MvPolynomial B ℂ) (hQ : MILROT.IsGood cs D Q) (Θ : PT4.G.Cls v ≃ₜ ↥hQ.Lev),
                              (∀ (g : MILROT.GG cs D) (c : PT4.G.Cls v), Θ (s g • c) = g • Θ c) →
                                (∃ (y : B → ℂ),
                                    y ≠ 0 ∧
                                      (∀ (z : B → ℂ), CONN.gw cs D r ζ • z = z ↔ ∃ (c : ℂ), z = c • y) ∧
                                        ∀ (c : ℂ), (MvPolynomial.eval (c • y)) Q = c ^ 8) ∧
                                  Nat.card { y : ↥hQ.Lev // CONN.gw cs D r ζ • y = y } = 8 ∧
                                    (∀ (g : MILROT.GG cs D),
                                        g ∈ Subgroup.normalizer ↑(Subgroup.zpowers (CONN.gw cs D r ζ)) ↔
                                          g.1 = 1 ∨ g.1 = r) ∧
                                      Nat.card ↥(Subgroup.normalizer ↑(Subgroup.zpowers (CONN.gw cs D r ζ))) = 16 ∧
                                        (∀ (y y' : ↥hQ.Lev),
                                            CONN.gw cs D r ζ • y = y →
                                              CONN.gw cs D r ζ • y' = y' →
                                                ∃ g ∈ Subgroup.normalizer ↑(Subgroup.zpowers (CONN.gw cs D r ζ)),
                                                  g • y = y') ∧
                                          ∃ (V' : Type) (x : Fintype V') (v' : V' → Fin 5 → ℝ) (e : V → V') (res :
                                            PT4.G.Cls v' → PT4.G.Cls v),
                                            N < Fintype.card V' ∧
                                              PU6.IsPolytope v' ∧
                                                PT4.Mp.IsRes v v' e res ∧
                                                  Nat.card ↥(PT4.Grp.combAut v') = 16 ∧
                                                    Nat.card (PT4.G.Cls v') = 8 ∧
                                                      Nat.card (PT4.G.Cls0 v') = 1 ∧
                                                        Function.Injective res ∧
                                                          (fun (c : PT4.G.Cls v') ↦ Θ (res c)) '' Set.univ =
                                                            {y : ↥hQ.Lev | CONN.gw cs D r ζ • y = y}
```

Uses: [`MILROT.instDistribMulActionGGForallComplex`](VERIFY.md#def-milrot-instdistribmulactionggforallcomplex), [`MILROT.IsGood.Lev`](VERIFY.md#def-milrot-isgood-lev), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`PT4.Mp.IsRes`](VERIFY.md#def-pt4-mp-isres), [`PT4.G.Cls0`](VERIFY.md#def-pt4-g-cls0), [`PT4.G.instTopologicalSpaceCls0`](VERIFY.md#def-pt4-g-insttopologicalspacecls0), [`PT4.G.instTopologicalSpaceCls`](VERIFY.md#def-pt4-g-insttopologicalspacecls), [`CONN.viaS`](VERIFY.md#def-conn-vias), [`MILROT.GG`](VERIFY.md#def-milrot-gg), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`MilnorFibres.TypeATwo.Ann`](#def-milnorfibres-typeatwo-ann), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact), [`MILROT.IsGood`](VERIFY.md#def-milrot-isgood), [`MILROT.instGroupGG`](VERIFY.md#def-milrot-instgroupgg), [`CONN.gw`](VERIFY.md#def-conn-gw), [`PU6.IsPolytope`](VERIFY.md#def-pu6-ispolytope).

### File `MilnorFibres/ShortProofs/ShearProduct.lean`

<a id="def-milnorfibres-shearproduct-isshearr"></a>
**`MilnorFibres.ShearProduct.IsShearR`** (line 652). **the shears** `σ'_t`: `Q^A(σ'_t z) = Q^A(z) + i t Re Q^A(z)` on `St(A)`, for each facet `A` at `z`.

```lean
structure MilnorFibres.ShearProduct.IsShearR {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ)
  (S : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)) : Prop
number of parameters: 10
fields:
  MilnorFibres.ShearProduct.IsShearR.star : ∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      ∀ z ∈ FLATCHARTS.Stc χ st m A,
        (S t) z ∈ FLATCHARTS.Stc χ st m A ∧
          ∀ a ∈ A,
            FLATCHARTS.QU χ st m A ((S t) z) a =
              FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re
  MilnorFibres.ShearProduct.IsShearR.zero : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (S 0) z = z
  MilnorFibres.ShearProduct.IsShearR.add : ∀ (s t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (S (s + t)) z = (S s) ((S t) z)
  MilnorFibres.ShearProduct.IsShearR.cont : Continuous fun (p : ℝ × (B →₀ ℝ) × (B →₀ ℝ)) ↦ (S p.1) p.2
constructor:
  MilnorFibres.ShearProduct.IsShearR.mk {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W]
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {st : B → B} {m : ℕ}
    {S : ℝ → (B →₀ ℝ) × (B →₀ ℝ) ≃ₜ (B →₀ ℝ) × (B →₀ ℝ)}
    (star :
      ∀ (t : ℝ) (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
        ∀ z ∈ FLATCHARTS.Stc χ st m A,
          (S t) z ∈ FLATCHARTS.Stc χ st m A ∧
            ∀ a ∈ A,
              FLATCHARTS.QU χ st m A ((S t) z) a =
                FLATCHARTS.QU χ st m A z a + Complex.I * ↑t * ↑(FLATCHARTS.QU χ st m A z a).re)
    (zero : ∀ (z : (B →₀ ℝ) × (B →₀ ℝ)), (S 0) z = z)
    (add : ∀ (s t : ℝ) (z : (B →₀ ℝ) × (B →₀ ℝ)), (S (s + t)) z = (S s) ((S t) z))
    (cont : Continuous fun (p : ℝ × (B →₀ ℝ) × (B →₀ ℝ)) ↦ (S p.1) p.2) : MilnorFibres.ShearProduct.IsShearR cs χ st m S
```

Uses: [`FLATCHARTS.vtop`](VERIFY-DEFINITIONS.md#def-flatcharts-vtop), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`FLATCHARTS.Stc`](VERIFY-DEFINITIONS.md#def-flatcharts-stc), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `MilnorFibres/ShortProofs/SingularPoints.lean`

<a id="def-milnorfibres-singularpoints-a3point"></a>
**`MilnorFibres.SingularPoints.A3Point`** (line 44). `F` has an `A₃` point at `x`, for the complement `T` of the line `ℂx`: there are holomorphic coordinates `z_1, …, z_k` of `T` at `0` (`k = dim T ≥ 2` analytic functions, `0` at `0`, with linearly independent differentials at `0`) with `F(x + y) = z_j ^ 4 + ∑_{i ≠ j} z_i ^ 2` for `y ∈ T` near `0`; `j` is the coordinate with the number 1 of the text.

```lean
def MilnorFibres.SingularPoints.A3Point : {V : Type} →
  [inst : NormedAddCommGroup V] → [inst_1 : NormedSpace ℂ V] → Submodule ℂ V → (V → ℂ) → V → Prop :=
fun {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : Submodule ℂ V) (F : V → ℂ) (x : V) ↦
  ∃ (k : ℕ) (z : Fin k → ↥T → ℂ) (j : Fin k),
    2 ≤ k ∧
      k = Module.finrank ℂ ↥T ∧
        (∀ (i : Fin k), AnalyticAt ℂ (z i) 0 ∧ z i 0 = 0) ∧
          (LinearIndependent ℂ fun (i : Fin k) ↦ fderiv ℂ (z i) 0) ∧
            ∀ᶠ (y : ↥T) in nhds 0, F (x + ↑y) = z j y ^ 4 + ∑ i ∈ Finset.univ.erase j, z i y ^ 2
```

### File `MilnorFibres/ShortProofs/SphereQuotient.lean`

<a id="def-milnorfibres-spherequotient-sec"></a>
**`MilnorFibres.SphereQuotient.sec`** (line 49). A vector with the ratio `s`.

```lean
def MilnorFibres.SphereQuotient.sec : OnePoint ℂ → MilnorFibres.RankTwoQuotient.V2 :=
fun (s : OnePoint ℂ) ↦ s.elim (1, 0) fun (t : ℂ) ↦ (t, 1)
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-spherequotient-ac"></a>
**`MilnorFibres.SphereQuotient.ac`** (line 75). The action on the coordinates `(z_1, z_2)`.

```lean
def MilnorFibres.SphereQuotient.ac : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          {a b : B} →
            (∀ (i : B), i = a ∨ i = b) →
              a ≠ b → CoxeterSystem M W → W → MilnorFibres.RankTwoQuotient.V2 → MilnorFibres.RankTwoQuotient.V2 :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b)
    (hab : a ≠ b) (cs : CoxeterSystem M W) (w : W) (x : MilnorFibres.RankTwoQuotient.V2) ↦
  (MilnorFibres.TypeATwo.T hB hab) ((LINEZ.gC cs w) ((MilnorFibres.TypeATwo.T hB hab).symm x))
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.TypeATwo.T`](#def-milnorfibres-typeatwo-t).

<a id="def-milnorfibres-spherequotient-sphereact"></a>
**`MilnorFibres.SphereQuotient.sphereAct`** (line 89). The action of `W` on the sphere of the lines of `V_ℂ`, in the coordinate `t = z_1/z_2`.

```lean
@[reducible] def MilnorFibres.SphereQuotient.sphereAct : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → CoxeterSystem M W → MulAction W (OnePoint ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {a b : B}
    (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W) ↦
  {
    smul := fun (w : W) (s : OnePoint ℂ) ↦
      MilnorFibres.RankTwoQuotient.ratio
        (MilnorFibres.SphereQuotient.ac hB hab cs w (MilnorFibres.SphereQuotient.sec s)),
    mul_smul := MilnorFibres.SphereQuotient.sphereAct._proof_1 hB hab cs,
    one_smul := MilnorFibres.SphereQuotient.sphereAct._proof_2 hB hab cs }
```

Uses: [`MilnorFibres.RankTwoQuotient.ratio`](#def-milnorfibres-ranktwoquotient-ratio), [`MilnorFibres.SphereQuotient.ac`](#def-milnorfibres-spherequotient-ac), [`MilnorFibres.SphereQuotient.sec`](#def-milnorfibres-spherequotient-sec).

<a id="def-milnorfibres-spherequotient-sq"></a>
**`MilnorFibres.SphereQuotient.SQ`** (line 368). The quotient of a set of the sphere by `W`.

```lean
@[reducible] def MilnorFibres.SphereQuotient.SQ : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] →
          [Finite W] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → CoxeterSystem M W → Set (OnePoint ℂ) → Type :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {a b : B}
    (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) (cs : CoxeterSystem M W) (S : Set (OnePoint ℂ)) ↦
  Quot fun (s s' : ↑S) ↦ ∃ (w : W), SMul.smul w ↑s = ↑s'
```

Uses: [`MilnorFibres.SphereQuotient.sphereAct`](#def-milnorfibres-spherequotient-sphereact).

### File `MilnorFibres/ShortProofs/SpheresAndClusters.lean`

<a id="def-milnorfibres-spheresandclusters-nu"></a>
**`MilnorFibres.SpheresAndClusters.nu`** (line 58). The numbering of the nodes.

```lean
@[reducible] def MilnorFibres.SpheresAndClusters.nu : {B : Type} → [inst : Fintype B] → B ≃ Fin (Fintype.card B) :=
fun {B : Type} [Fintype B] ↦ Fintype.equivFin B
```

<a id="def-milnorfibres-spheresandclusters-lin"></a>
**`MilnorFibres.SpheresAndClusters.lin`** (line 61). The action of `w` on `V_ℂ` in the numbered coordinates.

```lean
def MilnorFibres.SpheresAndClusters.lin : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] → CoxeterSystem M W → W → (Fin (Fintype.card B) → ℂ) →ₗ[ℂ] Fin (Fintype.card B) → ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (w : W) ↦
  LinearMap.funLeft ℂ ℂ ⇑MilnorFibres.SpheresAndClusters.nu.symm ∘ₗ
    ↑(LINEZ.gC cs w) ∘ₗ LinearMap.funLeft ℂ ℂ ⇑MilnorFibres.SpheresAndClusters.nu
```

Uses: [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.SpheresAndClusters.nu`](#def-milnorfibres-spheresandclusters-nu).

<a id="def-milnorfibres-spheresandclusters-mathom"></a>
**`MilnorFibres.SpheresAndClusters.matHom`** (line 66). The matrices of the elements of `W`.

```lean
def MilnorFibres.SpheresAndClusters.matHom : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [Finite W] → CoxeterSystem M W → W →* Matrix (Fin (Fintype.card B)) (Fin (Fintype.card B)) ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  { toFun := fun (w : W) ↦ LinearMap.toMatrix' (MilnorFibres.SpheresAndClusters.lin cs w),
    map_one' := MilnorFibres.SpheresAndClusters.matHom._proof_3 cs,
    map_mul' := MilnorFibres.SpheresAndClusters.matHom._proof_4 cs }
```

Uses: [`MilnorFibres.SpheresAndClusters.lin`](#def-milnorfibres-spheresandclusters-lin).

<a id="def-milnorfibres-spheresandclusters-rep"></a>
**`MilnorFibres.SpheresAndClusters.rep`** (line 79). `W` as a group of complex matrices: the homomorphism `W → GL_n(ℂ)` of the complexified reflection representation.

```lean
@[irreducible] def MilnorFibres.SpheresAndClusters.rep : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} → [inst_2 : Group W] → [Finite W] → CoxeterSystem M W → W →* GL (Fin (Fintype.card B)) ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  (MilnorFibres.SpheresAndClusters.matHom cs).toHomUnits
```

Uses: [`MilnorFibres.SpheresAndClusters.matHom`](#def-milnorfibres-spheresandclusters-mathom).

<a id="def-milnorfibres-spheresandclusters-gr"></a>
**`MilnorFibres.SpheresAndClusters.Gr`** (line 86). The group of matrices.

```lean
@[reducible] def MilnorFibres.SpheresAndClusters.Gr : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] → [Finite W] → CoxeterSystem M W → Subgroup (GL (Fin (Fintype.card B)) ℂ) :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] (cs : CoxeterSystem M W) ↦
  (MilnorFibres.SpheresAndClusters.rep cs).range
```

Uses: [`MilnorFibres.SpheresAndClusters.rep`](#def-milnorfibres-spheresandclusters-rep).

<a id="def-milnorfibres-spheresandclusters-cxinv"></a>
**`MilnorFibres.SpheresAndClusters.cxInv`** (line 188). The complex invariants in the numbered coordinates.

```lean
def MilnorFibres.SpheresAndClusters.cxInv : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          PaperII.BasicInvariants cs → Fin (Fintype.card B) → MvPolynomial (Fin (Fintype.card B)) ℂ :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (f : PaperII.BasicInvariants cs)
    (i : Fin (Fintype.card B)) ↦
  (MvPolynomial.rename ⇑MilnorFibres.SpheresAndClusters.nu) ((MvPolynomial.map (algebraMap ℝ ℂ)) (f.generators i))
```

Uses: [`MilnorFibres.SpheresAndClusters.nu`](#def-milnorfibres-spheresandclusters-nu), [`PaperII.BasicInvariants`](VERIFY-DEFINITIONS.md#def-paperii-basicinvariants).

### File `MilnorFibres/ShortProofs/StageEmbedding.lean`

<a id="def-milnorfibres-stageembedding-fixc"></a>
**`MilnorFibres.StageEmbedding.FixC`** (line 36). The chains of the faces that `H` fixes.

```lean
def MilnorFibres.StageEmbedding.FixC : {G V : Type} →
  [inst : Group G] →
    [Fintype V] →
      [inst_2 : DecidableEq V] →
        [inst_3 : MulAction G V] →
          (K : Finset (Finset V)) → [N3REC.GInv G K] → Subgroup G → Finset (Finset (N3REC.Fc K)) :=
fun {G V : Type} [Group G] [Fintype V] [DecidableEq V] [MulAction G V] (K : Finset (Finset V)) [N3REC.GInv G K]
    (H : Subgroup G) ↦
  {c ∈ N3REC.chK K | ∀ q ∈ c, ∀ g ∈ H, g • q = q}
```

Uses: [`N3REC.Fc`](VERIFY-DEFINITIONS.md#def-n3rec-fc), [`N3REC.chK`](VERIFY-DEFINITIONS.md#def-n3rec-chk), [`N3REC.GInv`](VERIFY.md#def-n3rec-ginv), [`N3REC.instMulActionFcOfGInv`](VERIFY-DEFINITIONS.md#def-n3rec-instmulactionfcofginv), [`N3REC.instFintypeFc`](VERIFY-DEFINITIONS.md#def-n3rec-instfintypefc), [`N3REC.instLinearOrderFc`](VERIFY-DEFINITIONS.md#def-n3rec-instlinearorderfc).

<a id="def-milnorfibres-stageembedding-emb"></a>
**`MilnorFibres.StageEmbedding.emb`** (line 112). The printed map `∑ t_v v ↦ Ψ(∑ t_v ρ_1(v))`.

```lean
def MilnorFibres.StageEmbedding.emb : {B W : Type} →
  [inst : Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst_2 : Group W] →
          [inst_3 : Finite W] →
            {cs : CoxeterSystem M W} →
              (χ : F16.Bicolouring cs) →
                {m : ℕ} → CLCHART.VC cs ≃ₜ CLCHART.VC cs → HXP3T95HT.R (MILROT.Kx χ m) → B → ℂ :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] [Finite W] {cs : CoxeterSystem M W}
    (χ : F16.Bicolouring cs) {m : ℕ} (Φ' : CLCHART.VC cs ≃ₜ CLCHART.VC cs) (x : HXP3T95HT.R (MILROT.Kx χ m)) ↦
  (MILROT.Ps Φ').symm (∑ v : MILROT.VT χ m, ↑x v • MILROT.rc χ (MILROT.vv v))
```

Uses: [`HXP3T95HW.Coord`](VERIFY.md#def-hxp3t95hw-coord), [`MILROT.instFintypeVT`](VERIFY.md#def-milrot-instfintypevt), [`MILROT.vv`](VERIFY.md#def-milrot-vv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`CLCHART.VC`](VERIFY.md#def-clchart-vc), [`HXP3T95HT.R`](VERIFY.md#def-hxp3t95ht-r), [`CLCHART.instTopologicalSpaceVC`](VERIFY.md#def-clchart-insttopologicalspacevc), [`MILROT.VT`](VERIFY.md#def-milrot-vt), [`MILROT.Kx`](VERIFY.md#def-milrot-kx), [`MILROT.rc`](VERIFY-DEFINITIONS.md#def-milrot-rc), [`MILROT.Ps`](VERIFY-DEFINITIONS.md#def-milrot-ps).

### File `MilnorFibres/ShortProofs/StarProjection.lean`

<a id="def-plz5-stardata"></a>
**`PLZ5.StarData`** (line 47). **The data of Lemma A.6.** `κ c` sends the places of the component `W_c` of `W'` to the places of `W` (the inverse of `x ↦ x'`), and `τ c x'` is the coefficient of `ω_i` that the projection onto `V'` forgets.

```lean
def PLZ5.StarData : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) →
                          ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) → ((c : Fin r) → ℤ × ↑(P c) → ℝ) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ) ↦
  LINKM.LABELS cs χ st m i P s' κ τ ∧
    LINKM.CLUSTERS cs χ st m i P s' κ ∧
      LINKM.FACETS cs χ st m i P s' κ τ ∧
        LINKM.WALLS cs χ st m i P s' κ τ ∧
          PLZ5.NEXT cs χ st m i P s' κ ∧
            PLZ5.BLK cs χ m P κ ∧
              (χ.colour i = false → PLZ5.ST1 cs χ st m i ∧ PLZ5.DV cs χ m i P κ ∧ PLZ5.BKX cs χ m P κ)
```

Uses: [`PLZ5.BKX`](VERIFY-DEFINITIONS.md#def-plz5-bkx), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`PLZ5.BLK`](VERIFY-DEFINITIONS.md#def-plz5-blk), [`LINKM.LABELS`](#def-linkm-labels), [`LINKM.CLUSTERS`](#def-linkm-clusters), [`LINKM.WALLS`](#def-linkm-walls), [`LINKM.FACETS`](#def-linkm-facets), [`PLZ5.DV`](VERIFY-DEFINITIONS.md#def-plz5-dv), [`PLZ5.NEXT`](VERIFY-DEFINITIONS.md#def-plz5-next), [`PLZ5.ST1`](VERIFY-DEFINITIONS.md#def-plz5-st1).

<a id="def-plz5-linkfacet"></a>
**`PLZ5.LinkFacet`** (line 53). **`F = (A ∖ v)'`**: `F` is a family of facets `F c` of the complexes of the components of `W'`, and the isomorphism of Lemma A.6 (5), read from the complex of `W'` to the link of `v`, sends `F` to `A ∖ v`; that is, `A` is `v` with the images of the vertices of `F`.

```lean
def PLZ5.LinkFacet : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) →
                          ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                            ((c : Fin r) → ℤ × ↑(P c) → ℝ) →
                              Finset (TUBE.Vx B) → ((c : Fin r) → Finset (TUBE.Vx ↑(P c))) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ)
    (A : Finset (TUBE.Vx B)) (F : (c : Fin r) → Finset (TUBE.Vx ↑(P c))) ↦
  (∀ (c : Fin r), ↑(F c) ∈ VIII11M.Fcs (FUSSLINK.pchi χ (P c)) (s' c) m) ∧
    ↑A = LINKM.Star χ st m i κ τ 1 fun (c : Fin r) ↦ ↑(F c)
```

Uses: [`F13.parabolic`](#def-f13-parabolic), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`VIII11M.Fcs`](VERIFY.md#def-viii11m-fcs), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx), [`LINKM.Star`](#def-linkm-star).

<a id="def-plz5-isstarproj"></a>
**`PLZ5.IsStarProj`** (line 59). **The definition of `P_v` in the paper**, for the star data `(κ, τ)`: for `z ∈ St(A) ∩ St(v)` the point `P_v(z)` lies in `St((A ∖ v)')`, and `Q^((A ∖ v)')(P_v(z)) = Q^A(z)|_(A ∖ v)`, where a vertex of `(A ∖ v)'` is matched with its image `ph κ τ` in `A ∖ v`.

```lean
def PLZ5.IsStarProj : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      [Finite W] →
        {M : CoxeterMatrix B} →
          (cs : CoxeterSystem M W) →
            F16.Bicolouring cs →
              (B → B) →
                ℕ →
                  B →
                    {r : ℕ} →
                      (P : Fin r → Set B) →
                        ((c : Fin r) → ↑(P c) → ↑(P c)) →
                          ((c : Fin r) → ℤ × ↑(P c) → ℤ × B) →
                            ((c : Fin r) → ℤ × ↑(P c) → ℝ) →
                              ((B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) → Prop :=
fun {B W : Type} [Fintype B] [Group W] [Finite W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (χ : F16.Bicolouring cs) (st : B → B) (m : ℕ) (i : B) {r : ℕ} (P : Fin r → Set B)
    (s' : (c : Fin r) → ↑(P c) → ↑(P c)) (κ : (c : Fin r) → ℤ × ↑(P c) → ℤ × B) (τ : (c : Fin r) → ℤ × ↑(P c) → ℝ)
    (Pv : (B →₀ ℝ) × (B →₀ ℝ) → (c : Fin r) → (↑(P c) →₀ ℝ) × (↑(P c) →₀ ℝ)) ↦
  ∀ z ∈ PLZ5.StV cs χ st m i,
    ∀ (A : Finset (Set ((ℤ × B) × (B →₀ ℝ)))),
      z ∈ FLATCHARTS.Stc χ st m A →
        ∀ (F : (c : Fin r) → Finset (TUBE.Vx ↑(P c))),
          PLZ5.LinkFacet cs χ st m i P s' κ τ A F →
            ∀ (c : Fin r),
              Pv z c ∈ FLATCHARTS.Stc (FUSSLINK.pchi χ (P c)) (s' c) m (F c) ∧
                ∀ x ∈ F c,
                  FLATCHARTS.QU (FUSSLINK.pchi χ (P c)) (s' c) m (F c) (Pv z c) x =
                    FLATCHARTS.QU χ st m A z (LINKM.ph cs i κ τ 1 c x)
```

Uses: [`LINKM.ph`](#def-linkm-ph), [`FLATCHARTS.QU`](VERIFY-DEFINITIONS.md#def-flatcharts-qu), [`F13.parabolic`](#def-f13-parabolic), [`PLZ5.StV`](VERIFY-DEFINITIONS.md#def-plz5-stv), [`F13.restrictMatrix`](#def-f13-restrictmatrix), [`PLZ5.LinkFacet`](#def-plz5-linkfacet), [`FLATCHARTS.Stc`](VERIFY-DEFINITIONS.md#def-flatcharts-stc), [`FUSSLINK.pchi`](#def-fusslink-pchi), [`FUSSLINK.setFin`](#def-fusslink-setfin), [`FUSSLINK.pcs`](#def-fusslink-pcs), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`TUBE.Vx`](VERIFY-DEFINITIONS.md#def-tube-vx).

<a id="def-plz5-iswall"></a>
**`PLZ5.IsWall`** (line 185). **The functions of the wall lemma, with one free common scale**: `p` has the properties of the functions `p_l` of Lemma 5.3 on the tube of the chamber `C` (for `l` of colour 1 the function `q_l` is `i^m p_l`): real and positive on `C`, zero on the wall `H_l`, `α_l^(m+1)` times a unit near the open wall, and the monodromy of the half turns.

```lean
structure PLZ5.IsWall {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (χ : F16.Bicolouring cs) (m : ℕ) (p : B → (B → ℂ) → ℂ) : Prop
number of parameters: 11
fields:
  PLZ5.IsWall.bv : ∀ (l : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p l)
  PLZ5.IsWall.pos : ∀ (l : B), ∀ y ∈ OBEDGE.oCh M, (p l (OBEDGE.re2c y)).im = 0 ∧ 0 < (p l (OBEDGE.re2c y)).re
  PLZ5.IsWall.zero : ∀ (l : B), ∀ z ∈ closure (OBEDGE.tube M), (CLFOLDOPP.pr M (F16.simpleRoot l)) z = 0 → p l z = 0
  PLZ5.IsWall.loc : ∀ (j : B),
      ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ),
        IsOpen N ∧
          (∀ (x : B → ℝ),
              (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                (∀ (k : B), k ≠ j → 0 < (OBEDGE.prR M (F16.simpleRoot k)) x) → OBEDGE.re2c x ∈ N) ∧
            AnalyticOnNhd ℂ e N ∧
              (∀ z ∈ N, e z ≠ 0) ∧
                ∀ z ∈ N ∩ OBEDGE.tube M, p j z = (CLFOLDOPP.pr M (F16.simpleRoot j)) z ^ (m + 1) * e z
  PLZ5.IsWall.turn : ∀ (j k : B),
      HREALM.IsTurnm cs χ m 1 j (fun (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z)
        (Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k)
constructor:
  PLZ5.IsWall.mk {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Finite W] {M : CoxeterMatrix B}
    {cs : CoxeterSystem M W} {χ : F16.Bicolouring cs} {m : ℕ} {p : B → (B → ℂ) → ℂ}
    (bv : ∀ (l : B), BOUNDM.BVm cs χ m (OBEDGE.tube M) (p l))
    (pos : ∀ (l : B), ∀ y ∈ OBEDGE.oCh M, (p l (OBEDGE.re2c y)).im = 0 ∧ 0 < (p l (OBEDGE.re2c y)).re)
    (zero : ∀ (l : B), ∀ z ∈ closure (OBEDGE.tube M), (CLFOLDOPP.pr M (F16.simpleRoot l)) z = 0 → p l z = 0)
    (loc :
      ∀ (j : B),
        ∃ (N : Set (B → ℂ)) (e : (B → ℂ) → ℂ),
          IsOpen N ∧
            (∀ (x : B → ℝ),
                (OBEDGE.prR M (F16.simpleRoot j)) x = 0 →
                  (∀ (k : B), k ≠ j → 0 < (OBEDGE.prR M (F16.simpleRoot k)) x) → OBEDGE.re2c x ∈ N) ∧
              AnalyticOnNhd ℂ e N ∧
                (∀ z ∈ N, e z ≠ 0) ∧
                  ∀ z ∈ N ∩ OBEDGE.tube M, p j z = (CLFOLDOPP.pr M (F16.simpleRoot j)) z ^ (m + 1) * e z)
    (turn :
      ∀ (j k : B),
        HREALM.IsTurnm cs χ m 1 j (fun (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z)
          (Z3Wall.Tq χ m (fun (k : B) (z : B → ℂ) ↦ ODDPLAN.uS χ m k * p k z) j k)) :
    PLZ5.IsWall cs χ m p
```

Uses: [`BOUNDM.BVm`](VERIFY.md#def-boundm-bvm), [`CLFOLDOPP.pr`](VERIFY.md#def-clfoldopp-pr), [`OBEDGE.prR`](#def-obedge-prr), [`OBEDGE.oCh`](#def-obedge-och), [`Z3Wall.Tq`](VERIFY-DEFINITIONS.md#def-z3wall-tq), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`OBEDGE.re2c`](#def-obedge-re2c), [`ODDPLAN.uS`](VERIFY.md#def-oddplan-us), [`HREALM.IsTurnm`](#def-hrealm-isturnm), [`F16.simpleRoot`](VERIFY.md#def-f16-simpleroot), [`OBEDGE.tube`](VERIFY.md#def-obedge-tube).

### File `MilnorFibres/ShortProofs/Translations.lean`

<a id="def-milnorfibres-translations-tr"></a>
**`MilnorFibres.Translations.Tr`** (line 39). The points `z` with `ψ_a(z) > 0` and `ψ_a(z) + Re u_a > 0` for `a` in `A₀`.

```lean
def MilnorFibres.Translations.Tr : {B W : Type} →
  [Fintype B] →
    {M : CoxeterMatrix B} →
      [inst : Group W] →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs →
            (B → B) →
              ℕ → Finset (Set ((ℤ × B) × (B →₀ ℝ))) → (Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) → Set ((B →₀ ℝ) × (B →₀ ℝ)) :=
fun {B W : Type} [Fintype B] {M : CoxeterMatrix B} [Group W] {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (A₀ : Finset (Set ((ℤ × B) × (B →₀ ℝ)))) (u : Set ((ℤ × B) × (B →₀ ℝ)) → ℂ) ↦
  {z : (B →₀ ℝ) × (B →₀ ℝ) | ∀ a ∈ A₀, 0 < FLATCHARTS.psiV χ st m z a ∧ 0 < FLATCHARTS.psiV χ st m z a + (u a).re}
```

Uses: [`FLATCHARTS.psiV`](VERIFY-DEFINITIONS.md#def-flatcharts-psiv), [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring).

### File `MilnorFibres/ShortProofs/TrivialActions.lean`

<a id="def-milnorfibres-trivialactions-nm"></a>
**`MilnorFibres.TrivialActions.Nm`** (line 95). The group `N_W(W_X)`.

```lean
@[reducible] def MilnorFibres.TrivialActions.Nm : {B W : Type} →
  {M : CoxeterMatrix B} → [inst : Group W] → CoxeterSystem M W → Submodule ℝ (B →₀ ℝ) → Subgroup W :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (X : Submodule ℝ (B →₀ ℝ)) ↦
  Subgroup.normalizer ↑(CONN.WX cs X)
```

Uses: [`CONN.WX`](VERIFY.md#def-conn-wx).

<a id="def-milnorfibres-trivialactions-wx1"></a>
**`MilnorFibres.TrivialActions.WX1`** (line 97). `W_X × 1` in `N_W(W_X) × μ_D`.

```lean
def MilnorFibres.TrivialActions.WX1 : {B W : Type} →
  {M : CoxeterMatrix B} →
    [inst : Group W] →
      (cs : CoxeterSystem M W) →
        (D : ℕ) →
          (X : Submodule ℝ (B →₀ ℝ)) → Subgroup (↥(MilnorFibres.TrivialActions.Nm cs X) × ↥(rootsOfUnity D ℂ)) :=
fun {B W : Type} {M : CoxeterMatrix B} [Group W] (cs : CoxeterSystem M W) (D : ℕ) (X : Submodule ℝ (B →₀ ℝ)) ↦
  ((CONN.WX cs X).subgroupOf (MilnorFibres.TrivialActions.Nm cs X)).prod ⊥
```

Uses: [`MilnorFibres.TrivialActions.Nm`](#def-milnorfibres-trivialactions-nm), [`CONN.WX`](VERIFY.md#def-conn-wx).

<a id="def-milnorfibres-trivialactions-triv"></a>
**`MilnorFibres.TrivialActions.Triv`** (line 99). The elements of `N_W(W_X) × μ_D` that act trivially on the shape space of `P_X`.

```lean
def MilnorFibres.TrivialActions.Triv : {B W : Type} →
  [inst : Fintype B] →
    {M : CoxeterMatrix B} →
      [inst_1 : Group W] →
        {cs : CoxeterSystem M W} →
          {D : ℕ} →
            {X : Submodule ℝ (B →₀ ℝ)} →
              {Q : MvPolynomial B ℂ} →
                {N : ℕ} →
                  CONN.ParP Q cs D N X → Subgroup (↥(MilnorFibres.TrivialActions.Nm cs X) × ↥(rootsOfUnity D ℂ)) :=
fun {B W : Type} [inst : Fintype B] {M : CoxeterMatrix B} [inst_1 : Group W] {cs : CoxeterSystem M W} {D : ℕ}
    {X : Submodule ℝ (B →₀ ℝ)} {Q : MvPolynomial B ℂ} {N : ℕ} (x : CONN.ParP Q cs D N X) ↦
  {
    carrier :=
      {g : ↥(MilnorFibres.TrivialActions.Nm cs X) × ↥(rootsOfUnity D ℂ) | ∀ (c : PT4.G.Cls x.v), x.s g • c = c},
    mul_mem' := @MilnorFibres.TrivialActions.Triv._proof_2 B W inst M inst_1 cs D X Q N x,
    one_mem' := MilnorFibres.TrivialActions.Triv._proof_3 x,
    inv_mem' := @MilnorFibres.TrivialActions.Triv._proof_4 B W inst M inst_1 cs D X Q N x }
```

Uses: [`MilnorFibres.TrivialActions.Nm`](#def-milnorfibres-trivialactions-nm), [`CONN.ParP`](VERIFY.md#def-conn-parp), [`PT4.Grp.combAut`](VERIFY.md#def-pt4-grp-combaut), [`CONN.WX`](VERIFY.md#def-conn-wx), [`PT4.G.Cls`](VERIFY.md#def-pt4-g-cls), [`PL.N1.clsAct`](VERIFY.md#def-pl-n1-clsact).

### File `MilnorFibres/ShortProofs/TypeATwo.lean`

<a id="def-milnorfibres-typeatwo-om"></a>
**`MilnorFibres.TypeATwo.om`** (line 45). `ω = exp(2πi/3)`.

```lean
def MilnorFibres.TypeATwo.om : ℂ :=
{ re := -1 / 2, im := √3 / 2 }
```

<a id="def-milnorfibres-typeatwo-tt"></a>
**`MilnorFibres.TypeATwo.TT`** (line 72). The coordinates: `α_a ↦ (i, -i)`, `α_b ↦ (iω, -iω²)`.

```lean
def MilnorFibres.TypeATwo.TT : {B : Type} → B → B → (B → ℂ) →ₗ[ℂ] MilnorFibres.RankTwoQuotient.V2 :=
fun {B : Type} (a b : B) ↦
  {
    toFun := fun (z : B → ℂ) ↦
      (Complex.I * (z a + MilnorFibres.TypeATwo.om * z b), -Complex.I * (z a + MilnorFibres.TypeATwo.om ^ 2 * z b)),
    map_add' := MilnorFibres.TypeATwo.TT._proof_1 a b, map_smul' := MilnorFibres.TypeATwo.TT._proof_2 a b }
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.TypeATwo.om`](#def-milnorfibres-typeatwo-om).

<a id="def-milnorfibres-typeatwo-ts"></a>
**`MilnorFibres.TypeATwo.TS`** (line 77). The inverse coordinates.

```lean
def MilnorFibres.TypeATwo.TS : {B : Type} → [DecidableEq B] → B → B → MilnorFibres.RankTwoQuotient.V2 →ₗ[ℂ] B → ℂ :=
fun {B : Type} [DecidableEq B] (a b : B) ↦
  {
    toFun := fun (w : MilnorFibres.RankTwoQuotient.V2) (i : B) ↦
      if i = a then
        (MilnorFibres.TypeATwo.om ^ 2 * w.1 + MilnorFibres.TypeATwo.om * w.2) /
          (Complex.I * (MilnorFibres.TypeATwo.om ^ 2 - MilnorFibres.TypeATwo.om))
      else (w.1 + w.2) / (Complex.I * (MilnorFibres.TypeATwo.om - MilnorFibres.TypeATwo.om ^ 2)),
    map_add' := MilnorFibres.TypeATwo.TS._proof_1 a, map_smul' := MilnorFibres.TypeATwo.TS._proof_2 a }
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.TypeATwo.om`](#def-milnorfibres-typeatwo-om).

<a id="def-milnorfibres-typeatwo-t"></a>
**`MilnorFibres.TypeATwo.T`** (line 104). The coordinates as a linear homeomorphism.

```lean
def MilnorFibres.TypeATwo.T : {B : Type} →
  [Fintype B] →
    [DecidableEq B] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → (B → ℂ) ≃L[ℂ] MilnorFibres.RankTwoQuotient.V2 :=
fun {B : Type} [Fintype B] [DecidableEq B] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b) (hab : a ≠ b) ↦
  (LinearEquiv.ofLinear (MilnorFibres.TypeATwo.TT a b) (MilnorFibres.TypeATwo.TS a b)
      (MilnorFibres.TypeATwo.T._proof_10 hab) (MilnorFibres.TypeATwo.T._proof_11 hB hab)).toContinuousLinearEquiv
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.TypeATwo.TS`](#def-milnorfibres-typeatwo-ts), [`MilnorFibres.TypeATwo.TT`](#def-milnorfibres-typeatwo-tt).

<a id="def-milnorfibres-typeatwo-rot"></a>
**`MilnorFibres.TypeATwo.rot`** (line 189). The rotation `(z_1, z_2) ↦ (ξ z_1, ξ⁻¹ z_2)`.

```lean
def MilnorFibres.TypeATwo.rot : ℂ → MilnorFibres.RankTwoQuotient.V2 → MilnorFibres.RankTwoQuotient.V2 :=
fun (ξ : ℂ) (z : MilnorFibres.RankTwoQuotient.V2) ↦ (ξ * z.1, ξ⁻¹ * z.2)
```

Uses: [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2).

<a id="def-milnorfibres-typeatwo-rf"></a>
**`MilnorFibres.TypeATwo.Rf`** (line 191). `w` acts in the coordinates `(z_1, z_2)` as the reflection `refl ξ`.

```lean
def MilnorFibres.TypeATwo.Rf : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → CoxeterSystem M W → W → ℂ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b)
    (hab : a ≠ b) (cs : CoxeterSystem M W) (w : W) (ξ : ℂ) ↦
  ∀ (z : B → ℂ),
    (MilnorFibres.TypeATwo.T hB hab) ((LINEZ.gC cs w) z) =
      MilnorFibres.RankTwoQuotient.refl ξ ((MilnorFibres.TypeATwo.T hB hab) z)
```

Uses: [`MilnorFibres.RankTwoQuotient.refl`](#def-milnorfibres-ranktwoquotient-refl), [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.TypeATwo.T`](#def-milnorfibres-typeatwo-t).

<a id="def-milnorfibres-typeatwo-rt"></a>
**`MilnorFibres.TypeATwo.Rt`** (line 193). `w` acts in the coordinates `(z_1, z_2)` as the rotation `rot ξ`.

```lean
def MilnorFibres.TypeATwo.Rt : {B W : Type} →
  [Fintype B] →
    [DecidableEq B] →
      {M : CoxeterMatrix B} →
        [inst : Group W] → {a b : B} → (∀ (i : B), i = a ∨ i = b) → a ≠ b → CoxeterSystem M W → W → ℂ → Prop :=
fun {B W : Type} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} [Group W] {a b : B} (hB : ∀ (i : B), i = a ∨ i = b)
    (hab : a ≠ b) (cs : CoxeterSystem M W) (w : W) (ξ : ℂ) ↦
  ∀ (z : B → ℂ),
    (MilnorFibres.TypeATwo.T hB hab) ((LINEZ.gC cs w) z) =
      MilnorFibres.TypeATwo.rot ξ ((MilnorFibres.TypeATwo.T hB hab) z)
```

Uses: [`LINEZ.EndV`](VERIFY.md#def-linez-endv), [`MilnorFibres.RankTwoQuotient.V2`](#def-milnorfibres-ranktwoquotient-v2), [`MilnorFibres.TypeATwo.rot`](#def-milnorfibres-typeatwo-rot), [`LINEZ.gC`](VERIFY.md#def-linez-gc), [`MilnorFibres.TypeATwo.T`](#def-milnorfibres-typeatwo-t).

### File `MilnorFibres/ShortProofs/LinkedLifts.lean`

<a id="def-milnorfibres-linkedlifts-islift"></a>
**`MilnorFibres.LinkedLifts.IsLift`** (line 30). The place `x` is a lift of the label of the vertex `v`: `v = [x; y]` for some vector `y`.

```lean
def MilnorFibres.LinkedLifts.IsLift : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} → F16.Bicolouring cs → (B → B) → ℕ → Set ((ℤ × B) × (B →₀ ℝ)) → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (v : Set ((ℤ × B) × (B →₀ ℝ))) (x : ℤ × B) ↦
  FUSSPL.IsPl χ x ∧ ∃ (y : B →₀ ℝ), v = VIII11M.cl χ st m x y
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`FUSSPL.IsPl`](VERIFY.md#def-fusspl-ispl), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl).

<a id="def-milnorfibres-linkedlifts-linkat"></a>
**`MilnorFibres.LinkedLifts.LinkAt`** (line 34). The printed condition on two vertices `v`, `v'` for the given lifts `x`, `x'`: there is `w` in `W` with `v = [x; w l_x]` and `v' = [x'; w l_x']`, and `t_x' - t_x ≤ h` or `⟨x|x'⟩ = 0`.

```lean
def MilnorFibres.LinkedLifts.LinkAt : {B W : Type} →
  [Fintype B] →
    [inst : Group W] →
      {M : CoxeterMatrix B} →
        {cs : CoxeterSystem M W} →
          F16.Bicolouring cs → (B → B) → ℕ → Set ((ℤ × B) × (B →₀ ℝ)) → Set ((ℤ × B) × (B →₀ ℝ)) → ℤ × B → ℤ × B → Prop :=
fun {B W : Type} [Fintype B] [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} (χ : F16.Bicolouring cs)
    (st : B → B) (m : ℕ) (v v' : Set ((ℤ × B) × (B →₀ ℝ))) (x x' : ℤ × B) ↦
  ∃ (w : W),
    v = VIII11M.cl χ st m x (((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSPL.lv χ x)) ∧
      v' = VIII11M.cl χ st m x' (((F16.CoxeterSystem.geometricRepresentation cs) w) (FUSSPL.lv χ x')) ∧
        (x'.1 - x.1 ≤ ↑χ.order ∨ VIII11M.bk χ x x' = 0)
```

Uses: [`F16.Bicolouring`](VERIFY.md#def-f16-bicolouring), [`VIII11M.cl`](VERIFY.md#def-viii11m-cl), [`F16.CoxeterSystem.geometricRepresentation`](VERIFY.md#def-f16-coxetersystem-geometricrepresentation), [`FUSSPL.lv`](VERIFY.md#def-fusspl-lv), [`F16.Bicolouring.order`](VERIFY.md#def-f16-bicolouring-order), [`VIII11M.bk`](VERIFY.md#def-viii11m-bk).
