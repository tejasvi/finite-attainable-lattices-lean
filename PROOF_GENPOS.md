# A shorter proof of Theorem 4.1 for `Σ = {0}` and `ℋ' = 0`

This note is a readable companion to the formal proof of `ISP.genpos_exists` (files `ISP/Base41A.lean` to
`ISP/Base41O.lean` and `ISP/GenPosExists.lean`). It is **not** the proof printed in the paper: Theorem 4.1 is proved in
Section 4 of T. S. Tomar, *Operators with finitely many invariant subspaces* (Zenodo 10.5281/zenodo.25516295), for more
general spectra and with an additional operator on a second space. For the special case formalized here the argument can
be simplified, and this simplified version, which was prepared for the formalization, is written out below. It has not
been published separately.

The construction follows Liu and Guo, *Finite lattices of invariant subspaces of a single quasinilpotent operator*
(github.com/liushanshan999/invariant-subspace-lattices), whose work develops the construction of Claude (Anthropic),
*A counterexample to the invariant subspace problem on ℓ²* (Hexagon 2612.00240). The argument with pairs of vectors in
Section 7 is used in a similar form by Yuan and Ren (Hexagon 2612.04896, Lemma 5.9 and the remark after it).

**Theorem.** Let `M` be a finite lattice with `⊥ ≠ ⊤`. There are an operator `T` on `ℓ²` with spectral radius `0` and
closed subspaces `H_a`, `a ∈ M`, such that

1. the closed invariant subspaces of `T` are exactly the `H_a`, and `a ≤ b` if and only if `H_a ⊆ H_b`;
2. `H_a ⊖ H_b` is infinite-dimensional if `b < a`;
3. `H_c ⊄ T H + H_d` if `c ≰ d` (general position); here `H = ℓ²`.

**Differences from the printed proof.** The step that produces the relations `H_{b ∨ c} = cl(H_b + H_c)` treats one
relation `i ≤ b ∨ c` at a time; in the paper all triples are treated at once. It also supplies the vectors for (3), so
the normal step, Lemmas 4.2 and 4.3 and the operators `Π_e` of the paper are not needed. Other invariant subspaces are
excluded by a statement on pairs of vectors. That `T` is quasinilpotent follows from estimates of powers of `T` instead of
resolvents.

## 0. Notation

`I = M ∖ {⊥}` and `B = 2|I|`. We fix `B` distinct numbers `u_h ∈ (0,1]`, indexed by `h = (i,σ)`, `i ∈ I`, `σ ∈ {−,+}`. For a
polynomial `q = Σ c_j z^j` let `|q|₁ = Σ j|c_j|`. By telescoping powers,

    ‖q(X) − q(Y)‖ ≤ |q|₁ ‖X − Y‖   if ‖X‖, ‖Y‖ ≤ 1.                                                     (0.1)

`z^B ℂ[z]` is the set of the polynomials divisible by `z^B`. A sum of subspaces written with `⊕` need not be orthogonal
unless this is said.

**Levels.** A *level* is a finite-dimensional Hilbert space `E` with a basis `e_{i,l}`, `i ∈ I`, `0 ≤ l < d`, `d ≥ 1`, not
orthogonal in general, such that the operator `S` with `S e_{i,l} = e_{i,l+1}` (where `e_{i,d} = 0`) has `‖S‖ < 1`. The
*block* `A_i` is the span of the `e_{i,l}`, `l < d`, and `π_i` is the projection onto `A_i` along the other blocks. For
`a ∈ M` let `E[a] = ⊕_{i ≤ a} A_i`; so `E[⊥] = 0` and `E[⊤] = E`. Let `𝒲(E)` be the set of all operators

    U = Σ_i Σ_{B ≤ l < d} t_{i,l} S^l π_i   with ‖U‖ ≤ 1.

The number `t_{i,l}` is the coordinate of `U e_{i,0}` at `e_{i,l}`, so the coefficients are bounded for `U ∈ 𝒲(E)`. If
`q ∈ z^B ℂ[z]` and `‖q(S)‖ ≤ 1`, then `q(S) ∈ 𝒲(E)`.

**Many copies.** For `D ≥ 2` and a finite-dimensional Hilbert space `R` let `E' = E^D ⊕ R` (orthogonal sums), with elements
`x = (x_0, …, x_{D−1}; x_R)`, and let

    J x = 2^{−1/2}(x, 0, …, 0, x; 0),      L₋ x = √2 x_0,      L₊ x = √2 x_{D−1},
    Γ(G) = G ⊕ … ⊕ G ⊕ 0_R,               Δ(U,V) = diag(U, 0, …, 0, V) ⊕ 0_R.

`J` is an isometry, `L_± J = 1`, `‖L₋x‖² + ‖L₊x‖² ≤ 2‖x‖²`,

    ⟨Δ(U,V)x, y⟩ = ½(⟨U L₋x, L₋y⟩ + ⟨V L₊x, L₊y⟩),                                                     (0.2)

`Γ` is linear and multiplicative, `‖Γ(G)‖ = ‖G‖`, `Γ(G)* = Γ(G*)` and `Γ(G)J = JG`.

## 1. Joining the copies

**Lemma 1.** Let `E` be a level and `0 < δ < 1`. There are `D ≥ 2`, a level on `E^D` with the blocks `A_i^D` and an operator `W`,
and numbers `0 < θ < δ`, `C ≥ 1` such that:

* (a) if `ξ ∈ A_i^D`, `ξ_0 ≠ 0` and `g ∈ A_i`, then `q(W)ξ = (0, …, 0, g)` for some `q ∈ z^B ℂ[z]`;
* (b) if `S'` is the operator of a level on `E' = E^D ⊕ R`, with any blocks, and `‖S' − W ⊕ 0_R‖ < θ`, then `‖S' − Γ(S)‖ < δ`,
  and for all `U, V ∈ 𝒲(E)` there is `q ∈ z^B ℂ[z]` with `|q|₁ ≤ C`, `q(S') ∈ 𝒲(E')` and `‖q(S') − Δ(U,V)‖ < δ`.

*Proof.* Let `κ ≥ 1` with `‖Σ_i α_i S π_i‖ ≤ κ max|α_i|` for all numbers `α_i`. Let
`L_h(w) = (w/u_h) Π_{g ≠ h} (w − u_g)/(u_h − u_g) = Σ_{r=1}^B α_{h,r} w^r`; so `L_h(u_g)` is `1` for `g = h` and `0` otherwise, and
`L_h(0) = 0`.

(i) *Numbers.* Let `0 < τ < 1`. For all large `D` there are numbers `a_j^{(i)}`, `0 ≤ j < D`, `i ∈ I`, with
`a_0^{(i)} = u_{(i,−)}`, `a_{D−1}^{(i)} = u_{(i,+)}`, `|a_j^{(i)}| ≤ τ` for the other `j`, and `Π_j (1 − a_j^{(i)} z) ≡ 1` modulo
`z^d`. Indeed, if a product of such factors is `1 + c z^k + O(z^{k+1})`, multiply it by `(1 − (c/m) z^k)^m` with `m > |c|/τ^k`;
this is a product of factors `1 − αz` with `α^k = c/m`, so `|α| < τ`. Do this for `k = 1, …, d−1`, and fill up with zeros.
We take one `D` for all `i`, with `dD ≥ 2d² + B`.

(ii) *Operators.* On `E^D` let `X = S ⊕ … ⊕ S`, `(Yξ)_j = Σ_i a_j^{(i)} S π_i ξ_j + τ ξ_{j−1}` with `ξ_{−1} = 0`, and let `Z` be the
diagonal operator with the entries `Σ_i a_j^{(i)} S π_i` for `j = 0` and `j = D−1` and `0` for the other `j`. `X` and `Y` commute
and leave every `A_i^D` invariant, and `‖Y − Z‖ ≤ (κ+1)τ`, `‖Z‖ ≤ κ`, `‖Y‖ ≤ 2κ + 1`; these bounds do not depend on `D`. On
`A_i^D` the operator `Y − a_j^{(i)}X` maps vectors whose components before `j` vanish to vectors whose components up to `j`
vanish. So `Π_j (Y − a_j^{(i)}X) = 0` there. Expanding the product and using `X^d = 0` and (i) we get `Y^D = 0`.

(iii) *The operator `W`.* Let `b_{r,s} = X^r Y^s (e_{i,0}, 0, …, 0)`, `0 ≤ r < d`, `0 ≤ s < D`. The component of `b_{r,s}` at the
place `s` is `τ^s S^r e_{i,0}`, and the later ones are `0`; so these vectors form a basis of `A_i^D`. For `0 < ς < 1` let
`W b_{r,s} = b_{r+1,s}` for `r < d−1`, `W b_{d−1,s} = ς b_{0,s+1}` for `s < D−1`, and `W b_{d−1,D−1} = 0`. Then `W = X + ςN`, where `N`
does not depend on `ς`, and `W^d = ςY`, as one checks on the basis. The vectors `ς^s b_{r,s}`, in the order of the number
`sd + r`, are the new basis of `A_i^D`.

(iv) *Polynomials.* For `h = (i,σ)` and `B ≤ l < d` let `Q_{h,l}(z) = Σ_{r=1}^B α_{h,r} ς^{−r} z^{l+(d−1)r}`. Since `W^d = ςY` and
`l ≥ B ≥ r`, `Q_{h,l}(W) = Σ_r α_{h,r} W^{l−r} Y^r`. If `W` and `Y` are replaced by `X` and `Z`, this sum becomes the operator that is
`S^l π_i` on the first copy (`σ = −`) or on the last copy (`σ = +`) and `0` on the other copies: on the block `i'` of the
first copy it is `L_h(u_{(i',−)}) S^l`, on the last copy `L_h(u_{(i',+)}) S^l`, and on the other copies `Z = 0` and `r ≥ 1`. The
error of this replacement is small if first `τ` and then `ς` is small, because the bounds in (ii) do not depend on `D`.
For `U, V ∈ 𝒲(E)` with coefficients `t`, `t'` let `q_0 = Σ_{i,l} (t_{i,l} Q_{(i,−),l} + t'_{i,l} Q_{(i,+),l})`. So we can fix `τ`, `D`
and `ς` such that `‖q_0(W) − diag(U,0,…,0,V)‖ ≤ δ/8` for all `U, V ∈ 𝒲(E)`, `‖W − X‖ ≤ δ/2` and `‖W‖ < 1`.

(v) *Proof of (b).* Let `C ≥ 1` be a bound for the numbers `|q_0|₁` and `θ ≤ δ/2` with `Cθ ≤ δ/8`. Since `q_0(0) = 0`,
`q_0(W ⊕ 0_R) = q_0(W) ⊕ 0`. By (0.1) `‖q_0(S') − Δ(U,V)‖ ≤ δ/4`. The polynomial `q = q_0/(1 + δ/4)` has the required
properties.

(vi) *Proof of (a).* Let `m = dD` and let `w_0, …, w_{m−1}` be the basis of `A_i^D` with `W w_l = w_{l+1}`. We have
`W^{d²} = ς^d Y^d`, `(Y^d ξ)_0 = (u_{(i,−)} S)^d ξ_0 = 0` and `Y^d(0, …, 0, g) = (0, …, 0, (u_{(i,+)} S)^d g) = 0`. So all vectors in the
span of the `w_l` with `l ≥ d²` have the first component `0`, and `(0, …, 0, g)` lies in the kernel of `W^{d²}`, the span of the
`w_l` with `l ≥ m − d²`. As `ξ_0 ≠ 0`, `ξ = p(W)w_j` with `j < d²` and `p(0) ≠ 0`. The operator `p(W)` is invertible on `A_i^D` and
its inverse is a polynomial in `W`. So every `w_l` with `l ≥ j + B` is of the form `q(W)ξ`, `q ∈ z^B ℂ[z]`, and
`j + B ≤ d² − 1 + B ≤ m − d²`. ∎

## 2. The test step

In a test step `R = 0`, `E' = E^D`, `S' = W` and the new blocks are `A'_i = A_i^D`. Then `J A_i ⊆ A'_i`, and `J` maps vectors orthogonal
to `E[a]` to vectors orthogonal to `E'[a]`. We say that `z, z' ∈ E` are *linked* if there is `i ∈ I` such that `π_i z ≠ 0` and
`z'` is not orthogonal to `A_i`.

**Lemma 2.** Let `η > 0`. There is `ϖ > 0` such that the following holds for all `x, y ∈ E'` with `‖x‖, ‖y‖ ≤ 1/η`. If all pairs
`z, z' ∈ E` with `‖L₋x − z‖ < η` and `‖L₊y − z'‖ < η` are linked, then `Re⟨Ux, y⟩ ≥ ϖ` for some `U ∈ 𝒲(E')`.

*Proof.* The set of the pairs `(x,y)` in the lemma is bounded and closed, hence compact. For such a pair `L₋x` and `L₊y` are
linked: there are `i` with `π_i x_0 ≠ 0` and `g ∈ A_i` with `⟨g, y_{D−1}⟩ ≠ 0`. By Lemma 1(a) there is `q ∈ z^B ℂ[z]` such that
`q(W)` maps the component of `x` in `A_i^D` to `(0, …, 0, g)`. Let `U_0` be `q(W)` on `A_i^D` and `0` on the other blocks. Then
`⟨U_0 x, y⟩ = ⟨g, y_{D−1}⟩ ≠ 0`, and a multiple `U` of `U_0` is in `𝒲(E')` and has `Re⟨Ux, y⟩ > 0`. For pairs near `(x,y)` the value
is at least half as large. By compactness finitely many operators `U` suffice. ∎

## 3. The step for one relation

**Lemma 3.** Let `E`, `D` and `W` be as in Lemma 1 and `m = dD`. Let `i, b, c ∈ I` with `i ≤ b ∨ c`, and let `θ, ρ, β ∈ (0,1)`. There
are `R` and a level on `E' = E^D ⊕ R` with an operator `S'` and blocks `A'_j` such that `‖S' − W ⊕ 0_R‖ < θ` and

* (G1) `A_j^D ⊆ A'_j` for all `j`; so `J A_j ⊆ A'_j`;
* (G2) for `x ∈ A_i^D` there are `y ∈ A'_b` and `y' ∈ A'_c` with `‖x − (y + y')‖ ≤ ρ‖x‖`;
* (G3) for `a ∈ M` and `w ∈ E` orthogonal to `E[a]` there is `w' ∈ E'` orthogonal to `E'[a]` with `‖w' − Jw‖ ≤ β‖w‖`;
* (G4) for every `j ∈ I` there is a unit vector `g_j ∈ A'_j ∩ R` that is orthogonal to all `A'_k`, `k ≠ j`.

*Proof.* Let `w_{j,l}`, `l < m`, be the basis of `A_j^D` with `W w_{j,l} = w_{j,l+1}`. Let `F = ℂ^m` with the orthonormal basis `ε_l`, let
`K ε_l = s ε_{l+1}` and `K ε_{m−1} = 0`, where `s > 0` is small, and let `Φ : F → A_i^D` be the bijection `Φ ε_l = s' s^{−l} w_{i,l}`. Then
`WΦ = ΦK`. We choose first `s`, then `s'` with `‖Φ‖ ≤ β`, and then `η > 0` with `η‖f‖ ≤ ρ‖Φf‖` for all `f ∈ F`.

Let `R` be the orthogonal sum of copies `G_j`, `G'_j` of `F` and of lines `ℂg_j` with unit vectors `g_j`, `j ∈ I`. We write `(f)_j` and
`(f)'_j` for the vector `f` in `G_j` and in `G'_j`, and we put

    X_j(f) = (f)_j   for j ≠ b,        X_b(f) = (f)_b + Φf,
    X'_j(f) = (f)'_j  for j ≠ c,        X'_c(f) = (f)'_c + η^{−1}(f)_b,
    A'_j = A_j^D + X_j(F) + X'_j(F) + ℂg_j.

The map `(k, (f_j), (f'_j), (z_j)) ↦ k + Σ X_j(f_j) + Σ X'_j(f'_j) + Σ z_j g_j` is triangular and hence bijective. So `E'` is the
direct sum of the `A'_j`, and all of them have the dimension `3m + 1`. Let `𝖪` be `W` on `E^D`, `K` on all `G_j` and `G'_j`, and `0` on
the `g_j`. Then `𝖪 X_j(f) = X_j(Kf)` and `𝖪 X'_j(f) = X'_j(Kf)`.

Each `A'_j` now consists of four chains: the `w_{j,l}`, the `X_j(K^l ε_0)`, the `X'_j(K^l ε_0)` and `g_j`. Let `N` map the last vector
of each of the first three chains to the first vector of the next one and all other vectors of the chains to `0`. Let
`S' = 𝖪 + εN` with `ε > 0`. Then the vectors `S'^l w_{j,0}`, `0 ≤ l ≤ 3m`, are nonzero multiples of the vectors of the four chains,
and `S'^{3m+1} w_{j,0} = 0`. So `S'` is the operator of a level with the blocks `A'_j`, provided that `‖S'‖ < 1`. As
`‖S' − W ⊕ 0_R‖ ≤ s + ε‖N‖` and `‖W‖ < 1`, everything holds if `s` and, at the end, `ε` are small.

(G1) is clear. (G2): for `x = Φf` let `y = X_b(f)` and `y' = −ηX'_c(f)`; then `x − (y + y') = η(f)'_c`. (G4) is clear. (G3): if `b ≤ a`
and `c ≰ a` let `w' = Jw − (Φ*Jw)_b`; otherwise let `w' = Jw`. The space `E'[a]` is spanned by `E[a]^D` and the `X_j(F)`, `X'_j(F)`, `g_j`
with `j ≤ a`. The only cases in which orthogonality is not obvious are the following. For `X_b(f)`, `b ≤ a`, `c ≰ a`, the inner
product with `w'` is `⟨Φf, Jw⟩ − ⟨f, Φ*Jw⟩ = 0`. For `X_b(f)`, `b ≤ a`, `c ≤ a`, we have `i ≤ b ∨ c ≤ a`, so `Φf ∈ E[a]^D` is orthogonal
to `Jw`. For `X'_c(f)`, `c ≤ a`, the vector `w' = Jw` has no component in `G_b` and `G'_c`. ∎

## 4. The recursion

The *relations* are all triples `(i,b,c) ∈ I³` with `i ≤ b ∨ c`; among them are the triples `(j,i,i)` with `j ≤ i`. Fix a sequence
of relations in which every relation occurs for infinitely many odd `n`.

Start with `E_0 = ℂ^I`, an orthonormal basis, `d_0 = 1`, `S_0 = 0` and `λ_0 = 1`. If the level `E_n` and `λ_n` are known, apply Lemma 1
with `δ_n = λ_n/2`; let `C_n` be the constant `C`. If `n` is even, make a test step, and let `ϖ_n` be the number from Lemma 2 for
`η_n = 1/(n+1)`. If `n` is odd, make the step of Lemma 3 for the `n`-th relation with `ρ_n = β_n = 2^{−n−4}`. Let `λ_{n+1} > 0` with

    λ_{n+1} ≤ λ_n/2,   d_{n+1}λ_{n+1} ≤ (n+2)^{−d_{n+1}},   C_nλ_{n+1} ≤ 1/(n+2),   λ_{n+1} ≤ ϖ_n/(4(n+1)) for even n.

Then `Σ_{l ≥ n} δ_l ≤ λ_n`, `‖S_{n+1} − Γ_n(S_n)‖ < δ_n`, and `d_{n+1} > d_n`.

## 5. The limit

Since the spaces `E_n` are finite-dimensional, we can choose isometries of `E_0, E_1, …` into `H = ℓ²` one after another such
that they are compatible with the maps `J_n` and the union of the ranges is dense. We regard `E_n` as a subspace of `H`; so
`E_n ⊆ E_{n+1}` by means of `J_n`.

For an operator `G` on `E_n` the operators `Γ_{m−1}⋯Γ_n(G)` on `E_m`, `m ≥ n`, are compatible with these inclusions, and so are
their adjoints. They define an operator `Ĝ` on `H` with `Ĝ|_{E_n} = G`, `Ĝ*|_{E_n} = G*` and `‖Ĝ‖ = ‖G‖`, and `G ↦ Ĝ` is linear and
multiplicative. We have `‖Ŝ_{n+1} − Ŝ_n‖ = ‖S_{n+1} − Γ_n(S_n)‖ < δ_n`. So `T = lim Ŝ_n` exists in norm, `‖T − Ŝ_n‖ ≤ λ_n` and `‖T‖ ≤ 1`.
If `q(0) = 0`, then `q(Ŝ_n)` is the extension of `q(S_n)`. From (0.1) we get two consequences.

    If q(0) = 0 and |q|₁ ≤ C_{n−1}, then ‖q(Ŝ_n) − q(T)‖ ≤ C_{n−1}λ_n ≤ 1/(n+1).                       (5.1)
    Since Ŝ_n^{d_n} = 0, ‖T^{d_n}‖ ≤ d_nλ_n ≤ (n+1)^{−d_n} for n ≥ 1.                                     (5.2)

By (5.2) the spectral radius of `T` is `0`.

## 6. The subspaces

Let `H_a` be the closure of `⋃_n E_n[a]` and `K_i` the closure of `⋃_n A_{i,n}`; both unions are increasing by (G1).

* (S1) `T H_a ⊆ H_a`: for `x ∈ E_n[a]` and `m ≥ n`, `Ŝ_m x = S_m x ∈ E_m[a]`.
* (S2) If `w ∈ E_n` is orthogonal to `E_n[a]`, there is `ŵ` orthogonal to `H_a` with `‖ŵ − w‖ ≤ 2^{−n−2}‖w‖`. This follows by
  iterating (G3); the sum of the numbers `2β_m`, `m ≥ n`, is `2^{−n−2}`.
* (S3) `E_n ∩ H_a = E_n[a]`. Let `x` be in the left side and `x = x_1 + x_2` with `x_1 ∈ E_n[a]` and `x_2` orthogonal to `E_n[a]`. Then
  `x_2 ∈ H_a`, so `‖x_2‖² = ⟨x_2, x_2 − x̂_2⟩ ≤ ¼‖x_2‖²` and `x_2 = 0`.
* (S4) If `a ≤ b`, then `H_a ⊆ H_b`. If `a ≰ b`, then `A_{a,n} ∩ H_b = A_{a,n} ∩ E_n[b] = 0` for all `n`, and `H_a ⊄ H_b`. If `b < a`,
  then `x ↦ x − P x`, where `P` is the projection onto `H_b`, is injective from `A_{a,n}` to `H_a ⊖ H_b`, so this space has at least the
  dimension `d_n`, for all `n`. This proves (2).
* (S5) If `F ⊆ I` and `w` is orthogonal to `K_i` for all `i ∈ F`, then `w` is orthogonal to `H_a` for the join `a` of `F`. Let
  `(i,b,c)` be a relation and `x ∈ A_{i,n}`. For all odd `m ≥ n` at which this relation is treated, (G2) shows that the
  distance of `x` from `K_b + K_c` is at most `ρ_m‖x‖`. So if `w` is orthogonal to `K_b` and `K_c`, it is orthogonal to all `A_{i,n}`
  with `i ≤ b ∨ c`, that is, to `H_{b∨c}`. With `b = c` we see that `w ⊥ K_b` implies `w ⊥ H_b`. Now use induction over `F`.

## 7. Pairs of vectors

**Proposition 4.** Let `v, w ∈ H` with `⟨q(T)v, w⟩ = 0` for all `q ∈ z^B ℂ[z]`. Then there is `c ∈ M` with `v ∈ H_c` and `w ⊥ H_c`.

*Proof.* Suppose that there is no such `c`. We first show that there are `0 < r ≤ 1` and `n_0` such that for `n ≥ n_0` all
`z, z' ∈ E_n` with `‖z − v‖ < 4r` and `‖z' − w‖ < 4r` are linked in `E_n`. For every `F ⊆ I` with the join `a`, either `v ∉ H_a`, or `w`
is not orthogonal to `H_a`; in the second case, by (S5), there are `i ∈ F`, a number `k` and `g ∈ A_{i,k}` with `⟨g, w⟩ ≠ 0`. We
choose one such `g = g_F` for every `F` of the second kind, `n_0` larger than all the numbers `k`, and `r` so small that `4r` is at
most the distance of `v` from `H_a` for `F` of the first kind and `4r‖g_F‖ ≤ |⟨g_F, w⟩|` for `F` of the second kind. Now let `z, z'` be
as above, and let `F` be the set of the `i` with `π_i z ≠ 0`. Then `z ∈ H_a` for the join `a` of `F`, so `F` is not of the first
kind. Hence `⟨g_F, z'⟩ ≠ 0` with `g_F ∈ A_{i,k} ⊆ A_{i,n}`, `i ∈ F`, and `z, z'` are linked.

Let `‖(x,y)‖² = ‖x‖² + ‖y‖²`. Choose an even `n ≥ n_0` with `1/(n+1) ≤ r` such that `n + 1` is at least `‖(v,w)‖²`, `‖v‖ + 2r` and
`‖w‖ + 2r`, and such that there are `v°, w° ∈ E_n` whose distances from `v` and `w` are less than `r/4`. Let `ϖ = ϖ_n` and `k = ϖ/r²`.

*Step 1.* For `x, y ∈ E_{n+1}` there is `U ∈ 𝒲(E_{n+1})` with `ϖ ≤ Re⟨Ux, y⟩ + k‖(x − v°, y − w°)‖²`. If the last norm is at least `r`, take
`U = 0`. Otherwise `‖x‖, ‖y‖ ≤ n + 1`, and since `L₋v° = v°`, `‖L₋x − v‖ ≤ √2 r + r/4 < 2r`; the same holds for `L₊y` and `w`. So all
`z, z' ∈ E_n` with `‖L₋x − z‖, ‖L₊y − z'‖ < 1/(n+1) ≤ r` are linked, and Lemma 2 applies.

*Step 2.* For `m > n` and `x, y ∈ E_m` there is `U ∈ 𝒲(E_m)` with

    ϖ ≤ Re⟨Ux, y⟩ + k‖(x − v°, y − w°)‖² + (Σ_{n<l<m} δ_l)‖(x,y)‖²,                                    (7.1)

and for `m > n + 1` we can take `U = q(S_m)` with `q ∈ z^B ℂ[z]` and `|q|₁ ≤ C_{m−1}`. This is shown by induction. For
`x, y ∈ E_{m+1}` apply (7.1) to `(L₋x, L₋y)` and to `(L₊x, L₊y)`, take the mean, and use (0.2), `‖L₋x‖² + ‖L₊x‖² ≤ 2‖x‖²`, `L_±v° = v°`,
`L_±w° = w°` and Lemma 1(b).

*Step 3.* Let `x_m, y_m ∈ E_m` with `x_m → v`, `y_m → w`, and let `U_m = q_m(S_m)` be the operators from Step 2. By (5.1)
`⟨U_m x_m, y_m⟩ − ⟨q_m(T)v, w⟩ → 0`, and the second term is `0`. So (7.1) gives

    ϖ ≤ k‖(v − v°, w − w°)‖² + λ_{n+1}‖(v,w)‖² ≤ ϖ/8 + ϖ/4 < ϖ,

a contradiction. ∎

## 8. The lattice

Let `𝒩` be a closed invariant subspace of `T` and `v ∈ 𝒩`. For every `w ∈ 𝒩^⊥` Proposition 4 gives `c` with `v ∈ H_c` and `w ⊥ H_c`. So
`𝒩^⊥` is the union of its finitely many subspaces `𝒩^⊥ ∩ H_c^⊥`, where `c` runs through the elements with `v ∈ H_c`. A complex vector
space is not a finite union of proper subspaces. Hence `𝒩^⊥ ⊆ H_c^⊥` for one of these `c`, that is, `v ∈ H_c ⊆ 𝒩`. Therefore `𝒩` is
the union of the finitely many `H_c` that it contains, and for the same reason `𝒩 = H_c` for one `c`. Together with (S1) and
(S4) this proves (1).

## 9. General position

Let `c ≰ d`. For odd `n` let `g = g_c ∈ A_{c,n+1}` be the unit vector from (G4) in the step from `n` to `n + 1`. It lies in `H_c` and is
orthogonal to `E_{n+1}[d]`. By (S2) there is `y_n` orthogonal to `H_d` with `‖y_n − g‖ ≤ 2^{−n−3}`. Since `g ∈ R`, `Γ_n(S_n)*g = 0`, and so
`‖T*g‖ ≤ λ_{n+1} + ‖S_{n+1}*g‖ ≤ λ_{n+1} + δ_n`. Hence `‖T*y_n‖ → 0`, while `⟨g, y_n⟩ → 1`.

Suppose that `H_c ⊆ T H + H_d`. Then there is a constant `C` with `|⟨x, y⟩| ≤ C‖x‖‖T*y‖` for all `x ∈ H_c` and all `y` orthogonal to `H_d`
(`ISP.lem_genposeq`; this is a consequence of the uniform boundedness principle: if `x = Tu + h` with `h ∈ H_d`, then
`⟨x, y⟩ = ⟨u, T*y⟩`). For `x = g` and `y = y_n` this is impossible for large `n`. This proves (3). ∎

## Where to find it in the Lean files

All files are in `ISP/`, namespace `ISP.Base41` unless stated otherwise.

| This note | Lean |
|---|---|
| (0.1) | `price` (`Base41A.lean`); the number written with bars and the index 1 in this note is `wt q` |
| Section 0, levels, `𝒲(E)` | `IsLevel`, `IsLevel.pr`, `IsLevel.WW` (`Base41D.lean`) |
| Section 0, many copies, (0.2) | `Cop` (`Base41C.lean`); `jmp`, `lm`, `lp'`, `gam`, `energy`, `average` (`Base41J.lean`); `dl` (`Base41F.lean`) |
| Lemma 1, (i)–(iii) | `exists_cancel` (`Base41A.lean`); `yop_pow` (`Base41C.lean`); `wg_pow` (`Base41E.lean`) |
| Lemma 1, (iv)–(vi) | `exists_poly` (`Base41B.lean`); `qpoly` (`Base41F.lean`); `joining` (`Base41G.lean`) |
| Lemma 2 | `Linked`, `detect` (`Base41H.lean`) |
| Lemma 3 | `graph_step` (`Base41I.lean`) |
| Section 4 | `Good`, `exists_next` (`Base41J.lean`); `Tower` (`Base41L.lean`); `exists_rel`, `exists_tower` (`Base41O.lean`) |
| Section 5 | `exists_embedding` (`Base41K.lean`); `Emb`, `Emb.hat` and the operator `Emb.T` (`Base41L.lean`) |
| Section 6 | `Emb.T_mem_HH`, `Emb.exists_perp`, `Emb.mem_sub_of_mem_HH`, `Emb.not_finiteDimensional_gap`, `Emb.orth_of_rel` (`Base41M.lean`); `orth_sup` (`Base41O.lean`) |
| Proposition 4 | `Emb.exists_linked`, `Emb.step_two`, `Emb.no_pair` (`Base41N.lean`); `exists_pair` (`Base41O.lean`) |
| Section 8 | `lat_eq` (`Base41O.lean`) |
| Section 9 | `inGenPos` (`Base41O.lean`) |
| Theorem | `ISP.genpos_exists` (`GenPosExists.lean`) |

There are two differences of form. In Lean, (G3), the subspaces of the limit and Proposition 4 are first stated for subsets
of `I` that are closed under the relations instead of elements `a ∈ M`; the element `a` corresponds to `{i ∈ I : i ≤ a}`. In the
step for one relation the space `R` has an orthonormal basis `r_{j,k}`, `k < 2m + 1`, for every `j`, which plays the role of
`G_j`, `G'_j` and `g_j`. The levels are embedded into `ℓ²` one after another, as in Section 5.
