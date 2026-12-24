# A run block for every countable chain

This note is a readable companion to the formal proofs of `ISP.runBlock_every`, `ISP.lem_runblock_all` and
`ISP.lem_runblock_decay`. It concerns Section 10 of T. S. Tomar, *Attainable lattices after a counterexample to the invariant
subspace problem*, version 4 (Zenodo 10.5281/zenodo.25511091), and Section 11 of version 3 (Zenodo 10.5281/zenodo.25404283).

**Notation.** `Ξ` is a countable chain, that is, a finite or countably infinite totally ordered set. `ℓ²(Ξ)` has the orthonormal basis `(e_q)`, `q ∈ Ξ`,
and `x_q` is the coordinate of `x` at `q`. For `D ⊆ Ξ` let `ℓ²(D)` be the space of all `x` with `x_q = 0` for `q ∉ D`. A *down-set* is
a set `D` such that `r < q ∈ D` implies `r ∈ D`. The entries of an operator `W` on `ℓ²(Ξ)` are `W_{rq} = ⟨W e_q, e_r⟩`, and `Lat W` is the
set of its closed invariant subspaces.

## 1. What is needed

Let `P` be a countable poset and `𝒪(P)` the lattice of its down-sets. If `S ↦ M_S` is an isomorphism of `𝒪(P)` onto `Lat T`, then the gap of
`p ∈ P` is `M_{S ∪ {p}} ⊖ M_S`, where `S` and `S ∪ {p}` are down-sets and `p ∉ S`. Theorem 10.1 of version 4 (Theorem C) describes which
functions `δ : P → {1, ∞}` occur as the dimensions of the gaps for a quasinilpotent operator `T` on `ℓ²`. If `δ` occurs,
then `Ξ = δ⁻¹(1)` is a chain. For the converse one constructs an operator in which the points of `Ξ` belong to one-dimensional spaces. The
sum of these spaces is `ℓ²(Ξ)`, and there one needs a *run block*:

> For all numbers `κ_q > 0`, `q ∈ Ξ`, there is a bounded operator `W` on `ℓ²(Ξ)` such that `W_{rq} = 0` unless `r < q`,
> `|W_{rq}| ≤ √(κ_r κ_q)`, and `Lat W = {ℓ²(D) : D is a down-set of Ξ}`.

The `κ_q` are small numbers that come from the rest of the construction. If `Ξ` is a chain with a run block, and if `P` is infinite or
`δ` takes the value `∞`, then `P` is realized with the gap dimensions `δ` (`ISP.allC_realizes`). The condition on `P` and `δ` is also
necessary, because `ℓ²` has infinite dimension (`ISP.thm_allcountable_nec`). So Theorem 10.1 follows from the following theorem.

**Theorem 1.** Every countable chain `Ξ` has a run block. For given `κ_q > 0` the operator `W` can be chosen compact and
quasinilpotent, with `0 < W_{rq} ≤ √(κ_r κ_q)` for all `r < q`.

If `Ξ` is infinite, this also shows that `Ξ` is realized by a compact quasinilpotent operator on `ℓ²` with one-dimensional spaces.

## 2. Proof of Theorem 1

**The operators.** Let `Ξ = {p_1, p_2, …}` and `F_n = {p_1, …, p_n}`; if `Ξ` is finite, `F_n = Ξ` for `n ≥ |Ξ|`. Let `P_n` be the
projection onto `ℓ²(F_n)`. For `w ∈ ℓ²(Ξ)` with `w_q > 0` for all `q` let

    (W x)_r = w_r Σ_{q > r} w_q x_q ,

that is, `W_{rq} = w_r w_q` for `r < q` and `W_{rq} = 0` otherwise. Let `W_n` be the operator with `P_n w` in place of `w`. It has the same
entries as `W` for `r, q ∈ F_n` and otherwise the entries `0`. By the Cauchy–Schwarz inequality `‖W‖ ≤ ‖w‖²`, and

    ‖W − W_n‖ ≤ 2 ‖w − P_n w‖   if ‖w‖ ≤ 1.                                                          (2.1)

The weights `w_{p_1}, w_{p_2}, …` are chosen one after the other. `W_n` depends only on the first `n` of them.

**Step 1: the finite part.** *Let `r, t ∈ F_n`, `r < t`, and let `x ∈ ℓ²(F_n)` with `x_t ≠ 0`. Then there is a polynomial `p` with
`p(0) = 0` and `p(W_n) x = e_r`.* With respect to the order of `F_n` the matrix of `W_n` on `ℓ²(F_n)` is strictly upper triangular, and its
entries between neighbours of `F_n` are not `0`. So if `s` is the greatest index with `x_s ≠ 0`, then the greatest index of `W_n x` is the
predecessor of `s` in `F_n`, or `W_n x = 0` if there is none. Therefore the vectors `W_n x, W_n² x, …` span the space of all vectors that
are supported in `{q ∈ F_n : q < s}`. It contains `e_r`, because `r < t ≤ s`.

**Step 2: finitely many polynomials.** For `p(z) = Σ c_j z^j` let `|p| = Σ j |c_j|`. If `‖X‖, ‖Y‖ ≤ 1`, then

    ‖p(X) − p(Y)‖ ≤ |p| ‖X − Y‖ .                                                                    (2.2)

Let `r < t` in `F_n`. The set of all `x ∈ ℓ²(F_n)` with `‖x‖ ≤ 1` and `|x_t| ≥ 1/n` is compact, and if `p(W_n) x = e_r`, then
`‖p(W_n) y − e_r‖ < 1/n` for all `y` near `x`. So by Step 1 there are finitely many polynomials with `p(0) = 0` such that for every pair
`r < t` in `F_n` and every such `x` one of them satisfies `‖p(W_n) x − e_r‖ ≤ 1/n`. Let `C_n` be the maximum of `|p|` over these polynomials
(`C_n = 0` if `F_n` has no such pair). The polynomials, and hence `C_n`, are chosen when `w_{p_1}, …, w_{p_n}` are known.

**Step 3: the choice of the weights.** When `w_{p_i}` for `i < j` and therefore `C_n` for `n < j` are known, choose `w_{p_j} > 0` with

    w_{p_j} ≤ 2^{−j} min( 1, √κ_{p_j}, 1/(2n(1 + C_n)) for n = 1, …, j−1 ).                             (2.3)

Then `‖w‖ ≤ 1`, `w_r w_q ≤ √(κ_r κ_q)`, and `‖w − P_n w‖ ≤ 1/(2n(1 + C_n))` for all `n`, because `Σ_{j>n} 4^{−j} ≤ 1`. By (2.1)

    ‖W − W_n‖ ≤ 1/(n(1 + C_n)) .                                                                      (2.4)

**Step 4: the lattice.** *Let `M ∈ Lat W`, `x ∈ M`, `x_t ≠ 0` and `r < t`. Then `e_r ∈ M`.* We may assume that `‖x‖ ≤ 1`. For all large `n`
we have `r, t ∈ F_n` and `|x_t| ≥ 1/n`. Take the polynomial `p` of Step 2 for the vector `P_n x`. As `p(0) = 0` and `W_n` vanishes on the
vectors that are supported outside `F_n`, `p(W_n) x = p(W_n) P_n x`. By (2.2) and (2.4)

    ‖p(W) x − e_r‖ ≤ C_n ‖W − W_n‖ + ‖p(W_n) P_n x − e_r‖ ≤ 2/n .

Since `p(W) x ∈ M` and `M` is closed, `e_r ∈ M`. Here `p(0) = 0` is important: `x − P_n x` need not be small in comparison with `1/C_n`, but
`W_n` maps it to `0`.

Now let `M ∈ Lat W`, and let `D` be the set of all `t` such that `x_t ≠ 0` for some `x ∈ M`. Then `M ⊆ ℓ²(D)`. By what has been shown,
`e_r ∈ M` for every `r` that is smaller than some element of `D`. So `D` is a down-set, and `e_r ∈ M` for all `r ∈ D` except possibly the
greatest element `t` of `D`, if there is one. In this case take `x ∈ M` with `x_t ≠ 0`. Then `x_t e_t = x − Σ_{r<t} x_r e_r ∈ M`. Hence
`M = ℓ²(D)`. Conversely, `ℓ²(D)` is invariant for every down-set `D`, because `W_{rq} = 0` unless `r < q`.

**Step 5: compact and quasinilpotent.** The operators `W_n` have finite rank, and `W_n → W` by (2.4). So `W` is compact. If its spectrum
contained a number `λ ≠ 0`, then `λ` would be an eigenvalue, and the line spanned by an eigenvector would belong to `Lat W`. By Step 4 this
line would be `ℓ²({t})` for some `t`, and `λ = W_{tt} = 0`, a contradiction. This proves Theorem 1.

## 3. Lemma 10.2 of version 4 and Lemma 11.8 of version 3

These lemmas ask for an operator whose entries have a special form. The following statement contains both of them.

**Theorem 2.** Let `κ_q > 0` for `q ∈ Ξ` and `ρ_n > 0` for `n ≥ 1`. There are numbers `0 < m_q ≤ κ_q` with `Σ m_q < ∞`, real numbers `θ_q`
and a compact quasinilpotent operator `𝔚` on `ℓ²(Ξ)` with the following properties.

- (W1) `𝔚_{rq} = √(m_r m_q) sin(θ_q − θ_r)` and `0 < θ_q − θ_r < 1/4` for `r < q`, and `𝔚_{rq} = 0` otherwise.
- (W2) For every convex set `Y ⊆ Ξ` the closed invariant subspaces of the compression `𝔚_Y` of `𝔚` to `ℓ²(Y)` are the spaces `ℓ²(D)`,
  `D` a down-set of `Y`. In particular `Lat 𝔚 = {ℓ²(D) : D is a down-set of Ξ}`.
- (W3) `‖𝔚_Y^n‖ ≤ ‖𝔚^n‖ ≤ ρ_n` for all convex sets `Y` and all `n ≥ 1`.

Version 4 states (W1) and (W2) for nonempty countable chains, version 3 states (W1)–(W3) for countable ordinals.

*Proof.* The lemmas only say that some `m_q` and some `θ_q` exist. In the printed proofs the `θ_q` are computed from the `m_q`. Here they are
fixed first:

    θ_{p_j} = Σ 2^{−i−3} ,   where the sum is over all i with p_i ≤ p_j .

If `r < q`, then `0 < θ_q − θ_r ≤ 1/8`. Then the weights `w_q = √m_q` are chosen one after the other, for the operator with the entries
`𝔚_{rq} = w_r w_q sin(θ_q − θ_r)`, `r < q`. These entries are positive and at most `w_r w_q`. So (2.1) and Steps 1 to 5 hold without change;
the numbers `C_n` depend on the `θ_q` and on `w_{p_1}, …, w_{p_n}`. By (2.3) `m_q = w_q² ≤ κ_q` and `Σ m_q ≤ 1`. This gives (W1), (W2) for
`Y = Ξ`, and that `𝔚` is compact and quasinilpotent.

*(W2) for convex `Y`.* Let `D_2` be the set of all `q` with `q ≤ y` for some `y ∈ Y`, and `D_1 = D_2 ∖ Y`. As `Y` is convex, both are down-sets,
and `ℓ²(Y) = ℓ²(D_2) ⊖ ℓ²(D_1)`. A closed subspace `N` of `ℓ²(Y)` is invariant under `𝔚_Y` if and only if `ℓ²(D_1) ⊕ N ∈ Lat 𝔚`, that is, if
and only if `N = ℓ²(D ∖ D_1)` for a down-set `D` with `D_1 ⊆ D ⊆ D_2`. The sets `D ∖ D_1` are the down-sets of `Y`.

*(W3).* Let `𝔚_n` be the operator that belongs to `P_n w`. On `ℓ²(F_n)` it is strictly upper triangular of size at most `n`, so `𝔚_n^n = 0`,
and by (2.2), applied to `z^n`,

    ‖𝔚^n‖ = ‖𝔚^n − 𝔚_n^n‖ ≤ n ‖𝔚 − 𝔚_n‖ ≤ 2n ‖w − P_n w‖ .

So it is enough to add the numbers `ρ_n/(2n)`, `n = 1, …, j−1`, to the minimum in (2.3). Since `ℓ²(Y)` is the orthogonal difference of two
invariant subspaces, `𝔚_Y^n` is the compression of `𝔚^n` to `ℓ²(Y)`, and `‖𝔚_Y^n‖ ≤ ‖𝔚^n‖`. This proves Theorem 2.

## 4. What is not proved

The printed proofs of the two lemmas take `𝔚` from an integral operator `𝒱` that belongs to a canonical system, for masses `m_q` that are given
in advance, and they use that `𝒱` is unicellular. The paper derives this from results of Aleman and Bergman and the Krein–de Branges formula.
It is not proved here that `𝒱` is unicellular, and nothing here depends on it. Theorem 2 contains the statements of the two lemmas, but its
operator is a different one: the `θ_q` are not those of the printed proofs, and the masses are small in a way that depends on the
construction. Nothing is proved here for masses that are given in advance.

## 5. Earlier work

Barría and Davidson (*Unicellular operators*, Trans. Amer. Math. Soc. 284 (1984), 229–246) constructed unicellular operators whose lattices
are the ordinal sums `α + X + β*`, where `α` and `β` are countable ordinals and `X` is one of the few chains then known to be attained. That
every countable chain is attained in this way by a compact quasinilpotent operator, without the bounds on the entries, is contained in a claim
of the preprint of Z. He cited in the paper; that preprint has not been refereed.

## 6. Differences of form, and where to find it in the Lean files

In Lean the elements of `Ξ` are numbered from `0` by an injection `e : Ξ → ℕ`, and `F_n` is the set of all `q` with `e q < n`. The numbers `1/n` are
replaced by `1/(n + 1)`. For Theorem 2 the angles in Lean are `θ_q = (Σ_{r<q} a_r + a_q/2) / (4(L + 1))` with `a_q = 2^{−e(q)}` and `L = Σ a_q`
(`runThetaVal` in `Spec23.lean`); they are also fixed before the weights, and `0 < θ_q − θ_r < 1/4` for `r < q`. The bound for `‖w − P_n w‖`
that depends on `C_n` is called `tol`. Some constants are different: for Theorem 1 `tol` is `1/((n + 1)(1 + C_n))`, for Theorem 2 it is
`min(1, ρ_n)/(2(n + 1)(1 + C_n))`, and the bound at the end of Step 4 is `3/(n + 1)`. The files are in `ISP/`; the namespaces are
`ISP.RunElem` for `RunElemA.lean`, `RunElemB.lean` and `ISP.RunSin` for `RunSinA.lean`, `RunSinB.lean`.

| This note | Lean (Theorem 1) | Lean (Theorem 2) |
|---|---|---|
| the statements | `RunBlock` (`SpecAllC.lean`), `stmt_runBlock_strong`, `stmt_runBlock_every` (`SpecRunElem.lean`) | `stmt_lem_runblock_all`, `stmt_lem_runblock_decay` (`SpecRunSin.lean`) |
| the operator `W` | `tri` (`RunElemA.lean`) | `kop` (`RunSinA.lean`), `sinKer` (`RunSinMain.lean`) |
| `F_n`, `P_n w` | `fin`, `cutv` (`RunElemB.lean`) | the same |
| (2.1) | `norm_tri_sub_le` (`RunElemA.lean`) | `norm_kop_sub_le` (`RunSinA.lean`) |
| Step 1 | `reach_top`, `reach` (`RunElemA.lean`) | `reach_top`, `reach` (`RunSinA.lean`) |
| `\|p\|` and (2.2) | `cost`, `norm_aeval_sub_le` (`RunElemA.lean`) | the same |
| Step 2, `C_n` | `const_pair`, `exists_const`, `cst` (`RunElemB.lean`) | `exists_const`, `cst` (`RunSinB.lean`) |
| Step 3 | `tol`, `exists_weights`, `norm_diff_le` (`RunElemB.lean`) | `tol`, `exists_weights`, `norm_diff_le` (`RunSinB.lean`) |
| Step 4 | `single_mem`, `lat_eq` (`RunElemB.lean`) | `single_mem`, `lat_eq` (`RunSinB.lean`) |
| Step 5 | `isCompact_tri`, `spectralRadius_eq_zero` (`RunElemB.lean`) | `isCompact_kop`, `spectralRadius_eq_zero` (`RunSinB.lean`) |
| (W2) for convex sets | | `AllC.ell2_convex`, used in `lem_runblock_decay` (`RunSinMain.lean`) |
| (W3) | | `pow_eq_zero`, `comp_pow` (`RunSinA.lean`), `norm_pow_le` (`RunSinB.lean`) |
| the theorems | `ISP.runBlock_strong`, `ISP.runBlock_every` (`RunElemMain.lean`) | `ISP.lem_runblock_decay`, `ISP.lem_runblock_all`, `ISP.runblock_all` (`RunSinMain.lean`) |
| Theorem 10.1 of version 4 | `ISP.allC_realizes`, `ISP.allC_of_runBlock` (`AllCMain.lean`), `ISP.allC_full` (`RunElemMain.lean`) | |
| countably infinite chains | `ISP.chain_one_compact_all` (`RunElemMain.lean`) | |
