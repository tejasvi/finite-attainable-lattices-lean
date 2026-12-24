# A construction with the properties (P1)-(P7) and prescribed bounds

This note is a readable companion to the formal proof of `ISP.A5_exists` and `ISP.A5_dual_exists`. Several proofs in
T. S. Tomar, *Attainable lattices after a counterexample to the invariant subspace problem* (Zenodo
10.5281/zenodo.25511091, version 4), use the operators of [A5] = Claude (Anthropic), *A counterexample to the invariant
subspace problem on ℓ²* (Hexagon 2612.00240). They use the properties (P1)-(P4) and (P7) that are listed in Section 2.3 of that
paper, the fact that the operator has no nontrivial closed invariant subspaces, and the freedom to make the parameters `τ_n` and
`ε_n` smaller, which is stated there as (P5) and (P6) and is expressed here by rules. The numbers `L_n` and `μ_k` of [A5] in (P5) are
not used here. Operators with these properties are constructed below, so that the formal proofs do not need them as a hypothesis.
`ISP.A5_dual_exists` is also used for Theorems 11.1 and 11.7 of version 3 of the paper.

The construction itself is that of [A5]. The form used here is the case of one block of the argument of Liu and Guo, *Finite
lattices of invariant subspaces of a single quasinilpotent operator* (github.com/liushanshan999/invariant-subspace-lattices);
for several blocks see the companion note `PROOF_GENPOS.md`. The text of [A5] is not verified by the formal proof.
Anthropic has published a Lean 4 development of the theorem of [A5] (github.com/anthropics/formal-math, folder
`isp-hilbert-spaces`); it is related work. This note follows the text of [A5] in the construction and in much of the notation.
Parts of that Lean development had been read as text before the note was written; no text or code of it was copied. For the
formal proof described here see Section 4 of `FORMALIZATION.md`.

## 1. One step

A *block* is a finite-dimensional Hilbert space `K` with an operator `T` and a vector `e` such that `T^d = 0` and
`e, Te, …, T^{d−1}e` is a basis, where `d = dim K`. The first block is `K_0 = ℂ`, `T_0 = 0`, `e_0 = 1`.

Let `(K, T, e)` be a block with `‖T‖ < 1`, and let `0 < τ < 1 − ‖T‖`. For `D ≥ 3` let `K' = K^D` (orthogonal sum); its summands are
called *slots*, with the numbers `0, …, D−1`, and `[b]_j` is the vector with `b` in the slot `j` and `0` in the others. Suppose that
`u_0 = −1`, `u_{D−1} = 1`, `|u_j| ≤ τ` for `0 < j < D−1`, and

    (1 − u_0 z)(1 − u_1 z) ⋯ (1 − u_{D−1} z) ≡ 1  modulo z^d.                                            (1.1)

Such numbers exist for all large `D`: start with `(1+z)(1−z)`; if a product of factors is `1 + c z^k + O(z^{k+1})`, `1 ≤ k < d`, multiply it
by `(1 − (c/m) z^k)^m` with `m > |c|/τ^k`, which is a product of factors `1 − αz` with `α^k = c/m`, `|α| < τ`; finally add zeros.

Let `x = T ⊕ … ⊕ T` and `(yv)_j = u_j T v_j + τ v_{j−1}` with `v_{−1} = 0`. These operators commute. The operator `y − u_j x` maps vectors that
vanish in the slots before `j` to vectors that vanish in the slots up to `j`; so the product of all `y − u_j x` is `0`. Since `x` and `y`
commute, (1.1) shows that this product is `y^D` up to multiples of `x^d = 0`; so `y^D = 0`. Let

    g_{ij} = x^i y^j [e]_0,   0 ≤ i < d, 0 ≤ j < D.

The last nonzero slot of `g_{ij}` is the slot `j`, with the entry `τ^j T^i e`; so these vectors form a basis of `K'`. For `ε > 0` let

    T' g_{ij} = g_{i+1,j}  (i < d−1),    T' g_{d−1,j} = ε g_{0,j+1}  (with g_{0,D} = 0),    e' = [e]_0.   (1.2)

Then `T' = x + εR`, where `R` does not depend on `ε`, and we choose `ε` with `ε‖R‖ ≤ τ`. The vectors `T'^l e'`, `0 ≤ l < dD`, are nonzero multiples of
the `g_{ij}`, and `T'^{dD} = 0`. So `(K', T', e')` is a block, and `‖T'‖ ≤ ‖T‖ + τ < 1`. (In Lean the blocks are carried over to the
coordinate spaces that are used in the statements by unitary maps; no compatibility between these maps is needed.)

**Properties of a step.**

* (P1) `T'^d = εy`, by (1.2) on the basis.
* (P2) `‖T' − x‖ ≤ τ`, `‖T'‖ ≤ 1`, `‖x‖ ≤ 1`.
* (P3) Let `E_−`, `E_+` be the projections onto the slots `0` and `D−1` and `Z = x(E_+ − E_−)`. Then `‖y − Z‖ ≤ 2τ`, `‖y‖ ≤ 2`,
  `‖y² − Z²‖ ≤ 6τ`, and `Z² = x²(E_+ + E_−)`, because both `u_0` and `u_{D−1}` have the square `1`.
* (P7) is (1.2), together with the fact that the last slot is contained in the range of `T'`; this follows from (1.3).
* If `D` is large enough, for instance `D ≥ 2d + 2`, then

      for ξ ∈ K' with ξ_0 ≠ 0 and g ∈ K there is q ∈ z²ℂ[z] with q(T')ξ = [g]_{D−1}.                      (1.3)

*Proof of (1.3).* Let `m = dD` and `w_l = T'^l e'`. By (P1) `T'^{d²} = ε^d y^d`, and `(y^d ξ)_0 = (−T)^d ξ_0 = 0`, `y^d [g]_{D−1} = [T^d g]_{D−1} = 0`.
So all vectors in the span of the `w_l` with `l ≥ d²` vanish in the slot `0`, and `[g]_{D−1}` lies in the kernel of `T'^{d²}`, the span of
the `w_l` with `l ≥ m − d²`. As `ξ_0 ≠ 0`, we have `ξ = p(T')w_j` with `j < d²` and `p(0) ≠ 0`, and `p(T')` has an inverse that is a polynomial in
`T'`. So every `w_l` with `l ≥ j + 2` is of the form `q(T')ξ`, `q ∈ z²ℂ[z]`, and `j + 2 ≤ d² + 1 ≤ m − d²`. ∎

## 2. Polynomials that act on the first and on the last slot

For a block let `𝒲(K)` be the set of all `U = Σ_{2 ≤ l < d} t_l T^l` with `‖U‖ ≤ 1`; it is compact, and the `t_l` are determined by `U`. For a
polynomial `q = Σ c_j z^j` let `|q|₁ = Σ j|c_j|`; then `‖q(X) − q(Y)‖ ≤ |q|₁‖X − Y‖` if `‖X‖, ‖Y‖ ≤ 1`.

**Lemma 1.** Let a block `(K, T, e)` and `δ > 0` be given. There is `τ_0 > 0` such that for every step with `τ ≤ τ_0` there is a number `C ≥ 1` with
the following property: for all `U, V ∈ 𝒲(K)` there is `q ∈ z²ℂ[z]` with `|q|₁ ≤ C`, `q(T') ∈ 𝒲(K')` and
`‖q(T') − diag(U, 0, …, 0, V)‖ ≤ δ`.

*Proof.* The polynomials `(w² + w)/2` and `(w² − w)/2` vanish at `0`, and at the points `1`, `−1` they have the values `1, 0` and `0, 1`. Let

    Q_{±,l}(z) = ½ ε^{−2} z^{l+2(d−1)} ± ½ ε^{−1} z^{l+d−1}    (2 ≤ l < d).

By (P1) `Q_{±,l}(T') = ½ T'^{l−2} y² ± ½ T'^{l−1} y`. If `T'` and `y` are replaced by `x` and `Z`, the result is `x^l E_±`. By (P2) and (P3) the
error is at most `3lτ`. For `U = Σ t_l T^l` and `V = Σ t'_l T^l` let `q_0 = Σ_l (t_l Q_{−,l} + t'_l Q_{+,l})`. The numbers `Σ_l l(|t_l| + |t'_l|)` are bounded on
`𝒲(K)`, so `‖q_0(T') − diag(U, 0, …, 0, V)‖ ≤ δ/2` for small `τ`, and `q = q_0/(1 + δ/2)` has the required properties. The numbers `|q|₁` are bounded for
a fixed step. ∎

For `v ∈ K'` let `L_−v = √2 v_0` and `L_+v = √2 v_{D−1}`.

**Lemma 2.** Let a step with (1.3) and `η > 0` be given. There is `ϖ > 0`, depending on the step and on `η`, such that for all `v, w ∈ K'` with `‖v‖, ‖w‖ ≤ 1/η` and `‖L_−v‖, ‖L_+w‖ ≥ η` there is
`U ∈ 𝒲(K')` with `Re⟨Uv, w⟩ ≥ ϖ`.

*Proof.* These pairs form a compact set. For one pair apply (1.3) to `ξ = v` and `g = w_{D−1}`; as `⟨q(T')v, w⟩ = ‖w_{D−1}‖² > 0`, a positive multiple `U` of `q(T')`
lies in `𝒲(K')` and satisfies `Re⟨Uv, w⟩ > 0`. For pairs near `(v,w)` the value is at least half as large. Finitely many operators suffice. ∎

## 3. The recursion and the rules

The *data up to level `n`* are the numbers `τ_k`, `D_k`, `u^{(k)}_j`, `ε_k` for `1 ≤ k ≤ n`; they determine the blocks `(K_k, T_k, e_k)`, `k ≤ n`, of the
dimensions `d_k`. A *rule* for `τ` assigns to the data up to level `n` a positive number, and a rule for `ε` assigns a positive number to
these data together with `τ_{n+1}`, `D_{n+1}`, `u^{(n+1)}`.

**Theorem.** Let a rule for `τ` and a rule for `ε` be given. There is a sequence of steps, all with (1.3), with `τ_1 ≤ ½` and `τ_{n+1} ≤ τ_n/2`, such that `τ_{n+1}`
and `ε_{n+1}` are at most the numbers given by the rules, for all `n ≥ 0`, and such that the following holds.

* (P4) With the isometries `J_n b = ([b]_0 + [b]_{D−1})/√2` from `K_n` to `K_{n+1}` the union of the `K_n` is dense in a space `ℋ ≅ ℓ²`. Every `B` on `K_n` has an
  extension `B̂` to `ℋ`, given by `B ⊕ … ⊕ B` on `K_{n+1}` and so on; `B ↦ B̂` is an isometric unital homomorphism. The operator `A = lim T̂_n` exists,
  `‖A‖ ≤ 1` and `‖A − T̂_n‖ ≤ 2τ_{n+1}`.
* `A` has no closed invariant subspaces except `{0}` and `ℋ`.

The conditions of the paper are rules. Let `κ_n = min_{1≤k<d_n} ‖T_n^k‖`, and let `η_n > 0` be the numbers fixed in Definition 2.6 of the paper.

* (S), `n ≥ 1`: `τ_{n+1} ≤ η_{n+1}κ_n/(4d_n + 6)`.
* (Q), `n ≥ 1`: `τ_{n+1} ≤ 1/(4R_n)` with `R_n = Σ_{k<d_n} n^{k+1}‖T_n^k‖`.
* (S_u) and (S*_v), `n ≥ 2`: as (S), with smaller numbers in place of `η_{n+1}`, which are computed from `‖u‖`, `‖v‖` and the test vectors in `K_2, …, K_n`. Here `u` and `v`
  are vectors in `K_1` with `u ∉ ran T_1` and `v ∉ ran T_1*`, which are chosen after the first block; they exist, since `T_1` is nilpotent.
* Decay of the powers (Lemma 7.1 of the paper): given `ρ_j > 0`, a number `β ∈ (0,1]` with `β^j ≤ ρ_j` for `1 ≤ j < d_1` is chosen after the first
  block, and for `n ≥ 1`: `τ_{n+1} ≤ ρ_jβ^{−j}/(4j)` for `1 ≤ j < d_n`,
  `ε_{n+1} ≤ ρ_jβ^{−j}/4` for `d_n ≤ j < d_{n+1}`.

The formal proof does not treat arbitrary rules. It treats one fixed combination of the rules in this list, which is enough for the statements `ISP.A5_exists` and
`ISP.A5_dual_exists`: (Q), the two bounds for the decay of the powers, and (S), (S_u) and (S*_v) together, by means of a single number in place of `η_{n+1}`, which
is computed from `‖u‖`, `‖v‖` and a bound for the test vectors of all earlier levels. There the bounds are imposed in every step, also for small `n`. The argument for arbitrary
rules, which is given here, is the same.

*Proof of the theorem, the choices.* Let `λ_0 = 1`. If the data up to level `n` and `λ_n` are known, let `δ_n = λ_n/2`, and choose `τ_{n+1}` so small that `τ_{n+1} ≤ δ_n` and `τ_{n+1} < 1 − ‖T_n‖`,
Lemma 1 holds with `δ = δ_n`, and `τ_{n+1}` satisfies its rule and `τ_{n+1} ≤ τ_n/2`. Then choose `D_{n+1} ≥ 2d_n + 2`, so that (1.3) holds, and the `u_j`, and then `ε_{n+1}` according to `ε‖R‖ ≤ τ` and to
its rule. Let `C_n` be the number of Lemma 1 for this step and `ϖ_n` the number of Lemma 2 for `η = 1/(n+1)`. Finally let

    λ_{n+1} = min( λ_n/2, 1/((n+2)C_n), ϖ_n/(4(n+1)) ).

So `Σ_{l ≥ n} δ_l ≤ λ_n`. Since `‖T̂_{n+1} − T̂_n‖ = ‖T_{n+1} − x‖ ≤ τ_{n+1}`, the limit `A` exists and `‖A − T̂_n‖ ≤ Σ_{k>n} τ_k ≤ 2τ_{n+1}`; it is also at most `λ_n`. Hence for
`n ≥ 1`, `q(0) = 0` and `|q|₁ ≤ C_{n−1}`

    ‖q(T̂_n) − q(A)‖ ≤ C_{n−1}λ_n ≤ 1/(n+1).                                                            (3.1)

## 4. There are no invariant subspaces

**Proposition.** If `v, w ∈ ℋ` are different from `0`, then `⟨q(A)v, w⟩ ≠ 0` for some `q ∈ z²ℂ[z]`.

*Proof.* Suppose that all these numbers vanish. Let `r = min(1, ‖v‖/4, ‖w‖/4)` and `‖(x,y)‖² = ‖x‖² + ‖y‖²`. Choose `n` with `1/(n+1) ≤ r` such that `n + 1` is at least
`‖(v,w)‖²`, `‖v‖ + 2r` and `‖w‖ + 2r`, and such that there are `v°, w° ∈ K_n` whose distances from `v` and `w` are less than `r/4`. Let `ϖ = ϖ_n` and `k = ϖ/r²`. The maps
`L_±` from `K_{m+1}` to `K_m` are the identity on `K_m`, and

    ‖L_−x‖² + ‖L_+x‖² ≤ 2‖x‖²,     ⟨diag(U, 0, …, 0, V)x, y⟩ = ½(⟨U L_−x, L_−y⟩ + ⟨V L_+x, L_+y⟩).

*Step 1.* For `x, y ∈ K_{n+1}` there is `U ∈ 𝒲(K_{n+1})` with `ϖ ≤ Re⟨Ux, y⟩ + k‖(x − v°, y − w°)‖²`. If the last norm is at least `r`, take `U = 0`. Otherwise
`‖x‖, ‖y‖ ≤ n + 1` and `‖L_−x − v‖ ≤ √2 r + r/4 < 2r`, so `‖L_−x‖ ≥ 2r ≥ 1/(n+1)`; the same holds for `L_+y`, and Lemma 2 applies.

*Step 2.* For `m > n` and `x, y ∈ K_m` there is `U ∈ 𝒲(K_m)` with

    ϖ ≤ Re⟨Ux, y⟩ + k‖(x − v°, y − w°)‖² + (Σ_{n<l<m} δ_l)‖(x,y)‖²,                                    (4.1)

and for `m > n + 1` we can take `U = q(T_m)` with `q ∈ z²ℂ[z]` and `|q|₁ ≤ C_{m−1}`. For `x, y ∈ K_{m+1}` apply (4.1) to `(L_−x, L_−y)` and to `(L_+x, L_+y)`, take the
mean, and use the two formulas above, `L_±v° = v°`, `L_±w° = w°` and Lemma 1.

*Step 3.* Let `x_m, y_m ∈ K_m` with `x_m → v`, `y_m → w`, and let `U_m = q_m(T_m)` be the operators from Step 2. By (3.1) `⟨U_m x_m, y_m⟩ − ⟨q_m(A)v, w⟩ → 0`, and the second
term is `0`. So (4.1) gives `ϖ ≤ k‖(v − v°, w − w°)‖² + λ_{n+1}‖(v,w)‖² ≤ ϖ/8 + ϖ/4`, a contradiction. ∎

If `𝒩` is a closed subspace with `A𝒩 ⊆ 𝒩` and `𝒩 ≠ {0}`, `𝒩 ≠ ℋ`, choose `v ≠ 0` in `𝒩` and `w ≠ 0` orthogonal to `𝒩`. Then `⟨q(A)v, w⟩ = 0` for all polynomials `q`, which
contradicts the proposition. This proves the theorem.

## 5. Differences of form between this note and the formal proof

In Lean `u` and `v` are arbitrary vectors with `u ∉ ran T_1` and `v ∉ ran T_1*`. The bounds are not written as minima: it is shown that every
sufficiently small positive number has the required properties, and then one number is chosen. Instead of assuming `τ < 1 − ‖T‖`, the formal proof
chooses `ε` so small that `‖T' − x‖ ≤ min(τ, (1 − ‖T‖)/2)`. The blocks are carried over to the coordinate spaces of the statements by unitary maps, as
said in Section 1.

## Where to find it in the Lean files

The files `A5A.lean` to `A5F.lean` and `Base41*.lean` are in `ISP/`; their namespaces are `ISP.A5C` and `ISP.Base41`. The numbers `D`, `ε`, `u_j` of
the note are `N + 2`, `ς` or `ε`, `a j` in `A5A.lean`.

| This note | Lean |
|---|---|
| Section 1, blocks | `IsLevel` with one block (`Base41D.lean`), `pr_unit` (`A5A.lean`); `K_0`: `lv0` (`A5E.lean`) |
| Section 1, a step | `Nodes`, `StepOp`, `exists_step` (`A5A.lean`) |
| (1.1) | `exists_cancel` (`Base41A.lean`); `y^D = 0`: `yop_pow` (`Base41C.lean`) |
| the basis `g_{ij}` | `evec`, `evec_comp` (`Base41C.lean`), `bbasis` (`Base41E.lean`) |
| (1.2) | `wg`, `isLevel_wg` (`Base41E.lean`); fields `chain`, `chain_last` of `StepOp` |
| (P1) | `wg_pow` (`Base41E.lean`), `Chain.data_P1` (`A5B.lean`) |
| (P2) | `Chain.data_P2`, `Chain.data_norm_T` (`A5B.lean`) |
| (P3) | `norm_yop_le`, `norm_yop_sub_le`, `norm_yop_sq_sub_le`, `Chain.data_P3` (`A5B.lean`) |
| (P7) | `Chain.data_jordan` (`A5B.lean`), `Chain.data_P7` (`A5F.lean`) |
| (1.3) | `exists_transfer` (`Base41E.lean`), `Transfer` (`A5A.lean`) |
| the unitary maps | `Chain`, `Chain.U`, `Chain.th`, `Chain.data` (`A5B.lean`) |
| Section 2, `𝒲(K)`, the number `\|q\|₁` | `IsLevel.WW` (`Base41D.lean`); `wt`, `price` (`Base41A.lean`) |
| Lemma 1 | last part of `exists_step`, with `exists_scaled` (`A5A.lean`); `exists_interp`, `norm_qpoly_sub_le` (`Base41F.lean`) |
| `L_−`, `L_+` | `lm`, `lp'` (`Base41J.lean`) |
| Lemma 2 | `detect` (`Base41H.lean`) |
| Section 3, data and choices | `St`, `Choice`, `Next`, `exists_next`, `exists_seq` (`A5E.lean`) |
| `λ_n`, `C_n`, `ϖ_n` | `GoodC`, `Tw` (`A5C.lean`) |
| (S), (S_u), (S*_v) as rules | `St.eta` and field `sep` of `Bounds` (`A5E.lean`); `Run.isA5`, `Run.satisfiesSu`, `Run.satisfiesSuStar` (`A5F.lean`) |
| (Q) as a rule | field `sum` of `Bounds` (`A5E.lean`); `Run.satisfiesQ` (`A5F.lean`) |
| decay of the powers | fields `decay_τ`, `decay_ε` of `Bounds` (`A5E.lean`); `Run.decayParams` (`A5F.lean`) |
| (P4) | `exists_embedding` (`Base41K.lean`); `Em`, `Em.hat`, `Em.hat_one`, `Em.norm_hat` (`A5C.lean`); `Run.J`, `Run.hat`, `Run.isA5` (`A5F.lean`) |
| the limit `A` | `Em.T`, `Em.norm_T_sub_le_two`, `Em.norm_T_sub_le` (`A5C.lean`) |
| (3.1) | `Em.cert` (`A5C.lean`) and field `lift` of `GoodC` |
| Section 4, the two formulas for `L_±` | `energy`, `average` (`Base41J.lean`) |
| Steps 1, 3 | in the proof of `Em.no_pair` (`A5D.lean`) |
| Step 2, (4.1) | `Em.Est`, `Em.step_two` (`A5D.lean`) |
| Proposition | `Em.no_pair` (`A5D.lean`) |
| no invariant subspaces | `Em.isTransitive` (`A5D.lean`) |
| the statements | `ISP.A5_dual_exists`, `ISP.A5_exists` (`A5F.lean`); consequences in `A5Use.lean` and `A5Use2.lean` |
