import ISP.Spec16

/-!
# Lean statements: dual test vectors — Section 7.3 (Lemmas 7.5 and 7.6) of version 3 of the paper (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (Zenodo
10.5281/zenodo.25404283), §7.3 "Dual test vectors" (`main.tex` l.1135–1204), together with (P7) (§2.3, l.400–404).
These two lemmas give the transposed test-vector estimates for couplings *out of* a block built from the
construction of the preprint [11] (Claude (Anthropic), "A counterexample to the invariant subspace problem on ℓ²",
Hexagon 2612.00240; [10] in version 2 and [7] in version 1).

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec16.lean`).
* `HasP7Jordan c` encodes the Jordan-chain relations of (P7) (`main.tex` l.400–404) on the vectors
  `g_{i, j} = x^i y_{n+1}^j [e_n]_0` (`e_{n+1} = [e_n]_0`, `e_0 = 1 ∈ K_0 = ℂ`), together with `T_0 = 0`,
  `τ_{n+1} ≠ 0` (`n ≥ 0`), and `ε_1 ≠ 0` (§2.3).
* `kerVec c n : Blk c.D n` is `k_0 = 1 ∈ K_0`, `k_{n+1} = [k_n]_{D_{n+1} − 1}` (the last slot).
* `dualTestSet c v k t` (`n = k + 1 ≥ 2`) encodes the defining equations of `φ_n^{(t)}`:
  `T_n^{m_n} φ = 0` and `⟨T_n^{*j} v^{(n)}, φ⟩ = δ_{j, m_n − t} ‖T_n^{m_n}‖` for `0 ≤ j < m_n` (with Mathlib's
  `⟪φ, (T_n^*)^j v^{(n)}⟫_ℂ` for the paper's `⟨T_n^{*j} v^{(n)}, φ⟩`).
* `SatisfiesSuStar c v` encodes `(S^*_v)` (`main.tex` l.1163–1168), mirroring `SatisfiesSu` (`ISP/Spec16.lean`).
* `stmt_W2star_construction` states the finite-stage estimates of Lemma 7.6 (`lem:W2star`), and `stmt_W2star_limits`
  states Lemma 7.6 in full (parts `(a^*)`, `(b^*)`, `(c^*)`, `v ∉ ran A^*`, and scaling `A = β A'`).
-/

namespace ISP

open scoped InnerProductSpace

namespace A5Data

variable (c : A5Data)

/-- The canonical unit vector `k_0 = 1 ∈ K_0 = ℂ`, `k_{n+1} = [k_n]_{D_{n+1} − 1} ∈ K_{n+1}` of Lemma 7.5. -/
noncomputable def kerVec : ∀ n : ℕ, Blk c.D n
  | 0 => EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (1 : ℂ)
  | n + 1 => c.slotVec n (c.D (n + 1) - 1) (kerVec n)

/-- The Jordan-chain basis relations of (P7) (§2.3, l.400–404), together with `T_0 = 0`, `τ_{n+1} ≠ 0`, and
`ε_1 ≠ 0`: starting from `e_0 = 1 ∈ K_0` and `e_{n+1} = [e_n]_0`, the vectors
`g_{i, j} = x^i y_{n+1}^j [e_n]_0` (`0 ≤ i < d_n`, `0 ≤ j < D_{n+1}`) satisfy `T_{n+1} g_{i, j} = g_{i+1, j}`
(`i + 1 < d_n`), `T_{n+1} g_{d_n − 1, j} = ε_{n+1} g_{0, j+1}` (`j + 1 < D_{n+1}`), and
`T_{n+1} g_{d_n − 1, D_{n+1} − 1} = 0`. -/
def HasP7Jordan : Prop :=
  c.T 0 = 0 ∧ (∀ n, c.τ (n + 1) ≠ 0) ∧ c.ε 1 ≠ 0 ∧
  ∃ e : ∀ n, Blk c.D n,
    e 0 = EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (1 : ℂ) ∧
    (∀ n, e (n + 1) = c.slotVec n 0 (e n)) ∧
    ∀ n,
      let g : ℕ → ℕ → Blk c.D (n + 1) := fun i j => (c.xOp n ^ i) ((c.yOp n ^ j) (c.slotVec n 0 (e n)))
      (∀ i j, i + 1 < blockDim c.D n → j < c.D (n + 1) → c.T (n + 1) (g i j) = g (i + 1) j) ∧
      (∀ j, j + 1 < c.D (n + 1) →
        c.T (n + 1) (g (blockDim c.D n - 1) j) = (c.ε (n + 1) : ℂ) • g 0 (j + 1)) ∧
      c.T (n + 1) (g (blockDim c.D n - 1) (c.D (n + 1) - 1)) = 0

/-- The defining equations of the dual test vector `φ_n^{(t)}` at level `n = k + 1` (l.1159–1161):
`T_n^{m_n} φ = 0` and `⟨T_n^{*j} v^{(n)}, φ⟩ = δ_{j, m_n − t} ‖T_n^{m_n}‖` for `0 ≤ j < m_n`. -/
def dualTestSet (v : Blk c.D 1) (k t : ℕ) : Set (Blk c.D (k + 1)) :=
  {φ | (c.T (k + 1) ^ mSeq c.D (k + 1)) φ = 0 ∧
    ∀ j < mSeq c.D (k + 1),
      ⟪φ, (ContinuousLinearMap.adjoint (c.T (k + 1)) ^ j) (c.iterEmbed k v)⟫_ℂ =
        if j = mSeq c.D (k + 1) - t then (‖c.T (k + 1) ^ mSeq c.D (k + 1)‖ : ℂ) else 0}

/-- Condition `(S^*_v)` (l.1163–1168): for every `k ≥ 3` there is `0 < η^*_k ≤ η_k` such that
`η^*_k (1 + (1 + ‖v‖) ‖φ_n^{(1)}‖) ≤ 2^{−k}` for all `2 ≤ n < k` and `φ_n^{(1)} ∈ dualTestSet c v (n − 1) 1`, and
`τ_k (4 d_{k−1} + 6) ≤ η^*_k ‖T_{k−1}^j‖` for all `1 ≤ j < d_{k−1}`. -/
def SatisfiesSuStar (v : Blk c.D 1) : Prop :=
  ∀ k, 3 ≤ k → ∃ ηs : ℝ, 0 < ηs ∧ ηs ≤ c.η k ∧
    (∀ n φ, 2 ≤ n → n < k → φ ∈ c.dualTestSet v (n - 1) 1 → ηs * (1 + (1 + ‖v‖) * ‖φ‖) ≤ (2⁻¹ : ℝ) ^ k) ∧
    ∀ j, 1 ≤ j → j < blockDim c.D (k - 1) → c.τ k * (4 * blockDim c.D (k - 1) + 6) ≤ ηs * ‖c.T (k - 1) ^ j‖

end A5Data

/-- **Lemma 7.5** (version 3, `lem:kerTn`, l.1140–1143): for `n ≥ 1`, `ker T_n = ℂ k_n` with
`k_n = [k_{n−1}]_{D_n − 1}`; consequently, for `v ∈ K_1`, `(∀ k, v^{(k+1)} ∉ ran T_{k+1}^*) ↔ v ∉ ran T_1^*`. -/
def stmt_lem_kerTn : Prop :=
  ∀ c : A5Data, IsA5Construction c → c.HasP7Jordan →
    (∀ n, 1 ≤ n → LinearMap.ker (c.T n : Blk c.D n →ₗ[ℂ] Blk c.D n) = Submodule.span ℂ {c.kerVec n}) ∧
    ∀ v : Blk c.D 1,
      (∀ k, c.iterEmbed k v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T (k + 1)) :
        Blk c.D (k + 1) →ₗ[ℂ] Blk c.D (k + 1))) ↔
      v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1)

/-- Existence and uniqueness of the dual test vectors `φ_n^{(t)}` (l.1156–1163): for `v ∈ K_1 \ ran T_1^*`,
`n = k + 1 ≥ 2` and `1 ≤ t ≤ m_n − 1`, there is a unique `φ_1` with `dualTestSet c v k 1 = {φ_1}`,
`dualTestSet c v k t = {T_n^{t−1} φ_1}`, and `‖T_n^{t−1} φ_1‖ ≤ ‖φ_1‖`. -/
def stmt_dual_testvectors : Prop :=
  ∀ (c : A5Data) (v : Blk c.D 1), IsA5Construction c → c.HasP7Jordan →
    v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1) →
    ∀ k, 1 ≤ k → ∃ φ₁ : Blk c.D (k + 1), c.dualTestSet v k 1 = {φ₁} ∧
      ∀ t, 1 ≤ t → t + 1 ≤ mSeq c.D (k + 1) →
        c.dualTestSet v k t = {(c.T (k + 1) ^ (t - 1)) φ₁} ∧
        ‖(c.T (k + 1) ^ (t - 1)) φ₁‖ ≤ ‖φ₁‖

/-- **Lemma 7.6** (version 3, `lem:W2star`, l.1170–1179), finite-stage form under `(S^*_v)`: for `n = k + 1 ≥ 2` and
`φ ∈ dualTestSet c v k t`, (a*) `‖A^{m_{k'}} (J_n φ)‖ ≤ 2^{3−n} ‖A^{m_{k'}}‖` for every stage `k' ≥ n` if
`t ≤ m_n − 1`, and (b*) `|⟨A^{m_{k'} − s} (J_n φ), J_1 v⟩ − δ_st ‖A^{m_{k'}}‖| ≤ (4 · 2^{−n} + e) ‖A^{m_{k'}}‖`
for `1 ≤ s, t ≤ m_n − 2`, every `e > 0` and all large `k'`. -/
def stmt_W2star_construction : Prop :=
  ∀ (c : A5Data) (v : Blk c.D 1), IsA5Construction c → c.HasP7Jordan →
    v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1) →
    c.SatisfiesSuStar v → ∀ (k t : ℕ) (φ : Blk c.D (k + 1)), 1 ≤ k → 1 ≤ t → φ ∈ c.dualTestSet v k t →
      (t + 1 ≤ mSeq c.D (k + 1) → ∀ k', k + 1 ≤ k' →
        ‖(c.A ^ mSeq c.D k') (c.J (k + 1) φ)‖ ≤ 8 / 2 ^ (k + 1) * ‖c.A ^ mSeq c.D k'‖) ∧
      (t + 2 ≤ mSeq c.D (k + 1) → ∀ s, 1 ≤ s → s + 2 ≤ mSeq c.D (k + 1) → ∀ e : ℝ, 0 < e →
        ∀ᶠ k' in Filter.atTop,
          ‖⟪c.J 1 v, (c.A ^ (mSeq c.D k' - s)) (c.J (k + 1) φ)⟫_ℂ -
              (if s = t then (‖c.A ^ mSeq c.D k'‖ : ℂ) else 0)‖ ≤
            (4 / 2 ^ (k + 1) + e) * ‖c.A ^ mSeq c.D k'‖)

/-- **Lemma 7.6** (version 3, `lem:W2star`, l.1170–1179), full limit and scaling form: for `A = β A'` (`0 < β ≤ 1`)
with `A'` built under `(S^*_v)`, along every ultrafilter `𝒰 ≤ atTop` the WOT limits `W_(s)` of
`A^{m_n − s} / ‖A^{m_n}‖` exist and satisfy (a*) `‖W_(0) φ_n^{(t)}‖ ≤ 2^{3−n}`,
(b*) `|β^s ⟨W_(s) φ_n^{(t)}, v⟩ − δ_st| ≤ 4 · 2^{−n}`, (c*) `|⟨W_(s) φ_n^{(t)}, v⟩| ≤ C_s ‖v‖ ‖φ_n^{(1)}‖`,
and `v ∉ ran A^*`. -/
def stmt_W2star_limits : Prop :=
  ∀ (c : A5Data) (v : Blk c.D 1) (β : ℝ), IsA5Construction c → c.HasP7Jordan →
    v ∉ LinearMap.range (ContinuousLinearMap.adjoint (c.T 1) : Blk c.D 1 →ₗ[ℂ] Blk c.D 1) →
    c.SatisfiesSuStar v → 0 < β → β ≤ 1 →
    ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ Filter.atTop →
    ∃ W : ℕ → ell2 →L[ℂ] ell2,
      (∀ s, Filter.Tendsto
        (fun n => (ContinuousLinearMapWOT.ofCLM
          (‖((β : ℂ) • c.A) ^ mSeq c.D n‖⁻¹ • ((β : ℂ) • c.A) ^ (mSeq c.D n - s)) : ell2 →WOT[ℂ] ell2))
        (𝒰 : Filter ℕ) (nhds (ContinuousLinearMapWOT.ofCLM (W s)))) ∧
      (∀ s, ((β : ℂ) • c.A) * W (s + 1) = W s ∧ W (s + 1) * ((β : ℂ) • c.A) = W s) ∧
      (∀ s, ‖W s‖ ≤ ratioConst ((β : ℂ) • c.A) (mSeq c.D) s) ∧
      (∀ (k t : ℕ) (φ₁ φ : Blk c.D (k + 1)), 1 ≤ k → 1 ≤ t →
        φ₁ ∈ c.dualTestSet v k 1 → φ ∈ c.dualTestSet v k t →
        (t + 1 ≤ mSeq c.D (k + 1) → ‖W 0 (c.J (k + 1) φ)‖ ≤ 8 / 2 ^ (k + 1)) ∧
        (t + 2 ≤ mSeq c.D (k + 1) → ∀ s, 1 ≤ s → s + 2 ≤ mSeq c.D (k + 1) →
          ‖(β : ℂ) ^ s * ⟪c.J 1 v, W s (c.J (k + 1) φ)⟫_ℂ - (if s = t then 1 else 0)‖ ≤ 4 / 2 ^ (k + 1)) ∧
        ∀ s, 1 ≤ s →
          ‖⟪c.J 1 v, W s (c.J (k + 1) φ)⟫_ℂ‖ ≤
            ratioConst ((β : ℂ) • c.A) (mSeq c.D) s * ‖v‖ * ‖φ₁‖) ∧
      c.J 1 v ∉ Set.range (ContinuousLinearMap.adjoint ((β : ℂ) • c.A))

end ISP
