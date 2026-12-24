import ISP.A5D

/-!
# The recursion

The state at the level `n` (`St`) consists of the level, the number `λ_n`, the last `τ`, the exponent `m_n`, two vectors
`u`, `w` (the images of the vectors chosen in the first level), the scaling `β`, and a bound `M` for the norms of the
test vectors of the levels up to `n`. `Next ρ n s s'` says that `s'` is a next state: the step is one of `exists_step`
(`ISP/A5A.lean`), it has the properties `GoodC` that give transitivity, and `τ` and `ε` are below the bounds that the
data `A5Data` have to satisfy.

* `exists_next`: every state has a next one. The choices are made in the order `τ`, number of copies and multipliers,
  `ε`, `λ_{n+1}`. All conditions on `τ`, `ε`, `λ_{n+1}` are upper bounds in terms of what is chosen before, so they hold
  for all sufficiently small positive numbers (`ev_lin`). In the step from the level `0`, `u`, `w` and `β` are chosen
  after the first level.
* `exists_seq`: a sequence of states.

The test vectors enter through the supremum `supNorm` of the norms of the sets `testE` and `dualE`. In the recursion
this is just a number; that these sets have one element is known from `testvectors` and `dual_testvectors` once the data
are complete.

The construction itself is that of [10]; the form used here is the one-block case of the argument of Liu and Guo.
-/

set_option linter.unusedSectionVars false

namespace ISP.A5C

open Polynomial Filter Topology Base41

/-! ### Small numbers -/

/-- `c t ≤ r` for all small `t > 0`. -/
theorem ev_lin (c : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ t in 𝓝[>] (0 : ℝ), c * t ≤ r := by
  have h1 : Tendsto (fun t : ℝ => c * t) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => c * t) (𝓝 0) (𝓝 (c * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact (h1.eventually_lt_const hr).mono fun _ h => h.le

theorem ev_le {r : ℝ} (hr : 0 < r) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ r := (ev_lin 1 hr).mono fun t h => by rwa [one_mul] at h

theorem ev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := eventually_mem_nhdsWithin

/-! ### Test vectors -/

section Test

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The first test vectors of an operator `S`, the exponent `m` and a vector `w`. -/
def testE (S : E →L[ℂ] E) (m : ℕ) (w : E) : Set E :=
  {ψ | (∀ x, inner ℂ ψ ((S ^ m) x) = 0) ∧
    ∀ j < m, inner ℂ ψ ((S ^ j) w) = if j = m - 1 then (‖S ^ m‖ : ℂ) else 0}

/-- The adjoint operator on a finite-dimensional space. -/
noncomputable def adj (S : E →L[ℂ] E) : E →L[ℂ] E :=
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  ContinuousLinearMap.adjoint S

theorem inner_adj (S : E →L[ℂ] E) (x y : E) : inner ℂ x (adj S y) = inner ℂ (S x) y := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  exact ContinuousLinearMap.adjoint_inner_right S x y

/-- The first dual test vectors. -/
def dualE (S : E →L[ℂ] E) (m : ℕ) (w : E) : Set E :=
  {φ | (S ^ m) φ = 0 ∧ ∀ j < m, inner ℂ φ ((adj S ^ j) w) = if j = m - 1 then (‖S ^ m‖ : ℂ) else 0}

/-- The supremum of the norms of the elements of a set. -/
noncomputable def supNorm (A : Set E) : ℝ := sSup (norm '' A)

theorem norm_le_supNorm {A : Set E} {a : E} (hA : A = {a}) {b : E} (hb : b ∈ A) : ‖b‖ ≤ supNorm A := by
  rw [hA] at hb ⊢
  rw [Set.mem_singleton_iff.1 hb, supNorm, Set.image_singleton, csSup_singleton]

/-- An operator with a power `0` is not onto. -/
theorem exists_notMem_range [Nontrivial E] {S : E →L[ℂ] E} {d : ℕ} (h : S ^ d = 0) : ∃ u, u ∉ Set.range S := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : ℕ, Function.Surjective (S ^ k) := fun k => by
    induction k with
    | zero => exact fun x => ⟨x, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨y, hy⟩ := hcon x
      obtain ⟨z, hz⟩ := ih y
      exact ⟨z, by rw [pow_succ_apply, hz, hy]⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨y, hy⟩ := h1 d x
  rw [h] at hy
  exact hx hy.symm

theorem adj_pow_eq_zero {S : E →L[ℂ] E} {d : ℕ} (h : S ^ d = 0) : adj S ^ d = 0 := by
  have h1 : ∀ (k : ℕ) (x y : E), inner ℂ x ((adj S ^ k) y) = inner ℂ ((S ^ k) x) y := fun k => by
    induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro x y
      rw [pow_succ_apply, inner_adj, ih, ← clm_mul_apply, ← pow_succ]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [h1, h, zero_apply, zero_apply, inner_zero_left, inner_zero_right]

end Test

/-! ### States -/

/-- The state at a level. -/
structure St where
  /-- The level `(E_n, S_n, v_n)`. -/
  L : Lv Unit
  /-- The number `λ_n`. -/
  lam : ℝ
  /-- The number `τ_n` of the last step (`1` for `n = 0`). -/
  τ : ℝ
  /-- The exponent `m_n` of Lemma 3.1. -/
  m : ℕ
  /-- The image of the vector `u ∈ K_1`. -/
  u : L.E
  /-- The image of the vector that is called `v ∈ K_1` in the paper. -/
  w : L.E
  /-- The scaling `β`. -/
  β : ℝ
  /-- A bound for the norms of the test vectors of the levels up to `n`. -/
  M : ℝ
  lam_pos : 0 < lam
  lam_le : lam ≤ 1
  τ_pos : 0 < τ
  β_pos : 0 < β
  β_le : β ≤ 1
  M_nonneg : 0 ≤ M

/-- The number `η'` of the conditions `(S_u)` and `(S^*_v)` for the step from `n` to `n + 1`. -/
noncomputable def St.eta (s : St) (n : ℕ) : ℝ :=
  min ((1 / 2 : ℝ) ^ (n + 3)) ((1 / 2 : ℝ) ^ (n + 1) / (1 + (1 + ‖s.u‖ + ‖s.w‖) * s.M))

theorem St.eta_pos (s : St) (n : ℕ) : 0 < s.eta n := by
  have := s.M_nonneg
  exact lt_min (by positivity) (by positivity)

/-- The bounds for `τ` and `ε` in the step from the state `s`, for `d'` the next dimension. -/
structure Bounds (ρ : ℕ → ℝ) (n : ℕ) (s : St) (d' : ℕ) (τ ε : ℝ) : Prop where
  /-- `τ_{n+1} ≤ τ_n / 2`, for `‖A - hat T_n‖ ≤ 2 τ_{n+1}`. -/
  half : τ ≤ s.τ / 2
  /-- (S), `(S_u)` and `(S^*_v)` together, by the number `s.eta n`. -/
  sep : ∀ j, 1 ≤ j → j < s.L.d → τ * (4 * s.L.d + 6) ≤ s.eta n * ‖s.L.S ^ j‖
  /-- (Q). -/
  sum : 2 * τ * (∑ k ∈ Finset.range s.L.d, (n : ℝ) ^ (k + 1) * ‖s.L.S ^ k‖) ≤ 1 / 2
  /-- The bound for `τ_{n+1}` in the proof of Lemma 7.1. -/
  decay_τ : ∀ j, 1 ≤ j → j < s.L.d → 4 * j * τ * s.β ^ j ≤ ρ j
  /-- The bound for `ε_{n+1}` in the proof of Lemma 7.1. -/
  decay_ε : ∀ j, s.L.d ≤ j → j < d' → 4 * ε * s.β ^ j ≤ ρ j

/-- What is chosen in a step. -/
structure Choice where
  /-- The number of copies is `N + 2`. -/
  N : ℕ
  τ : ℝ
  ε : ℝ
  /-- The multipliers. -/
  a : ℕ → ℂ

/-- `s'` is a next state after `s` at the level `n`. -/
structure Next (ρ : ℕ → ℝ) (n : ℕ) (s s' : St) (o : Choice)
    (V : Cop s.L.E (o.N + 1) ≃ₗᵢ[ℂ] s'.L.E) : Prop where
  d_eq : s'.L.d = (o.N + 2) * s.L.d
  v_eq : s'.L.v () = V (emb 0 (s.L.v ()))
  τ_pos : 0 < o.τ
  τ_le : o.τ ≤ 1
  ε_pos : 0 < o.ε
  N_pos : 1 ≤ o.N
  nodes : Nodes o.N o.τ o.a
  step : ∃ W : Cop s.L.E (o.N + 1) →L[ℂ] Cop s.L.E (o.N + 1),
    StepOp s.L.S (s.L.v ()) s.L.d o.N o.τ o.ε o.a W ∧ Transfer W ∧ ∀ x, s'.L.S (V x) = V (W x)
  good : GoodC n s.L s.lam s'.L s'.lam ⟨o.N, V.toLinearIsometry⟩
  τ_eq : s'.τ = o.τ
  bounds : Bounds ρ n s s'.L.d o.τ o.ε
  m_zero : n = 0 → s'.m = 2
  m_succ : 1 ≤ n → s'.m = s.m - 2 + 2 * s.L.d
  M_le : s.M ≤ s'.M
  M_test : supNorm (testE s'.L.S s'.m s'.u) ≤ s'.M
  M_dual : supNorm (dualE s'.L.S s'.m s'.w) ≤ s'.M
  u_zero : n = 0 → s'.u ∉ Set.range s'.L.S
  w_zero : n = 0 → s'.w ∉ Set.range (adj s'.L.S)
  β_zero : n = 0 → ∀ j, 1 ≤ j → j < s'.L.d → s'.β ^ j ≤ ρ j
  u_succ : 1 ≤ n → s'.u = V (jc o.N s.u)
  w_succ : 1 ≤ n → s'.w = V (jc o.N s.w)
  β_succ : 1 ≤ n → s'.β = s.β

theorem ev_fin (d : ℕ) {P : ℕ → ℝ → Prop} (h : ∀ j < d, ∀ᶠ t in 𝓝[>] (0 : ℝ), P j t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j < d, P j t := by
  have h1 := (Filter.eventually_all_finset (Finset.range d)).2 fun j hj => h j (Finset.mem_range.1 hj)
  exact h1.mono fun t ht j hj => ht j (Finset.mem_range.2 hj)

theorem Lv.nontrivial (L : Lv Unit) : Nontrivial L.E :=
  ⟨⟨_, 0, L.lev.li.ne_zero ((), ⟨0, L.lev.pos⟩)⟩⟩

/-- Every state has a next one. -/
theorem exists_next {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) (n : ℕ) (s : St) :
    ∃ (s' : St) (o : Choice) (V : Cop s.L.E (o.N + 1) ≃ₗᵢ[ℂ] s'.L.E), Next ρ n s s' o V := by
  have hd := s.L.lev.pos
  have hβ := s.β_pos
  obtain ⟨τ₀, hτ₀, hτ₀1, hstep⟩ := exists_step (v := s.L.v ()) s.L.lev (δ := s.lam / 2) (half_pos s.lam_pos)
  -- `τ`
  have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j < s.L.d, 1 ≤ j → t * (4 * s.L.d + 6) ≤ s.eta n * ‖s.L.S ^ j‖ :=
    ev_fin _ fun j hj => by
      have h0 : s.L.S ^ j ≠ 0 := fun h => by
        refine s.L.lev.li.ne_zero ((), ⟨j, hj⟩) ?_
        change (s.L.S ^ j) (s.L.v ()) = 0
        rw [h]
        rfl
      filter_upwards [ev_lin (4 * s.L.d + 6) (mul_pos (s.eta_pos n) (norm_pos_iff.2 h0))] with t ht _
      rwa [mul_comm]
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j < s.L.d, 1 ≤ j → 4 * j * t * s.β ^ j ≤ ρ j := ev_fin _ fun j _ => by
    filter_upwards [ev_lin (4 * j * s.β ^ j) (hρ j)] with t ht _
    linarith
  obtain ⟨τ, hτ0, hτ1, hτ2, hτ3, hτ4, hτ5, hτ6⟩ := (ev_pos.and ((ev_le hτ₀).and ((ev_le (half_pos s.τ_pos)).and
    ((ev_le (half_pos s.lam_pos)).and (e1.and (e2.and
      (ev_lin (2 * ∑ k ∈ Finset.range s.L.d, (n : ℝ) ^ (k + 1) * ‖s.L.S ^ k‖) one_half_pos))))))).exists
  -- the number of copies, the multipliers, `ε`
  obtain ⟨N, a, hnod, hdN, ς₀, hς₀, hW⟩ := hstep τ hτ0 hτ1
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j < (N + 2) * s.L.d, 4 * t * s.β ^ j ≤ ρ j := ev_fin _ fun j _ => by
    filter_upwards [ev_lin (4 * s.β ^ j) (hρ j)] with t ht
    linarith
  obtain ⟨ε, hε0, hε1, hε2⟩ := (ev_pos.and ((ev_le hς₀).and e3)).exists
  obtain ⟨W, hop, htr, hWL, C, hC, hlift⟩ := hW ε hε0 hε1
  -- the next number `λ`
  have hn1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨ϖ, hϖ, hdet⟩ := detect s.L.lev hWL (fun i => by
      rw [pr_unit hWL]
      refine ContinuousLinearMap.ext fun x => Cop.ext fun j => ?_
      rw [pg_apply, pr_unit s.L.lev]
      rfl) (B := Fintype.card (Unit × Bool)) (fun _ ξ g _ h _ => htr ξ g h) hn1
  obtain ⟨lam', hl0, hl1, hl2, hl3⟩ := (ev_pos.and ((ev_le (half_pos s.lam_pos)).and
    ((ev_lin C (show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)).and
      (ev_le (show (0 : ℝ) < ϖ / (4 * ((n : ℝ) + 1)) by positivity))))).exists
  let L' : Lv Unit :=
    { E := Cop s.L.E (N + 1), S := W, v := fun _ => emb 0 (s.L.v ()), d := (N + 2) * s.L.d, lev := hWL }
  let V : Cop s.L.E (N + 1) ≃ₗᵢ[ℂ] L'.E := LinearIsometryEquiv.refl ℂ _
  have : Nontrivial L'.E := Lv.nontrivial L'
  have hcj : ∀ T : Cop s.L.E (N + 1) →L[ℂ] Cop s.L.E (N + 1), cj V.toLinearIsometry T = T := fun T =>
    ContinuousLinearMap.ext fun x => cj_apply_map V.toLinearIsometry T x
  have hV : ∀ x, iadj V.toLinearIsometry x = x := fun x => iadj_apply V.toLinearIsometry x
  have hgood : GoodC n s.L s.lam L' lam' ⟨N, V.toLinearIsometry⟩ := by
    refine
      { surj := V.surjective
        near := ?_
        lift := ⟨C, by linarith, hl2, fun U hU U' hU' => ?_⟩
        pos := hl0
        half := hl1
        test := ⟨ϖ, hϖ, hl3, fun x y hx hy hxy => ?_⟩ }
    · change ‖W - cj V.toLinearIsometry (xop s.L.S (N + 1))‖ ≤ _
      rw [hcj]
      exact hop.near.trans hτ3
    · obtain ⟨q, c1, c2, c3, c4⟩ := hlift U hU U' hU'
      refine ⟨q, c1, c2, c3, ?_⟩
      change ‖aeval W q - cj V.toLinearIsometry (dl (N + 1) U U')‖ ≤ _
      rw [hcj]
      exact c4
    · refine hdet x y (by rwa [one_div_one_div]) (by rwa [one_div_one_div]) fun z z' hz hz' => hxy z z' ?_ ?_
      · rwa [lm_apply, hV]
      · rwa [lp'_apply, hV]
  have hbd : Bounds ρ n s L'.d τ ε := ⟨hτ2, fun j h1 h2 => hτ4 j h2 h1, by linarith, fun j h1 h2 => hτ5 j h2 h1,
    fun j _ h2 => hε2 j h2⟩
  have hN1 : 1 ≤ N := Nat.le_trans hd hdN
  -- the other entries of the state
  obtain ⟨m', u', w', β', hβ0, hβ1, k1, k2, k3, k4, k5, k6, k7, k8⟩ :
      ∃ (m' : ℕ) (u' w' : L'.E) (β' : ℝ), 0 < β' ∧ β' ≤ 1 ∧
      (n = 0 → m' = 2) ∧ (1 ≤ n → m' = s.m - 2 + 2 * s.L.d) ∧ (n = 0 → u' ∉ Set.range L'.S) ∧
      (n = 0 → w' ∉ Set.range (adj L'.S)) ∧ (n = 0 → ∀ j, 1 ≤ j → j < L'.d → β' ^ j ≤ ρ j) ∧
      (1 ≤ n → u' = V (jc N s.u)) ∧ (1 ≤ n → w' = V (jc N s.w)) ∧ (1 ≤ n → β' = s.β) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · obtain ⟨u', hu'⟩ := exists_notMem_range hWL.pow
      obtain ⟨w', hw'⟩ := exists_notMem_range (adj_pow_eq_zero hWL.pow)
      have e4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j < L'.d, t ≤ ρ j := ev_fin _ fun j _ => ev_le (hρ j)
      obtain ⟨β', hb0, hb1, hb2⟩ := (ev_pos.and ((ev_le one_pos).and e4)).exists
      have hn' : ¬ 1 ≤ n := by omega
      exact ⟨2, u', w', β', hb0, hb1, fun _ => rfl, fun h => absurd h hn', fun _ => hu', fun _ => hw',
        fun _ j h1 h2 => (pow_le_of_le_one hb0.le hb1 (by omega)).trans (hb2 j h2), fun h => absurd h hn',
        fun h => absurd h hn', fun h => absurd h hn'⟩
    · have hn' : ¬ n = 0 := by omega
      exact ⟨_, _, _, _, s.β_pos, s.β_le, fun h => absurd h hn', fun _ => rfl, fun h => absurd h hn',
        fun h => absurd h hn', fun h => absurd h hn', fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  let M' : ℝ := max s.M (max (supNorm (testE L'.S m' u')) (supNorm (dualE L'.S m' w')))
  let s' : St :=
    { L := L', lam := lam', τ := τ, m := m', u := u', w := w', β := β', M := M'
      lam_pos := hl0, lam_le := by linarith [s.lam_le], τ_pos := hτ0, β_pos := hβ0, β_le := hβ1
      M_nonneg := s.M_nonneg.trans (le_max_left _ _) }
  exact ⟨s', ⟨N, τ, ε, a⟩, V,
    { d_eq := rfl
      v_eq := rfl
      τ_pos := hτ0
      τ_le := hτ1.trans hτ₀1
      ε_pos := hε0
      N_pos := hN1
      nodes := hnod
      step := ⟨W, hop, htr, fun _ => rfl⟩
      good := hgood
      τ_eq := rfl
      bounds := hbd
      m_zero := k1
      m_succ := k2
      M_le := le_max_left _ _
      M_test := (le_max_left _ _).trans (le_max_right _ _)
      M_dual := (le_max_right _ _).trans (le_max_right _ _)
      u_zero := k3
      w_zero := k4
      β_zero := k5
      u_succ := k6
      w_succ := k7
      β_succ := k8 }⟩

/-- The level `E_0 = ℂ`, `S_0 = 0`. -/
noncomputable def lv0 : Lv Unit where
  E := ℂ
  S := 0
  v := fun _ => 1
  d := 1
  lev := by
    refine IsLevel.of_span Nat.one_pos (by rw [pow_one]) (by rw [norm_zero]; exact one_pos) ?_ fun x _ => ?_
    · rw [Fintype.card_unit, one_mul, Module.finrank_self]
    · have h1 : (1 : ℂ) ∈ Submodule.span ℂ
          (Set.range fun q : Unit × Fin 1 => ((0 : ℂ →L[ℂ] ℂ) ^ (q.2 : ℕ)) ((fun _ : Unit => (1 : ℂ)) q.1)) :=
        Submodule.subset_span ⟨((), 0), rfl⟩
      have h2 := Submodule.smul_mem _ x h1
      rwa [smul_eq_mul, mul_one] at h2

/-- The first state. -/
noncomputable def st0 : St where
  L := lv0
  lam := 1
  τ := 1
  m := 2
  u := 0
  w := 0
  β := 1
  M := 0
  lam_pos := one_pos
  lam_le := le_rfl
  τ_pos := one_pos
  β_pos := one_pos
  β_le := le_rfl
  M_nonneg := le_rfl

/-- A sequence of states. -/
theorem exists_seq {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) : ∃ (s : ℕ → St) (o : ℕ → Choice)
    (V : ∀ n, Cop (s n).L.E ((o n).N + 1) ≃ₗᵢ[ℂ] (s (n + 1)).L.E), s 0 = st0 ∧
      ∀ n, Next ρ n (s n) (s (n + 1)) (o n) (V n) := by
  choose f o V h using fun (n : ℕ) (s : St) => exists_next hρ n s
  let s : ℕ → St := fun n => Nat.rec (motive := fun _ => St) st0 (fun n s => f n s) n
  exact ⟨s, fun n => o n (s n), fun n => V n (s n), rfl, fun n => h n (s n)⟩

end ISP.A5C
