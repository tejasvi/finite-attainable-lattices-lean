import ISP.AllCQn
import ISP.AllCPow
import ISP.AllCRun
import ISP.SpecAllC
import ISP.A5Use

/-!
# The choice of the data (proof of Theorem 10.1)

Let `ord` be a partial order on `ℕ` and `κ : ℕ → Bool`, and suppose that `{q : κ q = false}` has a run block
(`RunBlock`). `exists_dat` gives data with all properties that are used in the proof.

The diagonal blocks are chosen by recursion (`exists_seq`, `exists_diag`). Let `A_j`, `ζ^j`, `η_j` be given for `j < n`.
* `A_n = β_n B_n` with vectors `u_n`, `v_n` is given by `tv_dual_supply_all`, with `‖A_n^b‖` at most `1`, `η_j / 2` and
  `ζ^j_{4 (n+1)^2 b}` for `b ≥ 1` and `j < n`, if the block `n` is infinite;
* `ζ^n` is a positive nonincreasing sequence below the bounds in `TV.Good` (`exists_zeta`), and constant `1` if the
  block `n` is one-dimensional;
* `η_n` is given by `exists_eta`, and depends on `A_0, …, A_n` only.

After that the weights `w_k` and the couplings are chosen: the entries of the run block for the numbers `w_k ^ 2`
between one-dimensional blocks, and small positive numbers otherwise.
-/

namespace ISP.AllC

open CountOp Filter Topology Finset DistG57
open scoped InnerProductSpace

/-! ### Choices -/

/-- Recursive choice of a sequence `f` with `R n f (f n)`, where `R n f x` depends on `f 0, …, f (n - 1)` only. -/
theorem exists_seq {X : Type*} [Inhabited X] (R : ℕ → (ℕ → X) → X → Prop)
    (hloc : ∀ n f g x, (∀ k < n, f k = g k) → R n f x → R n g x)
    (h : ∀ n f, (∀ k < n, R k f (f k)) → ∃ x, R n f x) : ∃ f : ℕ → X, ∀ n, R n f (f n) := by
  classical
  let F : ℕ → ℕ → X := fun n => Nat.rec (fun _ => default)
    (fun n f => if hx : ∃ x, R n f x then Function.update f n hx.choose else f) n
  have hF : ∀ n, F (n + 1) = if hx : ∃ x, R n (F n) x then Function.update (F n) n hx.choose else F n := fun _ => rfl
  have h1 : ∀ n k, k ≠ n → F (n + 1) k = F n k := fun n k hk => by
    rw [hF]
    split_ifs
    · exact Function.update_of_ne hk _ _
    · rfl
  have h2 : ∀ n k, k < n → F n k = F (k + 1) k := fun n k hk => by
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h3 | rfl
      · rw [h1 n k h3.ne, ih h3]
      · rfl
  let f : ℕ → X := fun k => F (k + 1) k
  have hfF : ∀ n, ∀ k < n, f k = F n k := fun n k hk => (h2 n k hk).symm
  refine ⟨f, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨x, hx⟩ := h n f ih
    have hx' : ∃ x, R n (F n) x := ⟨x, hloc n f (F n) x (hfF n) hx⟩
    have h3 : f n = hx'.choose := by
      change F (n + 1) n = _
      rw [hF, dite_eq_left hx']
      exact Function.update_self _ _ _
    rw [h3]
    exact hloc n (F n) f _ (fun k hk => (hfF n k hk).symm) hx'.choose_spec

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_low (n : ℕ) (g : ℕ → ℝ) (hg : ∀ j < n, 0 < g j) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ j < n, r ≤ g j := by
  induction n with
  | zero => exact ⟨1, one_pos, le_rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    obtain ⟨r, h1, h2, h3⟩ := ih fun j hj => hg j (hj.trans (Nat.lt_succ_self n))
    refine ⟨min r (g n), lt_min h1 (hg n (Nat.lt_succ_self n)), (min_le_left _ _).trans h2, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · exact (min_le_left _ _).trans (h3 j h)
    · exact min_le_right _ _

/-- A positive nonincreasing sequence below a positive one. -/
theorem exists_anti (c : ℕ → ℝ) (hc : ∀ r, 0 < c r) : ∃ z : ℕ → ℝ, Antitone z ∧ (∀ r, 0 < z r) ∧ ∀ r, z r ≤ c r := by
  let z : ℕ → ℝ := fun r => Nat.rec (c 0) (fun r y => min y (c (r + 1))) r
  have hz : ∀ r, z (r + 1) = min (z r) (c (r + 1)) := fun _ => rfl
  refine ⟨z, antitone_nat_of_succ_le fun r => (hz r).le.trans (min_le_left _ _), fun r => ?_, fun r => ?_⟩
  · induction r with
    | zero => exact hc 0
    | succ r ih =>
      rw [hz]
      exact lt_min ih (hc _)
  · cases r with
    | zero => exact le_rfl
    | succ r =>
      rw [hz]
      exact min_le_right _ _

/-- The sequence `ζ` for an infinite block. -/
theorem exists_zeta {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ φ : ℕ → ℕ → ell2} {β : ℝ} (hB1 : ‖B‖ ≤ 1)
    (htv : TVProps B u m ψ) (hβ0 : 0 < β) :
    ∃ z : ℕ → ℝ, Antitone z ∧ (∀ r, 0 < z r) ∧
      (∀ r : ℕ, 3 * ((r : ℝ) + 2) ^ (r + 1) * z r * 2 ^ r ≤ ‖((β : ℂ) • B) ^ (r + 1)‖) ∧
      ∀ (r : ℕ) (M : ℝ), (M = 1 ∨ ∃ l, 2 ≤ l ∧ m l ≤ r + 3 ∧ (M = ‖ψ l 1‖ ∨ M = ‖φ l 1‖)) →
        3 * ((r : ℝ) + 2) ^ (r + 1) * z r * 2 ^ r * (barRatioConst ((β : ℂ) • B) m (2 * r + 3) * M) ≤ 1 := by
  set A := (β : ℂ) • B with hA
  have hpos : ∀ r, 0 < ‖A ^ (r + 1)‖ := fun r => by
    obtain ⟨n, hn⟩ := (htv.1.eventually_ge_atTop (r + 1)).exists
    refine norm_pos_iff.2 fun h => (norm_pow_pos htv hβ0 n).ne' ?_
    rw [← hA, ← Nat.add_sub_of_le hn, pow_add, h, zero_mul, norm_zero]
  have hbar : ∀ N, 0 < barRatioConst A m N := fun N => by
    refine lt_of_lt_of_le ?_ (WFFinProof.ratioConst_le_barRatioConst _ _ (Nat.zero_le N))
    obtain ⟨_, _, _, _, hBpos⟩ := htv.2.1
    have h1 := DistG3.inv_pow_le_ratioConst hβ0 hB1 htv.1 (fun n => (hBpos n).1) htv.2.2.1 0
    rw [pow_zero, inv_one] at h1
    exact one_pos.trans_le h1
  -- a bound for the norms of the test vectors
  have hμ : ∀ r : ℕ, ∃ μ : ℝ, 0 < μ ∧
      ∀ M : ℝ, (M = 1 ∨ ∃ l, 2 ≤ l ∧ m l ≤ r + 3 ∧ (M = ‖ψ l 1‖ ∨ M = ‖φ l 1‖)) → M ≤ μ := fun r => by
    obtain ⟨L, hL⟩ := (htv.1.eventually_ge_atTop (r + 4)).exists_forall_of_atTop
    have h0 : ∀ l, 0 ≤ ‖ψ l 1‖ + ‖φ l 1‖ := fun l => add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1 : 0 ≤ ∑ l ∈ range L, (‖ψ l 1‖ + ‖φ l 1‖) := sum_nonneg fun l _ => h0 l
    refine ⟨1 + ∑ l ∈ range L, (‖ψ l 1‖ + ‖φ l 1‖), by linarith, ?_⟩
    rintro M (rfl | ⟨l, -, hl, hM⟩)
    · linarith
    · have h2 : l ∈ range L := mem_range.2 (by
        by_contra h
        have := hL l (not_lt.1 h)
        omega)
      have h3 := single_le_sum (f := fun l => ‖ψ l 1‖ + ‖φ l 1‖) (fun l _ => h0 l) h2
      have h4 := norm_nonneg (ψ l 1)
      have h5 := norm_nonneg (φ l 1)
      rcases hM with rfl | rfl <;> linarith
  choose μ hμ0 hμ using hμ
  let K : ℕ → ℝ := fun r => 3 * ((r : ℝ) + 2) ^ (r + 1) * 2 ^ r
  have hK : ∀ r, 0 < K r := fun r => by
    dsimp only [K]
    positivity
  have hq : ∀ r, 0 < barRatioConst A m (2 * r + 3) * μ r := fun r => mul_pos (hbar _) (hμ0 r)
  obtain ⟨z, hz1, hz2, hz3⟩ := exists_anti
    (fun r => min (‖A ^ (r + 1)‖ / K r) (1 / (K r * (barRatioConst A m (2 * r + 3) * μ r))))
    fun r => lt_min (div_pos (hpos r) (hK r)) (one_div_pos.2 (mul_pos (hK r) (hq r)))
  refine ⟨z, hz1, hz2, fun r => ?_, fun r M hM => ?_⟩
  · have h1 := (hz3 r).trans (min_le_left _ _)
    rw [le_div_iff₀ (hK r)] at h1
    refine le_trans (le_of_eq ?_) h1
    dsimp only [K]
    ring
  · have h1 := (hz3 r).trans (min_le_right _ _)
    rw [le_div_iff₀ (mul_pos (hK r) (hq r))] at h1
    have h2 : barRatioConst A m (2 * r + 3) * M ≤ barRatioConst A m (2 * r + 3) * μ r :=
      mul_le_mul_of_nonneg_left (hμ r M hM) (hbar _).le
    have h3 : 0 ≤ 3 * ((r : ℝ) + 2) ^ (r + 1) * z r * 2 ^ r := by
      have := (hz2 r).le
      positivity
    refine (mul_le_mul_of_nonneg_left h2 h3).trans (le_trans (le_of_eq ?_) h1)
    dsimp only [K]
    ring

/-! ### The diagonal blocks -/

/-- What is chosen in one step of the recursion. -/
structure Step where
  B : ell2 →L[ℂ] ell2
  β : ℝ
  u : ell2
  v : ell2
  m : ℕ → ℕ
  ψ : ℕ → ℕ → ell2
  φ : ℕ → ℕ → ell2
  ζ : ℕ → ℝ
  η : ℝ

noncomputable instance : Inhabited Step := ⟨⟨0, 0, 0, 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, 0⟩⟩

/-- `A = β B`. -/
noncomputable def Step.A (x : Step) : ell2 →L[ℂ] ell2 := (x.β : ℂ) • x.B

/-- The properties of an infinite block that do not depend on the other blocks. -/
structure Step.Inf (x : Step) : Prop where
  trans : IsTransitive x.B
  B_le : ‖x.B‖ ≤ 1
  β_pos : 0 < x.β
  β_le : x.β ≤ 1
  sr : spectralRadius ℂ x.A = 0
  tv : TVProps x.B x.u x.m x.ψ
  dtv : DualTVProps x.B x.v x.m x.φ
  ζ_pow : ∀ r : ℕ, 3 * ((r : ℝ) + 2) ^ (r + 1) * x.ζ r * 2 ^ r ≤ ‖x.A ^ (r + 1)‖
  ζ_C : ∀ (r : ℕ) (M : ℝ), (M = 1 ∨ ∃ l, 2 ≤ l ∧ x.m l ≤ r + 3 ∧ (M = ‖x.ψ l 1‖ ∨ M = ‖x.φ l 1‖)) →
    3 * ((r : ℝ) + 2) ^ (r + 1) * x.ζ r * 2 ^ r * (barRatioConst x.A x.m (2 * r + 3) * M) ≤ 1

/-- The properties of the block `n`, for given blocks `f 0, …, f (n - 1)`. -/
structure StepOK (κ : ℕ → Bool) (n : ℕ) (f : ℕ → Step) (x : Step) : Prop where
  inf : κ n = true → x.Inf
  A_η : κ n = true → ∀ j < n, ‖x.A‖ ≤ (f j).η / 2
  A_ζ : κ n = true → ∀ j < n, ∀ b, 1 ≤ b → ‖x.A ^ b‖ ≤ (f j).ζ (4 * (n + 1) ^ 2 * b)
  ζ_anti : Antitone x.ζ
  ζ_pos : ∀ r, 0 < x.ζ r
  η_pos : 0 < x.η
  eta : EtaOK κ (fun k => if k = n then x.A else (f k).A) n x.η

theorem etaOK_congr {κ : ℕ → Bool} {A A' : ℕ → ell2 →L[ℂ] ell2} {n : ℕ} {η : ℝ} (h : ∀ k ≤ n, A k = A' k)
    (hA : EtaOK κ A n η) : EtaOK κ A' n η := by
  obtain ⟨m, r, z, h1, h2, h3, h4, h5⟩ := hA
  exact ⟨m, r, z, h1, h2, h3, fun k hk => h k hk ▸ h4 k hk, h5⟩

theorem exists_step (κ : ℕ → Bool) (n : ℕ) (f : ℕ → Step) (hf : ∀ k < n, StepOK κ k f (f k)) :
    ∃ x, StepOK κ n f x := by
  -- the number `η`, for a given block
  have key : ∀ x : Step, (κ n = true → spectralRadius ℂ x.A = 0) →
      ∃ η : ℝ, 0 < η ∧ EtaOK κ (fun k => if k = n then x.A else (f k).A) n η := fun x hx => by
    obtain ⟨η, h1, -, h2⟩ := exists_eta κ (fun k => if k = n then x.A else (f k).A) n fun k hk hκ => by
      by_cases hkn : k = n
      · subst hkn
        rw [ite_eq_left rfl]
        exact hx hκ
      · rw [ite_eq_right hkn]
        exact ((hf k (lt_of_le_of_ne hk hkn)).inf hκ).sr
    exact ⟨η, h1, h2⟩
  rcases Bool.eq_false_or_eq_true (κ n) with hκ | hκ
  · -- an infinite block
    have hlow : ∀ b : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
        ∀ j < n, r ≤ min ((f j).η / 2) ((f j).ζ (4 * (n + 1) ^ 2 * b)) := fun b =>
      exists_low n _ fun j hj => lt_min (half_pos (hf j hj).η_pos) ((hf j hj).ζ_pos _)
    choose ρ hρ0 _ hρ using hlow
    obtain ⟨B, u, v, β, ⟨hB1, hB2, hB3, -, m, ψ, φ, htv, hdtv⟩, hβ0, hβ1, hBρ⟩ := tv_dual_supply_all ρ hρ0
    obtain ⟨z, hz1, hz2, hz3, hz4⟩ := exists_zeta (φ := φ) hB2 htv hβ0
    have hsr : spectralRadius ℂ ((β : ℂ) • B) = 0 := DistG2.spectralRadius_smul_eq_zero hB3 _
    obtain ⟨η, hη0, hη⟩ := key ⟨B, β, u, v, m, ψ, φ, z, 0⟩ fun _ => hsr
    exact ⟨⟨B, β, u, v, m, ψ, φ, z, η⟩,
      { inf := fun _ => ⟨hB1, hB2, hβ0, hβ1, hsr, htv, hdtv, hz3, hz4⟩
        A_η := fun _ j hj => by
          have h1 := hBρ 1 le_rfl
          rw [pow_one] at h1
          exact h1.trans ((hρ 1 j hj).trans (min_le_left _ _))
        A_ζ := fun _ j hj b hb => (hBρ b hb).trans ((hρ b j hj).trans (min_le_right _ _))
        ζ_anti := hz1
        ζ_pos := hz2
        η_pos := hη0
        eta := hη }⟩
  · -- a one-dimensional block
    have hκ' : κ n ≠ true := fun h => Bool.false_ne_true (hκ.symm.trans h)
    obtain ⟨η, hη0, hη⟩ := key ⟨0, 0, 0, 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 1, 0⟩
      fun h => absurd h hκ'
    exact ⟨⟨0, 0, 0, 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 1, η⟩,
      { inf := fun h => absurd h hκ'
        A_η := fun h => absurd h hκ'
        A_ζ := fun h => absurd h hκ'
        ζ_anti := fun _ _ _ => le_rfl
        ζ_pos := fun _ => one_pos
        η_pos := hη0
        eta := hη }⟩

theorem exists_diag (κ : ℕ → Bool) : ∃ f : ℕ → Step, ∀ n, StepOK κ n f (f n) :=
  exists_seq (StepOK κ) (fun n f g x h hx =>
    { inf := hx.inf
      A_η := fun hκ j hj => h j hj ▸ hx.A_η hκ j hj
      A_ζ := fun hκ j hj => h j hj ▸ hx.A_ζ hκ j hj
      ζ_anti := hx.ζ_anti
      ζ_pos := hx.ζ_pos
      η_pos := hx.η_pos
      eta := etaOK_congr (fun k hk => by
        by_cases hkn : k = n
        · rw [ite_eq_left hkn, ite_eq_left hkn]
        · rw [ite_eq_right hkn, ite_eq_right hkn, h k (lt_of_le_of_ne hk hkn)]) hx.eta }) (exists_step κ)

/-! ### All data -/

theorem norm_fB_false {b : Bool} (hb : b = false) (v : ell2) : ‖fB b v‖ ≤ 1 := by
  subst hb
  exact ContinuousLinearMap.norm_id_le

theorem norm_uB_false {b : Bool} (hb : b = false) (u : ell2) : ‖uB b u‖ ≤ 1 := by
  subst hb
  exact (norm_one (α := ℂ)).le

/-- **The data**: for every partial order on `ℕ` and every `κ` such that the one-dimensional blocks have a run block,
there are data with all properties used in the proof. No number of the recursion depends on the couplings. -/
theorem exists_dat (ord : PartialOrder ℕ) (κ : ℕ → Bool)
    (hrun : @RunBlock {q : ℕ // κ q = false} (@Subtype.partialOrder ℕ ord fun q => κ q = false)) :
    ∃ (d : Dat) (t : TV), d.ord = ord ∧ d.κ = κ ∧ d.Good ∧ t.Good d ∧ (∀ n, EtaOK d.κ d.A n (d.η n)) ∧ RunOK d ∧
      ∀ q p, d.ord.lt q p → d.κ q = true ∨ d.κ p = true → d.e q p ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_diag κ
  -- the weights
  have hlow : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ j < k, r ≤ min (f j).η ((f j).ζ (4 * (k + 1))) := fun k =>
    exists_low k _ fun j _ => lt_min (hf j).η_pos ((hf j).ζ_pos _)
  choose r hr0 hr1 hr using hlow
  let w : ℕ → ℝ := fun k => (1 / 4 : ℝ) ^ (k + 1) * r k
  have hw0 : ∀ k, 0 < w k := fun k => mul_pos (by positivity) (hr0 k)
  obtain ⟨W, hW1, hW2, hW3⟩ := hrun (fun q => w q.1 ^ 2) fun q => pow_pos (hw0 _) 2
  let c : ℕ → ℕ → ℝ := fun q p => w q * w p / ((1 + ‖fB (κ p) (f p).v‖) * (1 + ‖uB (κ q) (f q).u‖))
  have hc0 : ∀ q p, 0 < (1 + ‖fB (κ p) (f p).v‖) * (1 + ‖uB (κ q) (f q).u‖) := fun q p => by positivity
  let e : ℕ → ℕ → ℂ := fun q p =>
    if h : κ q = false ∧ κ p = false then W (chainVec ⟨p, h.2⟩) ⟨q, h.1⟩ else (c q p : ℂ)
  have he : ∀ q p, ‖e q p‖ * (‖fB (κ p) (f p).v‖ * ‖uB (κ q) (f q).u‖) ≤ w q * w p := fun q p => by
    have hww : 0 ≤ w q * w p := (mul_pos (hw0 q) (hw0 p)).le
    by_cases h : κ q = false ∧ κ p = false
    · have h1 : ‖e q p‖ ≤ w q * w p := by
        dsimp only [e]
        rw [dite_eq_left h]
        refine (hW2 _ _).trans (le_of_eq ?_)
        rw [← mul_pow, Real.sqrt_sq hww]
      refine (mul_le_mul h1 (mul_le_mul (norm_fB_false h.2 _) (norm_uB_false h.1 _) (norm_nonneg _) zero_le_one)
        (by positivity) hww).trans (le_of_eq ?_)
      rw [mul_one, mul_one]
    · have h1 : ‖e q p‖ = c q p := by
        dsimp only [e]
        rw [dite_eq_right h, Complex.norm_real]
        exact Real.norm_of_nonneg (div_nonneg hww (hc0 q p).le)
      rw [h1]
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (hc0 q p)]
      refine mul_le_mul_of_nonneg_left ?_ hww
      have h2 := norm_nonneg (fB (κ p) (f p).v)
      have h3 := norm_nonneg (uB (κ q) (f q).u)
      nlinarith
  let d : Dat := ⟨ord, κ, fun k => (f k).A, fun k => (f k).u, fun k => (f k).v, e, fun k => (f k).ζ,
    fun k => (f k).η, w⟩
  let t : TV := ⟨fun k => (f k).B, fun k => (f k).β, fun k => (f k).m, fun k => (f k).ψ, fun k => (f k).φ⟩
  refine ⟨d, t, rfl, rfl, ?_, ?_, fun n => ?_, ?_, ?_⟩
  · exact
      { A_le := fun k hκ => by
          have h := (hf k).inf hκ
          change ‖((f k).β : ℂ) • (f k).B‖ ≤ 1
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.β_pos.le]
          exact (mul_le_mul h.β_le h.B_le (norm_nonneg _) zero_le_one).trans (one_mul _).le
        A_η := fun k hκ j hj => (hf k).A_η hκ j hj
        A_ζ := fun k hκ j hj _ b hb => (hf k).A_ζ hκ j hj b hb
        ζ_anti := fun j _ => (hf j).ζ_anti
        ζ_nonneg := fun j s => ((hf j).ζ_pos s).le
        η_nonneg := fun j => (hf j).η_pos.le
        w_nonneg := fun k => (hw0 k).le
        w_le := fun k => mul_le_of_le_one_right (by positivity) (hr1 k)
        w_η := fun k j hj => mul_le_mul_of_nonneg_left ((hr k j hj).trans (min_le_left _ _)) (by positivity)
        w_ζ := fun k j hj _ => mul_le_mul_of_nonneg_left ((hr k j hj).trans (min_le_right _ _)) (by positivity)
        coup_le := fun q p _ => by
          change ‖e q p • (fB (κ p) (f p).v).smulRight (uB (κ q) (f q).u)‖ ≤ w q * w p
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
          exact he q p }
  · exact
      { trans := fun i hi => ((hf i).inf hi).trans
        B_le := fun i hi => ((hf i).inf hi).B_le
        β_pos := fun i hi => ((hf i).inf hi).β_pos
        β_le := fun i hi => ((hf i).inf hi).β_le
        A_eq := fun _ _ => rfl
        tv := fun i hi => ((hf i).inf hi).tv
        dtv := fun i hi => ((hf i).inf hi).dtv
        u_ne := fun i hi => CountPath.u_ne_zero_of_tvProps ((hf i).inf hi).tv
        v_ne := fun i hi h => ((hf i).inf hi).dtv.1 ⟨0, by
          rw [map_zero]
          exact h.symm⟩
        ζ_pow := fun i hi => ((hf i).inf hi).ζ_pow
        ζ_C := fun i hi => ((hf i).inf hi).ζ_C }
  · exact etaOK_congr (fun k _ => by
      by_cases hk : k = n
      · rw [ite_eq_left hk, hk]
      · rw [ite_eq_right hk]) (hf n).eta
  · refine ⟨W, fun p q _ => ?_, fun p q h => hW1 p q h, ?_⟩
    · change _ = e q.1 p.1
      dsimp only [e]
      rw [dite_eq_left ⟨q.2, p.2⟩]
      rfl
    · rw [hW3]
      exact Set.ext fun M => exists_congr fun D => and_congr
        ⟨fun h a b hb hab => h hab hb, fun h a b hab hb => h b a hb hab⟩ Iff.rfl
  · intro q p _ h
    change e q p ≠ 0
    dsimp only [e]
    rw [dite_eq_right fun h1 => by
      rcases h with h | h
      · exact Bool.false_ne_true (h1.1.symm.trans h)
      · exact Bool.false_ne_true (h1.2.symm.trans h)]
    exact Complex.ofReal_ne_zero.2 (div_pos (mul_pos (hw0 q) (hw0 p)) (hc0 q p)).ne'

end ISP.AllC
