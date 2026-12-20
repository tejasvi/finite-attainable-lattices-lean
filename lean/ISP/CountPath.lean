import ISP.CountPathBounds

/-!
# Lemma 10.2 (`ISP.count_path`): path expansion and block bounds on `CountSp d.κ`

For a convex set `V ⊆ ℕ`, compressed operator `T' = P_V T P_V`, infinite block `i ∈ V`, and
`x ∈ H_V`:
* `(T'^m x)_i = A_i^m x_i + ∑_{s=1}^m γ_s(x) A_i^{m-s} u_i` with `γ_s(x)` independent of `m` and
  `‖γ_s(x)‖ ≤ (2 / ‖u_i‖) · (s + 1)^s · ζ^{(i)}_s · ‖x‖`;
* for `j > i` and `m ≥ 2`, `‖(T'^m x)_j‖ ≤ 2 · (m + 1)^{m+1} · ζ^{(i)}_m · 2^{-j} · ‖x‖`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountPath

section MainProof

variable (d : CountData) (V : Set ℕ)

/-- Grouped `s`-step paths from `k₀` entering `i` on their last step (head `(i, 0)`, length `≥ 2`). -/
noncomputable def enterPaths (k₀ i s : ℕ) : Finset (List (ℕ × ℕ)) := by
  classical
  exact (gpaths d V k₀ s).filter (fun p => p.head? = some (i, 0) ∧ 2 ≤ p.length)

/-- Scalar functional extracted from a path whose last step is a cover step into `i`. -/
noncomputable def enterScalar (i : ℕ) : List (ℕ × ℕ) → (CountSp d.κ →L[ℂ] ℂ)
  | _ :: (q, eq) :: rest =>
      coupScalar (d.κ q) (d.w i q : ℂ) (d.v i q) ∘L lpProj d.κ q ∘L pathOp d ((q, eq) :: rest)
  | _ => 0

lemma blockAsEll2_pathOp_eq_enterScalar {i q eq e : ℕ} (hi : d.κ i = true)
    (rest : List (ℕ × ℕ)) (x : CountSp d.κ) :
    blockAsEll2 (d.κ i) (pathOp d ((i, e) :: (q, eq) :: rest) x i) =
      enterScalar d i ((i, 0) :: (q, eq) :: rest) x • (((d.β i : ℂ) • d.B i) ^ e) (d.u i) := by
  have h1 : pathOp d ((i, e) :: (q, eq) :: rest) x i =
      (d.diag i ^ e) (d.coup i q (pathOp d ((q, eq) :: rest) x q)) := by
    simp [pathOp, CountOp.lpIncl_apply_self]
  rw [h1, CountData.diag, blockAsEll2_diagOp_pow (d.κ i) hi, CountData.coup,
    blockAsEll2_coupOp_true (d.κ i) (d.κ q) hi, map_smul]
  rfl

lemma norm_enterScalar_mul_u {i q eq : ℕ} (hi : d.κ i = true)
    (rest : List (ℕ × ℕ)) (x : CountSp d.κ) :
    ‖enterScalar d i ((i, 0) :: (q, eq) :: rest) x‖ * ‖d.u i‖ =
      ‖pathOp d ((i, 0) :: (q, eq) :: rest) x‖ := by
  have h1 : pathOp d ((i, 0) :: (q, eq) :: rest) x =
      lpIncl d.κ i (d.coup i q (pathOp d ((q, eq) :: rest) x q)) := by
    simp [pathOp, pow_zero]
  rw [h1, CountOp.norm_lpIncl, CountData.coup]
  exact norm_coupScalar_mul (d.κ i) (d.κ q) hi (d.w i q : ℂ) (d.u i) (d.v i q) _

lemma norm_enterScalar_le (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {i k₀ s : ℕ} (hi : d.κ i = true) (hk₀ : k₀ ∈ V) (hs : 1 ≤ s)
    {p : List (ℕ × ℕ)} (hp : p ∈ enterPaths d V k₀ i s) (v₀ : BlockSp (d.κ k₀)) :
    ‖enterScalar d i p (lpIncl d.κ k₀ v₀)‖ ≤
      ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s * ‖v₀‖ / ‖d.u i‖ := by
  classical
  have hpg : p ∈ gpaths d V k₀ s := (Finset.mem_filter.mp hp).1
  have hcond := (Finset.mem_filter.mp hp).2
  have hv := validPath_of_mem_gpaths d V k₀ hk₀ s hpg
  have hpw := validPath_pairwise_lt d V hd hv
  have hu_pos : 0 < ‖d.u i‖ :=
    norm_pos_iff.mpr (u_ne_zero_of_tvProps (CountOp.good_inf d hd i hi).2.2.2.2.1)
  cases p with
  | nil => exact (hv.ne_nil rfl).elim
  | cons a t =>
    cases t with
    | nil => simp at hcond
    | cons b r =>
      rcases b with ⟨q, eq⟩
      have ha : a = (i, 0) := Option.some.inj hcond.1
      subst ha
      rw [le_div_iff₀ hu_pos, norm_enterScalar_mul_u d hi r]
      have hgt : ∀ x ∈ (i, 0) :: (q, eq) :: r, 1 ≤ x.2 → i < x.1 := by
        intro x hx hxe
        rcases List.mem_cons.mp hx with rfl | hxt
        · omega
        · rw [List.map_cons, List.pairwise_cons] at hpw
          exact hpw.1 x.1 (List.mem_map.mpr ⟨x, hxt, rfl⟩)
      have hop := norm_pathOp_le_inv_four_pow_mul_zeta d hB hd hi hs hv hcond.2 le_rfl hgt
      calc ‖pathOp d ((i, 0) :: (q, eq) :: r) (lpIncl d.κ k₀ v₀)‖
          ≤ ‖pathOp d ((i, 0) :: (q, eq) :: r)‖ * ‖lpIncl d.κ k₀ v₀‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖pathOp d ((i, 0) :: (q, eq) :: r)‖ * ‖v₀‖ := by rw [CountOp.norm_lpIncl]
        _ ≤ (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s) * ‖v₀‖ :=
            mul_le_mul_of_nonneg_right hop (norm_nonneg _)

/-- Contribution of starting block `k₀` to the `s`-th scalar coefficient `γ_s(x)`. -/
noncomputable def γBlock (i k₀ s : ℕ) (x : CountSp d.κ) : ℂ := by
  classical
  exact if k₀ ∈ V ∧ i < k₀ then
    ∑ p ∈ enterPaths d V k₀ i s, enterScalar d i p (lpIncl d.κ k₀ (x k₀))
  else 0

/-- Total `s`-th scalar coefficient `γ_s(x) = ∑'_{k₀} γBlock d V i k₀ s x`. -/
noncomputable def γTotal (i s : ℕ) (x : CountSp d.κ) : ℂ :=
  ∑' k₀ : ℕ, γBlock d V i k₀ s x

lemma norm_γBlock_le (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {i k₀ s : ℕ} (hi : d.κ i = true) (hs : 1 ≤ s) (x : CountSp d.κ) :
    ‖γBlock d V i k₀ s x‖ ≤
      ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) * ((2 : ℝ)⁻¹) ^ k₀ := by
  classical
  have hζpos : 0 < d.ζ i s := (hd.2.2.2.2.2.2.2.2.2 i hi).2.1 s
  unfold γBlock
  by_cases hcond : k₀ ∈ V ∧ i < k₀
  · rw [ite_eq_left hcond]
    have hcard : ((enterPaths d V k₀ i s).card : ℝ) ≤ (2 : ℝ) ^ k₀ * ((s : ℝ) + 1) ^ s := by
      have hc : (enterPaths d V k₀ i s).card ≤ 2 ^ k₀ * (s + 1) ^ s := by
        unfold enterPaths
        refine card_gpaths_le d V hd k₀ s hcond.1 _ fun p hp hP => ?_
        have hhd := hP.1
        rw [List.head?_eq_some_head (validPath_of_mem_gpaths d V k₀ hcond.1 s hp).ne_nil] at hhd
        exact congrArg Prod.snd (Option.some.inj hhd)
      exact_mod_cast hc
    have hpow : (2 : ℝ) ^ k₀ * ((4 : ℝ)⁻¹) ^ k₀ = ((2 : ℝ)⁻¹) ^ k₀ := by
      rw [← mul_pow]; norm_num
    calc ‖∑ p ∈ enterPaths d V k₀ i s, enterScalar d i p (lpIncl d.κ k₀ (x k₀))‖
        ≤ ∑ p ∈ enterPaths d V k₀ i s, ‖enterScalar d i p (lpIncl d.κ k₀ (x k₀))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _p ∈ enterPaths d V k₀ i s,
            (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s * ‖x‖ / ‖d.u i‖) := by
          refine Finset.sum_le_sum fun p hp => ?_
          refine (norm_enterScalar_le d V hB hd hi hcond.1 hs hp (x k₀)).trans ?_
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (CountOp.norm_coord_le d.κ x k₀) (by positivity))
            (norm_nonneg _)
      _ = ((enterPaths d V k₀ i s).card : ℝ) * (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s * ‖x‖ / ‖d.u i‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ k₀ * ((s : ℝ) + 1) ^ s) * (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i s * ‖x‖ / ‖d.u i‖) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) *
            ((2 : ℝ) ^ k₀ * ((4 : ℝ)⁻¹) ^ k₀) := by ring
      _ = ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) * ((2 : ℝ)⁻¹) ^ k₀ := by rw [hpow]
  · rw [ite_eq_right hcond, norm_zero]
    positivity

lemma summable_γBlock (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {i s : ℕ} (hi : d.κ i = true) (hs : 1 ≤ s) (x : CountSp d.κ) :
    Summable (fun k₀ : ℕ => γBlock d V i k₀ s x) :=
  Summable.of_norm_bounded (summable_inv_two_pow.mul_left _)
    fun _ => norm_γBlock_le d V hB hd hi hs x

lemma norm_γTotal_le (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {i s : ℕ} (hi : d.κ i = true) (hs : 1 ≤ s) (x : CountSp d.κ) :
    ‖γTotal d V i s x‖ ≤ (2 / ‖d.u i‖) * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖ := by
  have hsum : Summable (fun k₀ : ℕ =>
      ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) * ((2 : ℝ)⁻¹) ^ k₀) :=
    summable_inv_two_pow.mul_left _
  have hle : ‖γTotal d V i s x‖ ≤
      ∑' k₀ : ℕ, ((1 / ‖d.u i‖) * ((s : ℝ) + 1) ^ s * d.ζ i s * ‖x‖) * ((2 : ℝ)⁻¹) ^ k₀ :=
    norm_tsum_le_tsum_norm (summable_γBlock d V hB hd hi hs x).norm |>.trans
      (Summable.tsum_le_tsum (fun k₀ => norm_γBlock_le d V hB hd hi hs x)
        (summable_γBlock d V hB hd hi hs x).norm hsum)
  rw [tsum_mul_left, tsum_inv_two_pow] at hle
  exact hle.trans_eq (by ring)

/-! ### Single-block formulas for coordinate `i` and coordinates `j > i` -/

/-- Coordinate `q` of `pathOp d p x` vanishes unless the head vertex of `p` equals `q`. -/
lemma pathOp_coord_eq_zero_of_head_ne {k₀ m q : ℕ} {p : List (ℕ × ℕ)}
    (hv : ValidPath d V k₀ m p) (hhead : (p.head hv.ne_nil).1 ≠ q) (x : CountSp d.κ) :
    pathOp d p x q = 0 := by
  cases hp : p with
  | nil => exact (hv.ne_nil hp).elim
  | cons a t =>
    rcases a with ⟨r, e⟩
    subst hp
    exact pathOp_apply_coord_ne d x (Ne.symm hhead)

/-- Every path in `gpaths d V k₀ m` has head vertex `≤ k₀`, with equality iff `p = [(k₀, m)]`. -/
lemma validPath_head_le_and_eq_iff (hd : d.Good) {k₀ m : ℕ} {p : List (ℕ × ℕ)}
    (hv : ValidPath d V k₀ m p) :
    (p.head hv.ne_nil).1 ≤ k₀ ∧ ((p.head hv.ne_nil).1 = k₀ ↔ p = [(k₀, m)]) := by
  have hpw := validPath_pairwise_lt d V hd hv
  have hlen := strictMono_list_head_add_len_le
    (l := p.map Prod.fst) (by simp [hv.ne_nil]) hpw
  have hhd : (p.map Prod.fst).head (by simp [hv.ne_nil]) = (p.head hv.ne_nil).1 :=
    List.head_map (by simp [hv.ne_nil])
  have hgl : (p.map Prod.fst).getLast (by simp [hv.ne_nil]) = k₀ := by
    rw [List.getLast_map, hv.last_eq]
  rw [hhd, hgl, List.length_map] at hlen
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hlen1 : p.length = 1 := by
      have hpos : 1 ≤ p.length := List.length_pos_of_ne_nil hv.ne_nil
      omega
    cases p with
    | nil => exact (hv.ne_nil rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        rcases a with ⟨r, e⟩
        have hr : r = k₀ := heq
        have he : e = m := by have := hv.step_sum; simp at this; exact this
        rw [hr, he]
      | cons _ _ => simp at hlen1
  · intro hp
    subst hp; rfl

lemma single_mem_gpaths (k₀ m : ℕ) : [(k₀, m)] ∈ gpaths d V k₀ m := by
  have h := (cons_mem_gpaths_add d V k₀ k₀ [] 0 m).mpr (by simp [gpaths])
  simpa using h

lemma compressed_pow_lpIncl_coord_self (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {k₀ : ℕ} (hk₀ : k₀ ∈ V) (v₀ : BlockSp (d.κ k₀)) (m : ℕ) :
    ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) (lpIncl d.κ k₀ v₀) k₀ =
      (d.diag k₀ ^ m) v₀ := by
  rw [compressed_pow_lpIncl_eq_sum d V hB hd hk₀ v₀ m, CountOp.lp_sum_apply]
  rw [Finset.sum_eq_single [(k₀, m)]]
  · simp [pathOp, CountOp.lpIncl_apply_self]
  · intro p hp hne
    have hv := validPath_of_mem_gpaths d V k₀ hk₀ m hp
    have hhd : (p.head hv.ne_nil).1 ≠ k₀ := fun h =>
      hne ((validPath_head_le_and_eq_iff d V hd hv).2.mp h)
    exact pathOp_coord_eq_zero_of_head_ne d V hv hhd _
  · intro hnm
    exact (hnm (single_mem_gpaths d V k₀ m)).elim

lemma compressed_pow_lpIncl_coord_gt (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {k₀ q : ℕ} (hk₀ : k₀ ∈ V) (hlt : k₀ < q) (v₀ : BlockSp (d.κ k₀)) (m : ℕ) :
    ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) (lpIncl d.κ k₀ v₀) q = 0 := by
  rw [compressed_pow_lpIncl_eq_sum d V hB hd hk₀ v₀ m, CountOp.lp_sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hv := validPath_of_mem_gpaths d V k₀ hk₀ m hp
  have hle := (validPath_head_le_and_eq_iff d V hd hv).1
  exact pathOp_coord_eq_zero_of_head_ne d V hv (by omega) _

lemma compressed_pow_lpIncl_notMem_zero (hB : ∀ j, ‖d.diag j‖ ≤ 1)
    {k₀ : ℕ} (hk₀ : k₀ ∉ V) (v₀ : BlockSp (d.κ k₀)) {m : ℕ} (hm : 1 ≤ m) :
    ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) (lpIncl d.κ k₀ v₀) = 0 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    change ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ k)
      ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) (lpIncl d.κ k₀ v₀)) = 0
    rw [compressed_op_lpIncl_notMem d V hB hk₀ v₀, map_zero]

/-- Single-block expansion at coordinate `i` when `k₀ ∈ V` and `i < k₀`. -/
lemma blockAsEll2_pow_lpIncl_of_gt (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {i k₀ : ℕ} (hi : d.κ i = true) (hk₀ : k₀ ∈ V) (hlt : i < k₀)
    (x : CountSp d.κ) (m : ℕ) :
    blockAsEll2 (d.κ i) (((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m)
      (lpIncl d.κ k₀ (x k₀)) i) =
      ∑ s ∈ Finset.Icc 1 m,
        γBlock d V i k₀ s x • (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) := by
  classical
  rw [compressed_pow_lpIncl_eq_sum d V hB hd hk₀ (x k₀) m, CountOp.lp_sum_apply,
    ← blockAsEll2CLM_apply, map_sum]
  let F : Finset (List (ℕ × ℕ)) :=
    (gpaths d V k₀ m).filter (fun p => p.head?.map Prod.fst = some i)
  have hfilter :
      ∑ p ∈ gpaths d V k₀ m, blockAsEll2CLM (d.κ i) (pathOp d p (lpIncl d.κ k₀ (x k₀)) i) =
      ∑ p ∈ F, blockAsEll2CLM (d.κ i) (pathOp d p (lpIncl d.κ k₀ (x k₀)) i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnotF => ?_
    have hv := validPath_of_mem_gpaths d V k₀ hk₀ m hp
    have hne : (p.head hv.ne_nil).1 ≠ i := by
      intro heq
      apply hnotF
      refine Finset.mem_filter.mpr ⟨hp, ?_⟩
      rw [List.head?_eq_some_head hv.ne_nil]
      simp [heq]
    rw [pathOp_coord_eq_zero_of_head_ne d V hv hne, map_zero]
  rw [hfilter]
  have hrhs :
      ∑ s ∈ Finset.Icc 1 m,
        γBlock d V i k₀ s x • (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) =
      ∑ sp ∈ (Finset.Icc 1 m).sigma (fun s => enterPaths d V k₀ i s),
        enterScalar d i sp.2 (lpIncl d.κ k₀ (x k₀)) •
          (((d.β i : ℂ) • d.B i) ^ (m - sp.1)) (d.u i) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold γBlock
    rw [ite_eq_left ⟨hk₀, hlt⟩, Finset.sum_smul]
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun sp _ => (i, m - sp.1) :: sp.2.tail) ?_ ?_ ?_ ?_
  · rintro ⟨s, p'⟩ hsp
    rw [Finset.mem_sigma] at hsp
    have hs := Finset.mem_Icc.mp hsp.1
    have hp'g : p' ∈ gpaths d V k₀ s := (Finset.mem_filter.mp hsp.2).1
    have hp'hd : p'.head? = some (i, 0) := (Finset.mem_filter.mp hsp.2).2.1
    have hp'_eq : p' = (i, 0) :: p'.tail := by
      cases p' with
      | nil => simp at hp'hd
      | cons a t =>
        have ha : a = (i, 0) := Option.some.inj hp'hd
        simp [ha]
    rw [hp'_eq] at hp'g
    have hmem : (i, m - s) :: p'.tail ∈ gpaths d V k₀ (s + (m - s)) :=
      (cons_mem_gpaths_add d V k₀ i p'.tail s (m - s)).mpr hp'g
    rw [Nat.add_sub_of_le hs.2] at hmem
    exact Finset.mem_filter.mpr ⟨hmem, rfl⟩
  · rintro ⟨s₁, p₁⟩ hsp₁ ⟨s₂, p₂⟩ hsp₂ heq
    rw [Finset.mem_sigma] at hsp₁ hsp₂
    have hs₁ := Finset.mem_Icc.mp hsp₁.1
    have hs₂ := Finset.mem_Icc.mp hsp₂.1
    have hp₁hd : p₁.head? = some (i, 0) := (Finset.mem_filter.mp hsp₁.2).2.1
    have hp₂hd : p₂.head? = some (i, 0) := (Finset.mem_filter.mp hsp₂.2).2.1
    injection heq with hhd htl
    injection hhd with _ hsub
    dsimp only at hs₁ hs₂ hsub
    have hs_eq : s₁ = s₂ := by omega
    have hp_eq : p₁ = p₂ := by
      cases p₁ with
      | nil => simp at hp₁hd
      | cons a₁ t₁ =>
        cases p₂ with
        | nil => simp at hp₂hd
        | cons a₂ t₂ =>
          have h1 : a₁ = (i, 0) := Option.some.inj hp₁hd
          have h2 : a₂ = (i, 0) := Option.some.inj hp₂hd
          simp only [List.tail_cons] at htl
          rw [h1, h2, htl]
    exact Sigma.ext hs_eq (heq_of_eq hp_eq)
  · intro p hpF
    have hpg : p ∈ gpaths d V k₀ m := (Finset.mem_filter.mp hpF).1
    have hphd : p.head?.map Prod.fst = some i := (Finset.mem_filter.mp hpF).2
    have hv := validPath_of_mem_gpaths d V k₀ hk₀ m hpg
    cases hp_eq : p with
    | nil => exact (hv.ne_nil hp_eq).elim
    | cons a t =>
      rcases a with ⟨r, e⟩
      rw [hp_eq] at hpg hphd hv
      have hr : r = i := Option.some.inj hphd
      rw [hr] at hpg hv
      have ht_ne : t ≠ [] := by
        intro ht0
        subst ht0
        have hlast := hv.last_eq
        simp at hlast
        omega
      have hsum := hv.step_sum
      have htlen : 1 ≤ t.length := List.length_pos_of_ne_nil ht_ne
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at hsum
      let s := m - e
      have hsIcc : s ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m e⟩
      have hse : s + e = m := by omega
      have hms : m - s = e := by omega
      have hp'g : (i, 0) :: t ∈ gpaths d V k₀ s :=
        (cons_mem_gpaths_add d V k₀ i t s e).mp (hse.symm ▸ hpg)
      have hp'mem : (i, 0) :: t ∈ enterPaths d V k₀ i s :=
        Finset.mem_filter.mpr ⟨hp'g, rfl, by simp; omega⟩
      refine ⟨⟨s, (i, 0) :: t⟩, Finset.mem_sigma.mpr ⟨hsIcc, hp'mem⟩, ?_⟩
      simp [hms, hr]
  · rintro ⟨s, p'⟩ hsp
    rw [Finset.mem_sigma] at hsp
    have hp'hd : p'.head? = some (i, 0) := (Finset.mem_filter.mp hsp.2).2.1
    have hp'len : 2 ≤ p'.length := (Finset.mem_filter.mp hsp.2).2.2
    cases p' with
    | nil => simp at hp'hd
    | cons a t =>
      cases t with
      | nil => simp at hp'len
      | cons b r =>
        rcases b with ⟨q, eq⟩
        have ha : a = (i, 0) := Option.some.inj hp'hd
        subst ha
        rw [blockAsEll2CLM_apply]
        exact (blockAsEll2_pathOp_eq_enterScalar d hi r _).symm

/-- Single-block norm bound at coordinate `j > i` for `m ≥ 2`. -/
lemma norm_pow_lpIncl_coord_high (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {i j k₀ m : ℕ} (hi : d.κ i = true) (hij : i < j) (hm : 2 ≤ m) (x : CountSp d.κ) :
    ‖((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) (lpIncl d.κ k₀ (x k₀)) j‖ ≤
      ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ * (if j ≤ k₀ then ((2 : ℝ)⁻¹) ^ k₀ else 0) := by
  have hζpos : 0 < d.ζ i m := (hd.2.2.2.2.2.2.2.2.2 i hi).2.1 m
  have hanti : Antitone (d.ζ i) := (hd.2.2.2.2.2.2.2.2.2 i hi).1
  by_cases hk₀V : k₀ ∈ V
  · by_cases hlt : k₀ < j
    · rw [compressed_pow_lpIncl_coord_gt d V hB hd hk₀V hlt (x k₀) m, norm_zero]
      have hnot : ¬ j ≤ k₀ := by omega
      simp [hnot]
    · by_cases heq : k₀ = j
      · subst heq
        rw [compressed_pow_lpIncl_coord_self d V hB hd hk₀V (x k₀) m, ite_eq_left le_rfl]
        have hdiag : ‖d.diag k₀ ^ m‖ ≤ ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m := by
          by_cases hκ : d.κ k₀ = true
          · rw [CountData.diag, norm_diagOp_pow_of_true _ hκ]
            have hm1 : 1 ≤ m - 1 := by omega
            have hsplit : ((d.β k₀ : ℂ) • d.B k₀) ^ m =
                ((d.β k₀ : ℂ) • d.B k₀) ^ 1 * ((d.β k₀ : ℂ) • d.B k₀) ^ (m - 1) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hsplit]
            have h1 := (CountOp.good_diag_decay d hd k₀ hκ 1 le_rfl).1
            rw [mul_one] at h1
            have h2 := (CountOp.good_diag_decay d hd k₀ hκ (m - 1) hm1).2 i hij hi
            have harg : m ≤ 4 * (k₀ - i) ^ 2 * (m - 1) := by
              have hsq : 1 ≤ (k₀ - i) ^ 2 := by
                have hdiff : 1 ≤ k₀ - i := by omega
                nlinarith
              have hm4 : m ≤ 4 * (m - 1) := by omega
              have hmul : 4 * (m - 1) ≤ 4 * (k₀ - i) ^ 2 * (m - 1) :=
                Nat.mul_le_mul_right (m - 1) (by nlinarith)
              exact le_trans hm4 hmul
            calc ‖((d.β k₀ : ℂ) • d.B k₀) ^ 1 * ((d.β k₀ : ℂ) • d.B k₀) ^ (m - 1)‖
                ≤ ‖((d.β k₀ : ℂ) • d.B k₀) ^ 1‖ * ‖((d.β k₀ : ℂ) • d.B k₀) ^ (m - 1)‖ :=
                  norm_mul_le _ _
              _ ≤ ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i (4 * (k₀ - i) ^ 2 * (m - 1)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ ≤ ((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m :=
                  mul_le_mul_of_nonneg_left (hanti harg) (by positivity)
          · have hκf : d.κ k₀ = false := Bool.eq_false_iff.mpr hκ
            rw [CountData.diag, diagOp_pow_of_false _ hκf _ (by omega), norm_zero]
            positivity
        have h42 : ((4 : ℝ)⁻¹) ^ k₀ ≤ ((2 : ℝ)⁻¹) ^ k₀ :=
          pow_le_pow_left₀ (by positivity) (by norm_num) k₀
        have hm_ge1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (m + 1) :=
          one_le_pow₀ (by linarith)
        calc ‖(d.diag k₀ ^ m) (x k₀)‖
            ≤ ‖d.diag k₀ ^ m‖ * ‖x k₀‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m) * ‖x‖ :=
              mul_le_mul hdiag (CountOp.norm_coord_le d.κ x k₀) (norm_nonneg _) (by positivity)
          _ = 1 * d.ζ i m * ‖x‖ * ((4 : ℝ)⁻¹) ^ k₀ := by ring
          _ ≤ ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ * ((2 : ℝ)⁻¹) ^ k₀ := by
              have hA : 1 * d.ζ i m * ‖x‖ ≤ ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hm_ge1 hζpos.le) (norm_nonneg _)
              exact mul_le_mul hA h42 (by positivity) (by positivity)
      · have hjlt : j < k₀ := by omega
        rw [ite_eq_left hjlt.le, compressed_pow_lpIncl_eq_sum d V hB hd hk₀V (x k₀) m,
          CountOp.lp_sum_apply]
        have hcard : ((gpaths d V k₀ m).card : ℝ) ≤ (2 : ℝ) ^ k₀ * ((m : ℝ) + 1) ^ (m + 1) := by
          exact_mod_cast card_gpaths_all_le d V hd k₀ m hk₀V
        have hpow : (2 : ℝ) ^ k₀ * ((4 : ℝ)⁻¹) ^ k₀ = ((2 : ℝ)⁻¹) ^ k₀ := by
          rw [← mul_pow]; norm_num
        calc ‖∑ p ∈ gpaths d V k₀ m, pathOp d p (lpIncl d.κ k₀ (x k₀)) j‖
            ≤ ∑ p ∈ gpaths d V k₀ m, ‖pathOp d p (lpIncl d.κ k₀ (x k₀)) j‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ gpaths d V k₀ m, (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m * ‖x‖) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hv := validPath_of_mem_gpaths d V k₀ hk₀V m hp
              by_cases hhd : (p.head hv.ne_nil).1 = j
              · cases hp_eq : p with
                | nil => exact (hv.ne_nil hp_eq).elim
                | cons a t =>
                  subst hp_eq
                  have hpw := validPath_pairwise_lt d V hd hv
                  have h2 : 2 ≤ (a :: t).length := by
                    cases t with
                    | nil =>
                      have hlast := hv.last_eq
                      simp only [List.getLast_singleton] at hlast
                      simp only [List.head_cons] at hhd; omega
                    | cons _ _ => simp
                  have hgt : ∀ y ∈ a :: t, 1 ≤ y.2 → i < y.1 := by
                    intro y hy _
                    rcases List.mem_cons.mp hy with rfl | hyt
                    · simp only [List.head_cons] at hhd; omega
                    · rw [List.map_cons, List.pairwise_cons] at hpw
                      have hlt' := hpw.1 y.1 (List.mem_map.mpr ⟨y, hyt, rfl⟩)
                      simp only [List.head_cons] at hhd; omega
                  have hop := norm_pathOp_le_inv_four_pow_mul_zeta d hB hd hi (by omega) hv h2
                    (by omega) hgt
                  calc ‖pathOp d (a :: t) (lpIncl d.κ k₀ (x k₀)) j‖
                      ≤ ‖pathOp d (a :: t) (lpIncl d.κ k₀ (x k₀))‖ := CountOp.norm_coord_le d.κ _ j
                    _ ≤ ‖pathOp d (a :: t)‖ * ‖lpIncl d.κ k₀ (x k₀)‖ := ContinuousLinearMap.le_opNorm _ _
                    _ = ‖pathOp d (a :: t)‖ * ‖x k₀‖ := by rw [CountOp.norm_lpIncl]
                    _ ≤ (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m) * ‖x‖ :=
                        mul_le_mul hop (CountOp.norm_coord_le d.κ x k₀) (norm_nonneg _) (by positivity)
              · rw [pathOp_coord_eq_zero_of_head_ne d V hv hhd, norm_zero]
                positivity
          _ = ((gpaths d V k₀ m).card : ℝ) * (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m * ‖x‖) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((2 : ℝ) ^ k₀ * ((m : ℝ) + 1) ^ (m + 1)) * (((4 : ℝ)⁻¹) ^ k₀ * d.ζ i m * ‖x‖) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ * ((2 : ℝ) ^ k₀ * ((4 : ℝ)⁻¹) ^ k₀) := by
              ring
          _ = ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ * ((2 : ℝ)⁻¹) ^ k₀ := by rw [hpow]
  · rw [compressed_pow_lpIncl_notMem_zero d V hB hk₀V (x k₀) (by omega)]
    change ‖(0 : BlockSp (d.κ j))‖ ≤ _
    rw [norm_zero]
    split_ifs <;> positivity

end MainProof

end CountPath

/-- **Lemma 10.2** (version 3, `lem:path`): path expansion at an infinite block `i ∈ V` and norm
decay on all higher-index blocks `j > i`. -/
theorem count_path : stmt_count_path := by
  intro d hB hd V _hV i hiV hi
  set T' : CountSp d.κ →L[ℂ] CountSp d.κ := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  refine ⟨2 / ‖d.u i‖, 2, by positivity, by norm_num, fun x _hx => ?_⟩
  refine ⟨fun s => CountPath.γTotal d V i s x,
    fun s hs => CountPath.norm_γTotal_le d V hB hd hi hs x, fun m hm => ⟨?_, ?_⟩⟩
  · -- Coordinate `i` expansion via `tendsto_sum_lpIncl`
    let f : CountSp d.κ →L[ℂ] ell2 :=
      CountPath.blockAsEll2CLM (d.κ i) ∘L lpProj d.κ i ∘L (T' ^ m)
    have hL : Tendsto (fun N => f (∑ k₀ ∈ Finset.range N, lpIncl d.κ k₀ (x k₀)))
        atTop (𝓝 (f x)) :=
      (f.continuous.tendsto x).comp (CountOp.tendsto_sum_lpIncl d.κ x)
    have hR : Tendsto (fun N =>
        (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
          ∑ s ∈ Finset.Icc 1 m,
            (∑ k₀ ∈ Finset.range N, CountPath.γBlock d V i k₀ s x) •
              (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i))
        atTop (𝓝 ((((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
          ∑ s ∈ Finset.Icc 1 m,
            CountPath.γTotal d V i s x • (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i))) := by
      refine tendsto_const_nhds.add (tendsto_finsetSum _ fun s hs => ?_)
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      exact ((CountPath.summable_γBlock d V hB hd hi hs1 x).hasSum.tendsto_sum_nat).smul_const _
    have hev : ∀ᶠ N in atTop,
        f (∑ k₀ ∈ Finset.range N, lpIncl d.κ k₀ (x k₀)) =
          (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) +
            ∑ s ∈ Finset.Icc 1 m,
              (∑ k₀ ∈ Finset.range N, CountPath.γBlock d V i k₀ s x) •
                (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) := by
      filter_upwards [Filter.eventually_ge_atTop (i + 1)] with N hN
      rw [map_sum]
      have hterm : ∀ k₀ ∈ Finset.range N,
          f (lpIncl d.κ k₀ (x k₀)) =
            (if k₀ = i then (((d.β i : ℂ) • d.B i) ^ m) (blockAsEll2 (d.κ i) (x i)) else 0) +
              ∑ s ∈ Finset.Icc 1 m,
                CountPath.γBlock d V i k₀ s x • (((d.β i : ℂ) • d.B i) ^ (m - s)) (d.u i) := by
        intro k₀ _
        have hf_eq : f (lpIncl d.κ k₀ (x k₀)) =
            blockAsEll2 (d.κ i) ((T' ^ m) (lpIncl d.κ k₀ (x k₀)) i) :=
          CountPath.blockAsEll2CLM_apply (d.κ i) _
        rw [hf_eq]
        by_cases hk₀V : k₀ ∈ V
        · rcases lt_trichotomy k₀ i with hlt | rfl | hgt
          · have hne : k₀ ≠ i := ne_of_lt hlt
            rw [CountPath.compressed_pow_lpIncl_coord_gt d V hB hd hk₀V hlt (x k₀) m,
              show blockAsEll2 (d.κ i) 0 = 0 from by cases d.κ i <;> rfl, ite_eq_right hne, zero_add]
            symm
            refine Finset.sum_eq_zero fun s _ => ?_
            have hnot : ¬ (k₀ ∈ V ∧ i < k₀) := fun h => by omega
            simp [CountPath.γBlock, hnot]
          · rw [CountPath.compressed_pow_lpIncl_coord_self d V hB hd hiV (x k₀) m,
              CountData.diag, CountPath.blockAsEll2_diagOp_pow (d.κ k₀) hi, ite_eq_left rfl]
            symm
            rw [add_eq_left]
            refine Finset.sum_eq_zero fun s _ => ?_
            simp [CountPath.γBlock]
          · have hne : k₀ ≠ i := ne_of_gt hgt
            rw [ite_eq_right hne, zero_add]
            exact CountPath.blockAsEll2_pow_lpIncl_of_gt d V hB hd hi hk₀V hgt x m
        · have hne : k₀ ≠ i := fun h => hk₀V (h ▸ hiV)
          rw [CountPath.compressed_pow_lpIncl_notMem_zero d V hB hk₀V (x k₀) (by omega)]
          change blockAsEll2 (d.κ i) 0 = _
          rw [show blockAsEll2 (d.κ i) 0 = 0 from by cases d.κ i <;> rfl, ite_eq_right hne, zero_add]
          symm
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ (k₀ ∈ V ∧ i < k₀) := fun h => hk₀V h.1
          simp [CountPath.γBlock, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_smul]
    have heq := tendsto_nhds_unique (hL.congr' hev) hR
    simpa only [f, ContinuousLinearMap.comp_apply, CountOp.lpProj_apply,
      CountPath.blockAsEll2CLM_apply] using heq
  · -- Tail bound for `j > i` via `tendsto_sum_lpIncl`
    intro j hij
    let g : CountSp d.κ →L[ℂ] BlockSp (d.κ j) := lpProj d.κ j ∘L (T' ^ m)
    have hlim : Tendsto (fun N => ‖g (∑ k₀ ∈ Finset.range N, lpIncl d.κ k₀ (x k₀))‖)
        atTop (𝓝 ‖g x‖) :=
      ((g.continuous.tendsto x).comp (CountOp.tendsto_sum_lpIncl d.κ x)).norm
    have hsum : Summable (fun k₀ : ℕ =>
        ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ * (if j ≤ k₀ then ((2 : ℝ)⁻¹) ^ k₀ else 0)) := by
      refine Summable.mul_left _ ?_
      exact Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> [exact le_rfl; positivity]) CountPath.summable_inv_two_pow
    have hbound : ∀ N, ‖g (∑ k₀ ∈ Finset.range N, lpIncl d.κ k₀ (x k₀))‖ ≤
        2 * ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ((2 : ℝ)⁻¹) ^ j * ‖x‖ := fun N => by
      have hζpos : 0 < d.ζ i m := (hd.2.2.2.2.2.2.2.2.2 i hi).2.1 m
      rw [map_sum]
      calc ‖∑ k₀ ∈ Finset.range N, g (lpIncl d.κ k₀ (x k₀))‖
          ≤ ∑ k₀ ∈ Finset.range N, ‖g (lpIncl d.κ k₀ (x k₀))‖ := norm_sum_le _ _
        _ ≤ ∑ k₀ ∈ Finset.range N,
              ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ *
                (if j ≤ k₀ then ((2 : ℝ)⁻¹) ^ k₀ else 0) :=
            Finset.sum_le_sum fun k₀ _ =>
              CountPath.norm_pow_lpIncl_coord_high d V hB hd hi hij hm x
        _ ≤ ∑' k₀ : ℕ, ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ *
              (if j ≤ k₀ then ((2 : ℝ)⁻¹) ^ k₀ else 0) :=
            hsum.sum_le_tsum (Finset.range N) fun k₀ _ => by split_ifs <;> positivity
        _ = ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ‖x‖ *
              ∑' k₀ : ℕ, (if j ≤ k₀ then ((2 : ℝ)⁻¹) ^ k₀ else 0) := tsum_mul_left
        _ = 2 * ((m : ℝ) + 1) ^ (m + 1) * d.ζ i m * ((2 : ℝ)⁻¹) ^ j * ‖x‖ := by
            rw [CountPath.tsum_inv_two_pow_ge j]; ring
    exact le_of_tendsto hlim (Eventually.of_forall hbound)

end ISP
