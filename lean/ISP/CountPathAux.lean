import ISP.CountOp

/-!
# Lemma 10.2: grouped descending cover paths and finite block expansion

Helpers for the path-expansion proof of Lemma 10.2 (`ISP.count_path`):
* non-vanishing of `d.u i` from `TVProps`, continuous linear form of `blockAsEll2`, and scalar
  factorization of couplings into infinite blocks;
* strictly increasing list helpers;
* grouped descending cover paths `gpaths d V k₀ m` (lists `(a_L, e_L) :: ⋯ :: (a_0, e_0)` with
  `a_L ⋖ ⋯ ⋖ a_0 = k₀` in `V` and `∑ e_r + L = m`), the corresponding operator `pathOp d p`,
  structural invariants, and the exact finite expansion
  `(T'^m) (lpIncl d.κ k₀ v₀) = ∑ p ∈ gpaths d V k₀ m, pathOp d p (lpIncl d.κ k₀ v₀)`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountPath

/-! ### Block helpers and `u ≠ 0` from `TVProps` -/

/-- `TVProps` implies the distinguished vector `u` is nonzero. -/
lemma u_ne_zero_of_tvProps {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ} {ψ : ℕ → ℕ → ell2}
    (h : TVProps B u m ψ) : u ≠ 0 := by
  intro hu
  have hev : ∀ᶠ n in atTop, 3 ≤ m n ∧ 4 ≤ n :=
    (h.1.eventually_ge_atTop 3).and (Filter.eventually_ge_atTop 4)
  obtain ⟨n, hmn, hn4⟩ := hev.exists
  have hlim := h.2.2.2.2.2 n 1 1 (by omega) le_rfl (by omega) le_rfl (by omega)
    ((4 : ℝ)⁻¹) (by norm_num)
  obtain ⟨k, hk⟩ := hlim.exists
  rw [hu, map_zero, inner_zero_right, ite_eq_left rfl, zero_sub, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _)] at hk
  obtain ⟨_, _, _, _, hpos⟩ := h.2.1
  have hposk : 0 < ‖B ^ m k‖ := (hpos k).1
  have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn4
  have hdiv : (4 : ℝ) / (2 : ℝ) ^ n ≤ 4⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hhalf : (4 : ℝ) / (2 : ℝ) ^ n + 4⁻¹ ≤ 2⁻¹ := by linarith
  have hle : ‖B ^ m k‖ ≤ 2⁻¹ * ‖B ^ m k‖ :=
    hk.trans (mul_le_mul_of_nonneg_right hhalf hposk.le)
  linarith

/-- Continuous linear map version of `blockAsEll2`. -/
noncomputable def blockAsEll2CLM : (b : Bool) → (BlockSp b →L[ℂ] ell2)
  | true => ContinuousLinearMap.id ℂ ell2
  | false => 0

lemma blockAsEll2CLM_apply (b : Bool) (v : BlockSp b) :
    blockAsEll2CLM b v = blockAsEll2 b v := by
  cases b <;> rfl

lemma blockAsEll2_diagOp_pow (b : Bool) (hb : b = true) (A : ell2 →L[ℂ] ell2) (e : ℕ)
    (v : BlockSp b) :
    blockAsEll2 b ((diagOp b A ^ e) v) = (A ^ e) (blockAsEll2 b v) := by
  subst hb; rfl

lemma norm_diagOp_pow_of_true (b : Bool) (hb : b = true) (A : ell2 →L[ℂ] ell2) (e : ℕ) :
    ‖diagOp b A ^ e‖ = ‖A ^ e‖ := by
  subst hb; rfl

lemma diagOp_pow_of_false (b : Bool) (hb : b = false) (A : ell2 →L[ℂ] ell2) {e : ℕ} (he : 1 ≤ e) :
    diagOp b A ^ e = 0 := by
  subst hb
  exact zero_pow (by omega)

/-- Scalar functional extracting the coefficient of `u` in `w • coupOp true b u v`. -/
noncomputable def coupScalar : (b : Bool) → ℂ → ell2 → (BlockSp b →L[ℂ] ℂ)
  | true, w, v => w • innerSL ℂ v
  | false, w, _ => w • ContinuousLinearMap.id ℂ ℂ

lemma blockAsEll2_coupOp_true (a b : Bool) (ha : a = true) (w : ℂ) (u v : ell2)
    (z : BlockSp b) :
    blockAsEll2 a ((w • coupOp a b u v) z) = (coupScalar b w v z) • u := by
  subst ha
  match b, z with
  | true, z =>
    change w • (⟪v, z⟫_ℂ • u) = (w * ⟪v, z⟫_ℂ) • u
    rw [smul_smul]
  | false, (z : ℂ) =>
    change w • (z • u) = (w * z) • u
    rw [smul_smul]

lemma norm_coupScalar_mul (a b : Bool) (ha : a = true) (w : ℂ) (u v : ell2) (z : BlockSp b) :
    ‖coupScalar b w v z‖ * ‖u‖ = ‖(w • coupOp a b u v) z‖ := by
  subst ha
  have h : ((w • coupOp true b u v) z : ell2) = (coupScalar b w v z) • u :=
    blockAsEll2_coupOp_true true b rfl w u v z
  exact (norm_smul (coupScalar b w v z) u).symm.trans (congrArg (norm : ell2 → ℝ) h.symm)

/-! ### Strictly increasing list helpers -/

/-- Two strictly increasing lists of naturals with the same `toFinset` are equal. -/
lemma strictMono_list_eq_of_toFinset_eq : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁.toFinset = l₂.toFinset → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ heq
    cases l₂ with
    | nil => rfl
    | cons b t₂ =>
      have hb : b ∈ ([] : List ℕ).toFinset := by rw [heq]; simp
      simp at hb
  | cons a t₁ ih =>
    intro l₂ h1 h2 heq
    cases l₂ with
    | nil =>
      have ha : a ∈ ([] : List ℕ).toFinset := by rw [← heq]; simp
      simp at ha
    | cons b t₂ =>
      rw [List.pairwise_cons] at h1 h2
      have ha_mem : a ∈ (b :: t₂).toFinset := by rw [← heq]; simp
      have hb_mem : b ∈ (a :: t₁).toFinset := by rw [heq]; simp
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at ha_mem hb_mem
      have hab : a = b := by
        rcases ha_mem with rfl | hat₂
        · rfl
        · rcases hb_mem with rfl | hbt₁
          · rfl
          · exact (lt_asymm (h2.1 a hat₂) (h1.1 b hbt₁)).elim
      subst hab
      have hna1 : a ∉ t₁ := fun ha => lt_irrefl a (h1.1 a ha)
      have hna2 : a ∉ t₂ := fun ha => lt_irrefl a (h2.1 a ha)
      have htail : t₁.toFinset = t₂.toFinset := by
        have h1' : (a :: t₁).toFinset.erase a = t₁.toFinset := by
          rw [List.toFinset_cons, Finset.erase_insert (by simpa using hna1)]
        have h2' : (a :: t₂).toFinset.erase a = t₂.toFinset := by
          rw [List.toFinset_cons, Finset.erase_insert (by simpa using hna2)]
        rw [← h1', ← h2', heq]
      rw [ih h1.2 h2.2 htail]

/-- A strictly increasing list of naturals with head `a` and last element `b` satisfies
`a + (l.length - 1) ≤ b`. -/
lemma strictMono_list_head_add_len_le : ∀ {l : List ℕ} (hl : l ≠ []),
    l.Pairwise (· < ·) → l.head hl + (l.length - 1) ≤ l.getLast hl := by
  intro l
  induction l with
  | nil => intro hl; exact (hl rfl).elim
  | cons a t ih =>
    intro _ hp
    cases t with
    | nil => simp
    | cons b r =>
      rw [List.pairwise_cons] at hp
      have hab : a < b := hp.1 b List.mem_cons_self
      have hrec := ih (List.cons_ne_nil b r) hp.2
      simp only [List.head_cons, List.length_cons, List.getLast_cons (List.cons_ne_nil b r)] at hrec ⊢
      omega

/-! ### Grouped descending cover paths and finite expansion of `T' ^ m` -/

section GroupedPaths

variable (d : CountData) (V : Set ℕ)

/-- One step of the grouped-path expansion (in reverse vertex order, head = current block). -/
noncomputable def stepV : List (ℕ × ℕ) → Finset (List (ℕ × ℕ))
  | [] => ∅
  | (q, e) :: rest => by
      classical
      exact insert ((q, e + 1) :: rest)
        (((Finset.range q).filter (fun r => r ∈ V ∧ @CovBy ℕ d.ord.toLT r q)).image
          (fun r => (r, 0) :: (q, e) :: rest))

lemma stepV_disjoint {p₁ p₂ : List (ℕ × ℕ)} (hne : p₁ ≠ p₂) :
    Disjoint (stepV d V p₁) (stepV d V p₂) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  cases p₁ with
  | nil => simp [stepV] at hx₁
  | cons h₁ t₁ =>
    rcases h₁ with ⟨q₁, e₁⟩
    cases p₂ with
    | nil => simp [stepV] at hx₂
    | cons h₂ t₂ =>
      rcases h₂ with ⟨q₂, e₂⟩
      simp only [stepV, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range] at hx₁ hx₂
      rcases hx₁ with rfl | ⟨r₁, _, rfl⟩
      · rcases hx₂ with h | ⟨r₂, _, h⟩
        · injection h with hhd htl
          injection hhd with hq he
          exact hne (by rw [hq, Nat.succ.inj he, htl])
        · injection h with hhd _
          injection hhd with _ he
          exact Nat.succ_ne_zero e₁ he.symm
      · rcases hx₂ with h | ⟨r₂, _, h⟩
        · injection h with hhd _
          injection hhd with _ he
          exact Nat.succ_ne_zero e₂ he.symm
        · injection h with _ htl
          exact hne htl.symm

/-- Finset of all grouped `m`-step descending cover paths in `V` starting at `k₀`. -/
noncomputable def gpaths (k₀ : ℕ) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[(k₀, 0)]}
  | m + 1 => by
      classical
      exact (gpaths k₀ m).biUnion (stepV d V)

/-- Operator on `CountSp d.κ` associated to a grouped path (head = final block). -/
noncomputable def pathOp : List (ℕ × ℕ) → (CountSp d.κ →L[ℂ] CountSp d.κ)
  | [] => 0
  | [(q, e)] => lpIncl d.κ q ∘L (d.diag q ^ e) ∘L lpProj d.κ q
  | (q, e) :: (p, ep) :: rest =>
      (lpIncl d.κ q ∘L (d.diag q ^ e) ∘L d.coup q p ∘L lpProj d.κ p) ∘L
        pathOp ((p, ep) :: rest)

/-- Product of diagonal-power norms along a grouped path. -/
noncomputable def diagNorms (p : List (ℕ × ℕ)) : ℝ :=
  (p.map (fun x => ‖d.diag x.1 ^ x.2‖)).prod

/-- Product of coupling norms along a grouped path. -/
noncomputable def coupNorms : List (ℕ × ℕ) → ℝ
  | [] => 1
  | [_] => 1
  | (q, _) :: (p, ep) :: rest => ‖d.coup q p‖ * coupNorms ((p, ep) :: rest)

lemma diagNorms_nonneg (p : List (ℕ × ℕ)) : 0 ≤ diagNorms d p := by
  unfold diagNorms
  exact List.prod_nonneg fun r hr => by
    rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
    exact norm_nonneg _

lemma coupNorms_nonneg : ∀ p : List (ℕ × ℕ), 0 ≤ coupNorms d p
  | [] => zero_le_one
  | [_] => zero_le_one
  | (_, _) :: (p, ep) :: rest =>
      mul_nonneg (norm_nonneg _) (coupNorms_nonneg ((p, ep) :: rest))

lemma norm_pathOp_le : ∀ p : List (ℕ × ℕ), ‖pathOp d p‖ ≤ diagNorms d p * coupNorms d p
  | [] => by
      simp [pathOp, diagNorms, coupNorms]
  | [(q, e)] => by
      simp only [pathOp, diagNorms, coupNorms, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      calc ‖lpIncl d.κ q ∘L (d.diag q ^ e) ∘L lpProj d.κ q‖
          ≤ ‖lpIncl d.κ q‖ * ‖(d.diag q ^ e) ∘L lpProj d.κ q‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖lpIncl d.κ q‖ * (‖d.diag q ^ e‖ * ‖lpProj d.κ q‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_nonneg _)
        _ ≤ 1 * (‖d.diag q ^ e‖ * 1) :=
            mul_le_mul (CountOp.norm_lpIncl_le d.κ q)
              (mul_le_mul_of_nonneg_left (CountOp.norm_lpProj_le d.κ q)
                (ContinuousLinearMap.opNorm_nonneg _))
              (by positivity) zero_le_one
        _ = ‖d.diag q ^ e‖ := by ring
  | (q, e) :: (p, ep) :: rest => by
      have hih := norm_pathOp_le ((p, ep) :: rest)
      have hhead : ‖lpIncl d.κ q ∘L (d.diag q ^ e) ∘L d.coup q p ∘L lpProj d.κ p‖ ≤
          ‖d.diag q ^ e‖ * ‖d.coup q p‖ := by
        calc ‖lpIncl d.κ q ∘L (d.diag q ^ e) ∘L d.coup q p ∘L lpProj d.κ p‖
            ≤ ‖lpIncl d.κ q‖ * ‖(d.diag q ^ e) ∘L d.coup q p ∘L lpProj d.κ p‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖d.diag q ^ e‖ * ‖d.coup q p ∘L lpProj d.κ p‖) :=
              mul_le_mul (CountOp.norm_lpIncl_le d.κ q) (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
          _ ≤ 1 * (‖d.diag q ^ e‖ * (‖d.coup q p‖ * 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_mul_of_nonneg_left (CountOp.norm_lpProj_le d.κ p)
                    (ContinuousLinearMap.opNorm_nonneg _)))
                (ContinuousLinearMap.opNorm_nonneg _)) zero_le_one
          _ = ‖d.diag q ^ e‖ * ‖d.coup q p‖ := by ring
      calc ‖pathOp d ((q, e) :: (p, ep) :: rest)‖
          ≤ ‖lpIncl d.κ q ∘L (d.diag q ^ e) ∘L d.coup q p ∘L lpProj d.κ p‖ *
              ‖pathOp d ((p, ep) :: rest)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖d.diag q ^ e‖ * ‖d.coup q p‖) *
              (diagNorms d ((p, ep) :: rest) * coupNorms d ((p, ep) :: rest)) :=
            mul_le_mul hhead hih (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
        _ = diagNorms d ((q, e) :: (p, ep) :: rest) * coupNorms d ((q, e) :: (p, ep) :: rest) := by
            simp only [diagNorms, coupNorms, List.map_cons, List.prod_cons]
            ring

lemma pathOp_succ_head (q e : ℕ) (rest : List (ℕ × ℕ)) :
    pathOp d ((q, e + 1) :: rest) =
      (lpIncl d.κ q ∘L d.diag q ∘L lpProj d.κ q) ∘L pathOp d ((q, e) :: rest) := by
  cases rest with
  | nil =>
    ext x
    simp [pathOp, pow_succ', CountOp.lpIncl_apply_self]
  | cons hd tl =>
    rcases hd with ⟨p, ep⟩
    ext x
    simp [pathOp, pow_succ', CountOp.lpIncl_apply_self]

lemma pathOp_cons_zero (r q e : ℕ) (rest : List (ℕ × ℕ)) :
    pathOp d ((r, 0) :: (q, e) :: rest) =
      (lpIncl d.κ r ∘L d.coup r q ∘L lpProj d.κ q) ∘L pathOp d ((q, e) :: rest) := by
  ext x
  simp [pathOp, pow_zero]

lemma pathOp_apply_coord_ne {q e : ℕ} {rest : List (ℕ × ℕ)} (x : CountSp d.κ)
    {r : ℕ} (hr : r ≠ q) : pathOp d ((q, e) :: rest) x r = 0 := by
  cases rest with
  | nil => exact CountOp.lpIncl_apply_ne d.κ hr _
  | cons hd tl =>
    rcases hd with ⟨p, ep⟩
    exact CountOp.lpIncl_apply_ne d.κ hr _

lemma pathOp_eq_lpIncl (q e : ℕ) (rest : List (ℕ × ℕ)) (x : CountSp d.κ) :
    pathOp d ((q, e) :: rest) x = lpIncl d.κ q (pathOp d ((q, e) :: rest) x q) := by
  refine lp.ext (funext fun r => ?_)
  by_cases hr : r = q
  · subst hr; rw [CountOp.lpIncl_apply_self]
  · rw [CountOp.lpIncl_apply_ne d.κ hr, pathOp_apply_coord_ne d x hr]

/-- Structural invariants satisfied by every grouped path in `gpaths d V k₀ m`. -/
structure ValidPath (k₀ m : ℕ) (p : List (ℕ × ℕ)) : Prop where
  ne_nil : p ≠ []
  mem_V : ∀ x ∈ p, x.1 ∈ V
  last_eq : (p.getLast ne_nil).1 = k₀
  chain_covBy : List.IsChain (fun a b => @CovBy ℕ d.ord.toLT a.1 b.1) p
  step_sum : (p.map Prod.snd).sum + (p.length - 1) = m

lemma validPath_of_mem_gpaths (k₀ : ℕ) (hk₀ : k₀ ∈ V) :
    ∀ (m : ℕ) {p : List (ℕ × ℕ)}, p ∈ gpaths d V k₀ m → ValidPath d V k₀ m p := by
  intro m
  induction m with
  | zero =>
    intro p hp
    simp only [gpaths, Finset.mem_singleton] at hp
    subst hp
    refine ⟨List.cons_ne_nil _ _, ?_, rfl, List.isChain_singleton _, by simp⟩
    intro x hx
    simp only [List.mem_singleton] at hx
    rwa [hx]
  | succ m ih =>
    classical
    intro p hp
    simp only [gpaths, Finset.mem_biUnion] at hp
    rcases hp with ⟨p₀, hp₀, hstep⟩
    have hv := ih hp₀
    cases hp₀_eq : p₀ with
    | nil => exact (hv.ne_nil hp₀_eq).elim
    | cons hd tl =>
      rcases hd with ⟨q, e⟩
      rw [hp₀_eq] at hstep hv
      simp only [stepV, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range] at hstep
      rcases hstep with rfl | ⟨r, ⟨_, hrV, hcov⟩, rfl⟩
      · refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hv.mem_V (q, e) List.mem_cons_self
          · exact hv.mem_V x (List.mem_cons_of_mem _ hx')
        · cases tl with
          | nil => exact hv.last_eq
          | cons hd' tl' =>
            simpa only [List.getLast_cons (List.cons_ne_nil hd' tl')] using hv.last_eq
        · cases tl with
          | nil => exact List.isChain_singleton _
          | cons hd' tl' =>
            have hc := hv.chain_covBy
            rw [List.isChain_cons_cons] at hc ⊢
            exact hc
        · have hsum := hv.step_sum
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at hsum ⊢
          omega
      · refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hrV
          · exact hv.mem_V x hx'
        · simpa only [List.getLast_cons (List.cons_ne_nil (q, e) tl)] using hv.last_eq
        · exact List.isChain_cons_cons.mpr ⟨hcov, hv.chain_covBy⟩
        · have hsum := hv.step_sum
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at hsum ⊢
          omega

lemma validPath_pairwise_lt (hd : d.Good) {k₀ m : ℕ} {p : List (ℕ × ℕ)}
    (hv : ValidPath d V k₀ m p) : (p.map Prod.fst).Pairwise (· < ·) := by
  suffices h : ∀ l : List (ℕ × ℕ), List.IsChain (fun a b => @CovBy ℕ d.ord.toLT a.1 b.1) l →
      List.IsChain (· < ·) (l.map Prod.fst) from
    List.isChain_iff_pairwise.mp (h p hv.chain_covBy)
  intro l hl
  induction l with
  | nil => exact List.isChain_nil
  | cons a t ih =>
    cases t with
    | nil => exact List.isChain_singleton _
    | cons b r =>
      rw [List.isChain_cons_cons] at hl
      exact List.isChain_cons_cons.mpr ⟨CountOp.good_lt d hd a.1 b.1 hl.1.1, ih hl.2⟩

/-- Adding `e` diagonal steps to the head of a grouped path shifts the step count by `e`. -/
lemma cons_mem_gpaths_add (k₀ q : ℕ) (rest : List (ℕ × ℕ)) (s : ℕ) :
    ∀ e : ℕ, (q, e) :: rest ∈ gpaths d V k₀ (s + e) ↔ (q, 0) :: rest ∈ gpaths d V k₀ s := by
  intro e
  induction e with
  | zero => simp
  | succ e ih =>
    classical
    rw [← Nat.add_assoc]
    change (q, e + 1) :: rest ∈ (gpaths d V k₀ (s + e)).biUnion (stepV d V) ↔ _
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨p₀, hp₀, hstep⟩
      cases p₀ with
      | nil => simp [stepV] at hstep
      | cons h₀ t₀ =>
        rcases h₀ with ⟨q₀, e₀⟩
        simp only [stepV, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
          Finset.mem_range] at hstep
        rcases hstep with heq | ⟨r, _, heq⟩
        · injection heq with hhd htl
          injection hhd with hq he
          rw [← hq, ← Nat.succ.inj he, ← htl] at hp₀
          exact ih.mp hp₀
        · injection heq with hhd _
          injection hhd with _ he
          exact (Nat.succ_ne_zero e he.symm).elim
    · intro h0
      refine ⟨(q, e) :: rest, ih.mpr h0, ?_⟩
      simp [stepV]

/-! ### Exact finite expansion of `(T' ^ m) (lpIncl d.κ k₀ v₀)` -/

lemma compressed_op_lpIncl_notMem (hB : ∀ j, ‖d.diag j‖ ≤ 1) {k : ℕ} (hk : k ∉ V)
    (v : BlockSp (d.κ k)) :
    (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) (lpIncl d.κ k v) = 0 := by
  have h0 : lpProjOn d.κ V (lpIncl d.κ k v) = 0 := by
    refine lp.ext (funext fun r => ?_)
    by_cases hr : r = k
    · subst hr; exact CountOp.lpProjOn_apply_notMem d.κ hk _
    · rw [CountOp.lpProjOn_apply, CountOp.lpIncl_apply_ne d.κ hr]
      split_ifs <;> rfl
  change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V (lpIncl d.κ k v))) = 0
  rw [h0, map_zero, map_zero]

open Classical in
lemma compressed_op_lpIncl_mem (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good) {k : ℕ} (hk : k ∈ V)
    (v : BlockSp (d.κ k)) :
    (lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) (lpIncl d.κ k v) =
      lpIncl d.κ k (d.diag k v) +
        ∑ q ∈ (Finset.range k).filter (fun q => q ∈ V ∧ @CovBy ℕ d.ord.toLT q k),
          lpIncl d.κ q (d.coup q k v) := by
  have hfix : lpProjOn d.κ V (lpIncl d.κ k v) = lpIncl d.κ k v := by
    refine lp.ext (funext fun r => ?_)
    by_cases hr : r = k
    · subst hr; exact CountOp.lpProjOn_apply_mem d.κ hk _
    · rw [CountOp.lpProjOn_apply, CountOp.lpIncl_apply_ne d.κ hr]
      split_ifs <;> rfl
  refine lp.ext (funext fun r => ?_)
  change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V (lpIncl d.κ k v))) r = _
  rw [hfix, lp.coeFn_add, Pi.add_apply, CountOp.lp_sum_apply]
  by_cases hrV : r ∈ V
  · rw [CountOp.lpProjOn_apply_mem d.κ hrV, CountOp.op_apply d hB hd]
    have htsum : (∑' j : ℕ, if r < j ∧ @CovBy ℕ d.ord.toLT r j then
        d.coup r j (lpIncl d.κ k v j) else 0) =
        if r < k ∧ @CovBy ℕ d.ord.toLT r k then d.coup r k v else 0 := by
      rw [tsum_eq_single k]
      · simp [CountOp.lpIncl_apply_self]
      · intro j hjk
        simp [CountOp.lpIncl_apply_ne d.κ hjk]
    rw [htsum]
    by_cases hrk : r = k
    · subst hrk
      have hnot : ¬ (r < r ∧ @CovBy ℕ d.ord.toLT r r) := fun h => lt_irrefl r h.1
      rw [CountOp.lpIncl_apply_self, ite_eq_right hnot, add_zero, CountOp.lpIncl_apply_self]
      symm
      rw [add_eq_left]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqr : r ≠ q := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
        omega
      exact CountOp.lpIncl_apply_ne d.κ hqr _
    · rw [CountOp.lpIncl_apply_ne d.κ hrk, map_zero, zero_add, CountOp.lpIncl_apply_ne d.κ hrk,
        zero_add]
      by_cases hcond : r < k ∧ @CovBy ℕ d.ord.toLT r k
      · rw [ite_eq_left hcond]
        have hmem : r ∈ (Finset.range k).filter (fun q => q ∈ V ∧ @CovBy ℕ d.ord.toLT q k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hcond.1, hrV, hcond.2⟩
        rw [Finset.sum_eq_single r]
        · exact (CountOp.lpIncl_apply_self d.κ r _).symm
        · intro q _ hqr
          exact CountOp.lpIncl_apply_ne d.κ (Ne.symm hqr) _
        · intro hnm; exact (hnm hmem).elim
      · rw [ite_eq_right hcond]
        symm
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqr : r ≠ q := by
          intro heq
          subst heq
          have hq' := Finset.mem_filter.mp hq
          exact hcond ⟨Finset.mem_range.mp hq'.1, hq'.2.2⟩
        exact CountOp.lpIncl_apply_ne d.κ hqr _
  · rw [CountOp.lpProjOn_apply_notMem d.κ hrV]
    have hrk : r ≠ k := fun h => hrV (h ▸ hk)
    rw [CountOp.lpIncl_apply_ne d.κ hrk, zero_add]
    symm
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqr : r ≠ q := fun heq => hrV (heq ▸ (Finset.mem_filter.mp hq).2.1)
    exact CountOp.lpIncl_apply_ne d.κ hqr _

/-- Exact finite expansion of `(T' ^ m) (lpIncl d.κ k₀ v₀)` over grouped descending cover paths. -/
theorem compressed_pow_lpIncl_eq_sum (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {k₀ : ℕ} (hk₀ : k₀ ∈ V) (v₀ : BlockSp (d.κ k₀)) :
    ∀ m : ℕ, ((lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V) ^ m) (lpIncl d.κ k₀ v₀) =
      ∑ p ∈ gpaths d V k₀ m, pathOp d p (lpIncl d.κ k₀ v₀) := by
  classical
  set T' := lpProjOn d.κ V ∘L d.op hB ∘L lpProjOn d.κ V
  intro m
  induction m with
  | zero =>
    simp [gpaths, pathOp, pow_zero, CountOp.lpIncl_apply_self]
  | succ m ih =>
    rw [pow_succ']
    change T' ((T' ^ m) (lpIncl d.κ k₀ v₀)) =
      ∑ p ∈ (gpaths d V k₀ m).biUnion (stepV d V), pathOp d p (lpIncl d.κ k₀ v₀)
    rw [ih, map_sum]
    rw [Finset.sum_biUnion fun p₁ _ p₂ _ hne => stepV_disjoint d V hne]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hv := validPath_of_mem_gpaths d V k₀ hk₀ m hp
    cases hp_eq : p with
    | nil => exact (hv.ne_nil hp_eq).elim
    | cons hd_p tl_p =>
      rcases hd_p with ⟨q, e⟩
      rw [hp_eq] at hv
      have hqV : q ∈ V := hv.mem_V (q, e) List.mem_cons_self
      conv_lhs => rw [pathOp_eq_lpIncl d q e tl_p (lpIncl d.κ k₀ v₀)]
      rw [compressed_op_lpIncl_mem d V hB hd hqV]
      unfold stepV
      have hnotmem : (q, e + 1) :: tl_p ∉
          ((Finset.range q).filter (fun r => r ∈ V ∧ @CovBy ℕ d.ord.toLT r q)).image
            (fun r => (r, 0) :: (q, e) :: tl_p) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro r _ heq
        injection heq with h1 _
        injection h1 with _ h2
        exact Nat.succ_ne_zero e h2.symm
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun r₁ _ r₂ _ h => by
        injection h with h1 _; injection h1)]
      congr 1
      rw [pathOp_succ_head]; rfl

end GroupedPaths

end CountPath

end ISP
