import ISP.Spec21
import ISP.DistDataExists

/-!
# Choice of countable construction data (`stmt_count_data_exists`) and Theorem 10.1 assemblies

Given `stmt_tv_supply`, on any partial order `ord` on `ℕ` respecting `<` whose one-dimensional
indices (`κ i = false`) form a chain, we construct `d : CountData` with `d.ord = ord`, `d.κ = κ`,
`∀ j, ‖d.diag j‖ ≤ 1`, and `d.Good`:

* `exists_zeta_count` builds a positive antitone `ζ : ℕ → ℝ` via `DistG8.runMin` for each infinite
  block at position `i : ℕ`.
* `blockSeq` selects infinite blocks by strong recursion on `j : ℕ`, applying `stmt_tv_supply` to
  `blockRho` (`min (4^{-(j e)}) (1 + ∑_{i < j, κ i} max 0 (ζ_i (4 (j - i)² e))⁻¹)⁻¹`).
* Couplings `v k j` use `DistG8.nonzeroEll2` between infinite blocks and a vector outside
  `ran ((β_j B_j)^*)` from a one-dimensional block into an infinite block; weights `w k j := W j`
  come from a single positive antitone sequence `W = DistG8.runMin W₀`.

We also build a countable linear extension `ℕ ≃ P` for every countably infinite poset `P` with
finite principal ideals, and assemble `thm_countable_suff_of` and `thm_countable_of` for
Theorem 10.1 (`ISP/Spec21.lean`).
-/

namespace ISP

open scoped InnerProductSpace
open Filter

namespace CountDataProof

/-! ### 1. Existence of `ζ` and strong recursion for infinite blocks -/

/-- Validity predicate for an infinite block choice at position `i : ℕ`. -/
def CountBlockGood (i : ℕ) (b : DistG8.BlockChoice) : Prop :=
  IsTransitive b.B ∧ ‖b.B‖ ≤ 1 ∧ spectralRadius ℂ b.B = 0 ∧
  ¬ Function.Surjective (ContinuousLinearMap.adjoint b.B) ∧
  TVProps b.B b.u b.m b.ψ ∧ 0 < b.β ∧ b.β ≤ 1 ∧
  Antitone b.ζ ∧ (∀ s, 0 < b.ζ s) ∧
  ∀ s, b.ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((b.β : ℂ) • b.B) ^ s‖ ∧
    ∀ r, r ≤ s + i + 3 → ∀ M : ℝ,
      (M = 0 ∨ ∃ n, 2 ≤ n ∧ b.m n ≤ s + 2 ∧ M = ‖b.ψ n 1‖) →
      b.ζ s * ratioConst ((b.β : ℂ) • b.B) b.m r * (1 + M) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1

/-- Existence of a positive antitone `ζ : ℕ → ℝ` satisfying condition (10) of `CountData.Good`. -/
theorem exists_zeta_count (i : ℕ) {B : ell2 →L[ℂ] ell2} {u : ell2} {m : ℕ → ℕ}
    {ψ : ℕ → ℕ → ell2} {β : ℝ} (hTV : TVProps B u m ψ) (hβ : 0 < β) :
    ∃ ζ : ℕ → ℝ, Antitone ζ ∧ (∀ s, 0 < ζ s) ∧
      ∀ s, ζ s * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ ‖((β : ℂ) • B) ^ s‖ ∧
        ∀ r, r ≤ s + i + 3 → ∀ M : ℝ,
          (M = 0 ∨ ∃ n, 2 ≤ n ∧ m n ≤ s + 2 ∧ M = ‖ψ n 1‖) →
          ζ s * ratioConst ((β : ℂ) • B) m r * (1 + M) * 2 ^ s * ((s : ℝ) + 2) ^ (s + 3) ≤ 1 := by
  have hK : ∀ s, ∃ K : ℕ, ∀ n, K ≤ n → s + 2 < m n := fun s =>
    Filter.eventually_atTop.mp (hTV.1.eventually (Filter.eventually_gt_atTop (s + 2)))
  choose K hK using hK
  let Mmax : ℕ → ℝ := fun s => ∑ n ∈ Finset.range (K s), ‖ψ n 1‖
  have hMmax0 : ∀ s, 0 ≤ Mmax s := fun s => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hMmax_ge : ∀ s n, 2 ≤ n → m n ≤ s + 2 → ‖ψ n 1‖ ≤ Mmax s := fun s n _ hmn =>
    Finset.single_le_sum (f := fun k => ‖ψ k 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (by by_contra h; exact absurd (hK s n (not_lt.mp h)) (not_lt.mpr hmn)))
  let A : ell2 →L[ℂ] ell2 := (β : ℂ) • B
  let Cmax : ℕ → ℝ := fun s => 1 + ∑ r ∈ Finset.range (s + i + 4), max 0 (ratioConst A m r)
  have hCmax_pos : ∀ s, 0 < Cmax s := fun s =>
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hCmax_ge : ∀ s r, r ≤ s + i + 3 → ratioConst A m r ≤ Cmax s := fun s r hr => by
    have h1 : max 0 (ratioConst A m r) ≤
        ∑ k ∈ Finset.range (s + i + 4), max 0 (ratioConst A m k) :=
      Finset.single_le_sum (f := fun k => max 0 (ratioConst A m k)) (fun _ _ => le_max_left _ _)
        (Finset.mem_range.mpr (by omega))
    linarith [le_max_right (0 : ℝ) (ratioConst A m r)]
  let D : ℕ → ℝ := fun s => 2 ^ s * ((s : ℝ) + 2) ^ (s + 3)
  have hD_pos : ∀ s, 0 < D s := fun s => by positivity
  let ζ₀ : ℕ → ℝ := fun s => min (‖A ^ s‖ / D s) (1 / (Cmax s * (1 + Mmax s) * D s))
  have hζ₀_pos : ∀ s, 0 < ζ₀ s := fun s =>
    lt_min (div_pos (DistG8.norm_smul_pow_pos hTV hβ s) (hD_pos s))
      (div_pos zero_lt_one
        (mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)))
  refine ⟨DistG8.runMin ζ₀, DistG8.runMin_antitone ζ₀, DistG8.runMin_pos hζ₀_pos, fun s => ?_⟩
  have hle := DistG8.runMin_le ζ₀ s
  refine ⟨by simpa [D, mul_assoc] using (le_div_iff₀ (hD_pos s)).mp (hle.trans (min_le_left _ _)),
    fun r hr M hM => ?_⟩
  have hM0 : 0 ≤ M := hM.elim (fun h => h ▸ le_rfl) fun ⟨_, _, _, h⟩ => h ▸ norm_nonneg _
  have hMle : M ≤ Mmax s :=
    hM.elim (fun h => h ▸ hMmax0 s) fun ⟨n, hn2, hmn, h⟩ => h ▸ hMmax_ge s n hn2 hmn
  have hz0 : 0 ≤ DistG8.runMin ζ₀ s := (DistG8.runMin_pos hζ₀_pos s).le
  rcases le_or_gt (ratioConst A m r) 0 with hrc | hrc
  · have hnp : DistG8.runMin ζ₀ s * ratioConst A m r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz0 hrc
    have hpos2 : 0 ≤ (1 + M) * D s := mul_nonneg (by linarith) (hD_pos s).le
    simpa [D, mul_assoc] using (show DistG8.runMin ζ₀ s * ratioConst A m r * (1 + M) * D s ≤ 1
      by nlinarith)
  · have hden : 0 < Cmax s * (1 + Mmax s) * D s :=
      mul_pos (mul_pos (hCmax_pos s) (by linarith [hMmax0 s])) (hD_pos s)
    have hmul : DistG8.runMin ζ₀ s * (Cmax s * (1 + Mmax s) * D s) ≤ 1 :=
      (le_div_iff₀ hden).mp (hle.trans (min_le_right _ _))
    have h1' : ratioConst A m r * (1 + M) * D s ≤ Cmax s * (1 + Mmax s) * D s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hCmax_ge s r hr) (by linarith) (by linarith) (hCmax_pos s).le) (hD_pos s).le
    have hstep : DistG8.runMin ζ₀ s * ratioConst A m r * (1 + M) * D s ≤
        DistG8.runMin ζ₀ s * (Cmax s * (1 + Mmax s) * D s) := by
      have := mul_le_mul_of_nonneg_left h1' hz0; linarith
    simpa [D, mul_assoc] using hstep.trans hmul

/-- Prescribed decay bound `ρ` for block `j` given previous choices `prev` on `i < j`. -/
noncomputable def blockRho (κ : ℕ → Bool) (j : ℕ)
    (prev : ∀ i, i < j → DistG8.BlockChoice) (e : ℕ) : ℝ := by
  classical
  exact min (((4 : ℝ)⁻¹) ^ (j * e))
    (1 + ∑ i ∈ (Finset.range j).filter (fun i => κ i = true),
      max 0 (if hi : i < j then ((prev i hi).ζ (4 * (j - i) ^ 2 * e))⁻¹ else 0))⁻¹

lemma blockRho_pos (κ : ℕ → Bool) (j : ℕ) (prev : ∀ i, i < j → DistG8.BlockChoice) (e : ℕ) :
    0 < blockRho κ j prev e :=
  lt_min (by positivity) (inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ => le_max_left _ _)))

/-- One-step recursive selector for `blockSeq j` given previous choices `prev` on `i < j`. -/
noncomputable def chooseBlock (hsup : stmt_tv_supply) (κ : ℕ → Bool)
    (j : ℕ) (prev : ∀ i, i < j → DistG8.BlockChoice) : DistG8.BlockChoice := by
  classical
  by_cases hκ : κ j = true
  · let h1 := hsup (blockRho κ j prev) (blockRho_pos κ j prev)
    let B := Classical.choose h1
    let h2 := Classical.choose_spec h1
    let u := Classical.choose h2
    let h3 := Classical.choose_spec h2
    let β := Classical.choose h3
    let h4 := Classical.choose_spec h3
    let h5 := h4.1.2.2.2.2
    let m := Classical.choose h5
    let h6 := Classical.choose_spec h5
    let ψ := Classical.choose h6
    let ζ := Classical.choose (exists_zeta_count j (Classical.choose_spec h6) h4.2.1)
    exact ⟨B, u, m, ψ, β, ζ⟩
  · exact DistG8.dummyBlock

/-- Sequence of block choices over `ℕ` built by strong recursion. -/
noncomputable def blockSeq (hsup : stmt_tv_supply) (κ : ℕ → Bool) : ℕ → DistG8.BlockChoice :=
  WellFounded.fix Nat.lt_wfRel.wf (chooseBlock hsup κ)

/-- Every infinite block in `blockSeq` satisfies `CountBlockGood` and the decay bounds. -/
theorem blockSeq_spec (hsup : stmt_tv_supply) (κ : ℕ → Bool) :
    ∀ j, κ j = true →
      CountBlockGood j (blockSeq hsup κ j) ∧
      ∀ e, 1 ≤ e →
        ‖(((blockSeq hsup κ j).β : ℂ) • (blockSeq hsup κ j).B) ^ e‖ ≤ ((4 : ℝ)⁻¹) ^ (j * e) ∧
        ∀ i, i < j → κ i = true →
          ‖(((blockSeq hsup κ j).β : ℂ) • (blockSeq hsup κ j).B) ^ e‖ ≤
            (blockSeq hsup κ i).ζ (4 * (j - i) ^ 2 * e) := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hκ
    have hfix : blockSeq hsup κ j = chooseBlock hsup κ j (fun i _ => blockSeq hsup κ i) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (chooseBlock hsup κ) j
    let prev : ∀ i, i < j → DistG8.BlockChoice := fun i _ => blockSeq hsup κ i
    have hρ_le_ζ : ∀ e i, i < j → κ i = true →
        blockRho κ j prev e ≤ (blockSeq hsup κ i).ζ (4 * (j - i) ^ 2 * e) := by
      intro e i hij hκi
      have hpos : 0 < (blockSeq hsup κ i).ζ (4 * (j - i) ^ 2 * e) :=
        (ih i hij hκi).1.2.2.2.2.2.2.2.2.1 _
      have himem : i ∈ (Finset.range j).filter (fun k => κ k = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, hκi⟩
      have hterm : ((blockSeq hsup κ i).ζ (4 * (j - i) ^ 2 * e))⁻¹ ≤
          max 0 (if hi : i < j then ((prev i hi).ζ (4 * (j - i) ^ 2 * e))⁻¹ else 0) := by
        simp only [hij, ↓reduceDIte, prev]; exact le_max_right _ _
      have hsum : max 0 (if hi : i < j then ((prev i hi).ζ (4 * (j - i) ^ 2 * e))⁻¹ else 0) ≤
          ∑ k ∈ (Finset.range j).filter (fun k => κ k = true),
            max 0 (if hk : k < j then ((prev k hk).ζ (4 * (j - k) ^ 2 * e))⁻¹ else 0) :=
        Finset.single_le_sum
          (f := fun k => max 0 (if hk : k < j then ((prev k hk).ζ (4 * (j - k) ^ 2 * e))⁻¹ else 0))
          (fun _ _ => le_max_left _ _) himem
      calc blockRho κ j prev e
          ≤ (1 + ∑ k ∈ (Finset.range j).filter (fun k => κ k = true),
              max 0 (if hk : k < j then ((prev k hk).ζ (4 * (j - k) ^ 2 * e))⁻¹ else 0))⁻¹ :=
            min_le_right _ _
        _ ≤ (((blockSeq hsup κ i).ζ (4 * (j - i) ^ 2 * e))⁻¹)⁻¹ :=
            inv_anti₀ (inv_pos.mpr hpos) (by linarith)
        _ = (blockSeq hsup κ i).ζ (4 * (j - i) ^ 2 * e) := inv_inv _
    rw [hfix]; unfold chooseBlock; simp only [hκ, ↓reduceDIte]
    set h1 := hsup (blockRho κ j prev) (blockRho_pos κ j prev)
    set h2 := Classical.choose_spec h1
    set h3 := Classical.choose_spec h2
    set h4 := Classical.choose_spec h3
    set h6 := Classical.choose_spec h4.1.2.2.2.2
    set hTV := Classical.choose_spec h6
    set hζ := Classical.choose_spec (exists_zeta_count j hTV h4.2.1)
    exact ⟨⟨h4.1.1, h4.1.2.1, h4.1.2.2.1, h4.1.2.2.2.1, hTV, h4.2.1, h4.2.2.1,
      hζ.1, hζ.2.1, hζ.2.2⟩, fun e he =>
      ⟨(h4.2.2.2 e he).trans (min_le_left _ _),
        fun i hij hκi => (h4.2.2.2 e he).trans (hρ_le_ζ e i hij hκi)⟩⟩

/-! ### 2. `RealizesCountable` transfers and countable linear extensions -/

/-- A finite-poset realization `Realizes T K` is automatically a `RealizesCountable T K`. -/
theorem realizesCountable_of_realizes {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [PartialOrder P] {T : H →L[ℂ] H} {K : P → Submodule ℂ H} (h : Realizes T K) :
    RealizesCountable T K := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, h3, by rw [h4]; exact le_antisymm le_top (Submodule.le_topologicalClosure _), ?_⟩
  rw [h5]; ext M; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hmem : sumSub K S ∈ Lat T := by rw [h5]; exact ⟨S, hS, rfl⟩
    exact ⟨S, hS, (IsClosed.submodule_topologicalClosure_eq hmem.1).symm⟩
  · rintro ⟨S, hS, rfl⟩
    have hmem : sumSub K S ∈ Lat T := by rw [h5]; exact ⟨S, hS, rfl⟩
    exact ⟨S, hS, IsClosed.submodule_topologicalClosure_eq hmem.1⟩

/-- Transport `RealizesCountable` along an order isomorphism `e : Q ≃o P`. -/
theorem realizesCountable_orderIso {H P Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [PartialOrder P] [PartialOrder Q] {T : H →L[ℂ] H} {K : Q → Submodule ℂ H}
    (e : Q ≃o P) (h : RealizesCountable T K) :
    RealizesCountable T (fun p => K (e.symm p)) := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have hspan : (⨆ p : P, K (e.symm p)) = ⨆ q : Q, K q :=
    le_antisymm (iSup_le fun p => le_iSup K (e.symm p))
      (iSup_le fun q => by simpa using le_iSup (fun p => K (e.symm p)) (e q))
  refine ⟨fun p => h1 (e.symm p), fun p => h2 (e.symm p),
    fun _ _ hpq => h3 fun h => hpq (e.symm.injective h), by rw [hspan, h4], ?_⟩
  rw [h5]; ext M; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨e.symm ⁻¹' U, fun p q hpq hp => hU (e.symm.le_iff_le.mpr hpq) hp, ?_⟩
    have heq : (⨆ q ∈ U, K q) = ⨆ p ∈ e.symm ⁻¹' U, K (e.symm p) :=
      le_antisymm
        (iSup₂_le fun q hq => by
          have : e.symm (e q) = q := e.symm_apply_apply q
          exact le_iSup₂_of_le (e q) (by simpa [this] using hq) (by simp [this]))
        (iSup₂_le fun p hp => le_iSup₂_of_le (e.symm p) hp le_rfl)
    unfold closedSumSub; rw [heq]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨e ⁻¹' S, fun i j hij hi => hS (e.le_iff_le.mpr hij) hi, ?_⟩
    have heq : (⨆ p ∈ S, K (e.symm p)) = ⨆ q ∈ e ⁻¹' S, K q :=
      le_antisymm
        (iSup₂_le fun p hp => le_iSup₂_of_le (e.symm p) (by simpa using hp) le_rfl)
        (iSup₂_le fun q hq => by
          have : e.symm (e q) = q := e.symm_apply_apply q
          exact le_iSup₂_of_le (e q) hq (by simp [this]))
    unfold closedSumSub; rw [heq]

/-- Every countably infinite poset with finite principal ideals admits a linear extension `ℕ ≃ P`. -/
theorem exists_countable_linExt (P : Type) [PartialOrder P] [Countable P] [Infinite P]
    (hfin : ∀ p : P, Set.Finite {q : P | q ≤ p}) :
    ∃ e : ℕ ≃ P, ∀ i j : ℕ, e i < e j → i < j := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat P
  let ideal : P → Finset P := fun p => (hfin p).toFinset
  have hmem_ideal : ∀ q p : P, q ∈ ideal p ↔ q ≤ p := fun q p => by simp [ideal]
  let F : ℕ → Finset P := Nat.rec ∅ (fun n prev => prev ∪ ideal (enum n))
  have hF_sub : ∀ n, F n ⊆ F (n + 1) := fun _ => Finset.subset_union_left
  have hF_mono : ∀ {m n}, m ≤ n → F m ⊆ F n := by
    intro m n hmn; induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hF_sub _)
  have hF_lower : ∀ n (q p : P), p ∈ F n → q ≤ p → q ∈ F n := by
    intro n; induction n with
    | zero => intro _ _ hp; exact absurd hp (Finset.notMem_empty _)
    | succ n ih =>
      intro q p hp hqp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact Finset.mem_union_left _ (ih q p h1 hqp)
      · exact Finset.mem_union_right _ ((hmem_ideal q (enum n)).mpr
          (hqp.trans ((hmem_ideal p (enum n)).mp h2)))
  have henum_mem : ∀ n, enum n ∈ F (n + 1) := fun n =>
    Finset.mem_union_right _ ((hmem_ideal (enum n) (enum n)).mpr le_rfl)
  let D : ℕ → Finset P := fun n => F (n + 1) \ F n
  let stepExt : ∀ n, Fin (Fintype.card {p : P // p ∈ D n}) ≃ {p : P // p ∈ D n} :=
    fun n => Classical.choose (DistG8.exists_linExt {p : P // p ∈ D n})
  have hstepExt : ∀ n (i j : Fin (Fintype.card {p : P // p ∈ D n})),
      (stepExt n i).val < (stepExt n j).val → i < j :=
    fun n => Classical.choose_spec (DistG8.exists_linExt {p : P // p ∈ D n})
  let stepList : ℕ → List P := fun n => List.ofFn (fun i => (stepExt n i).val)
  have hmem_step : ∀ n p, p ∈ stepList n ↔ p ∈ D n := fun n p => by
    simp only [stepList, List.mem_ofFn]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (stepExt n i).property, fun hp => ⟨(stepExt n).symm ⟨p, hp⟩, by simp⟩⟩
  have hnodup_step : ∀ n, (stepList n).Nodup := fun n =>
    List.nodup_ofFn.mpr fun _ _ h => (stepExt n).injective (Subtype.ext h)
  let L : ℕ → List P := Nat.rec [] (fun n prev => prev ++ stepList n)
  have hL_succ : ∀ n, L (n + 1) = L n ++ stepList n := fun _ => rfl
  have hlen_succ : ∀ n, (L (n + 1)).length = (L n).length + (stepList n).length := fun n => by
    rw [hL_succ, List.length_append]
  have hmem_L : ∀ n p, p ∈ L n ↔ p ∈ F n := by
    intro n; induction n with
    | zero => intro p; simp [L, F]
    | succ n ih =>
      intro p; rw [hL_succ, List.mem_append, ih, hmem_step]; simp only [D, Finset.mem_sdiff]
      exact ⟨fun h => h.elim (fun h1 => hF_sub n h1) (fun h2 => h2.1),
        fun h => by by_cases h' : p ∈ F n; exact Or.inl h'; exact Or.inr ⟨h, h'⟩⟩
  have hnodup_L : ∀ n, (L n).Nodup := by
    intro n; induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [hL_succ, List.nodup_append]
      refine ⟨ih, hnodup_step n, fun a ha b hb hab => ?_⟩
      subst hab; exact (Finset.mem_sdiff.mp ((hmem_step n a).mp hb)).2 ((hmem_L n a).mp ha)
  have hlen_mono : ∀ {m n}, m ≤ n → (L m).length ≤ (L n).length := by
    intro m n hmn; induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (by rw [hlen_succ]; omega)
  have hprefix : ∀ {m n} (hmn : m ≤ n) (i : ℕ) (hi : i < (L m).length),
      (L n)[i]'(lt_of_lt_of_le hi (hlen_mono hmn)) = (L m)[i]'hi := by
    intro m n hmn; induction hmn with
    | refl => intro _ _; rfl
    | step hle ih =>
      intro i hi
      have hi' : i < (L _).length := lt_of_lt_of_le hi (hlen_mono hle)
      simp only [hL_succ]; rw [List.getElem_append_left hi', ih i hi]
  have hL_ord : ∀ n (i j : ℕ) (hi : i < (L n).length) (hj : j < (L n).length),
      (L n)[i]'hi < (L n)[j]'hj → i < j := by
    intro n; induction n with
    | zero => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ n ih =>
      intro i j hi hj hlt
      have hi_len := hlen_succ n
      have hstep_len : (stepList n).length = Fintype.card {p : P // p ∈ D n} := List.length_ofFn
      simp only [hL_succ] at hlt
      by_cases hi' : i < (L n).length
      · by_cases hj' : j < (L n).length
        · rw [List.getElem_append_left hi', List.getElem_append_left hj'] at hlt
          exact ih i j hi' hj' hlt
        · omega
      · by_cases hj' : j < (L n).length
        · exfalso
          rw [List.getElem_append_right (not_lt.mp hi'), List.getElem_append_left hj'] at hlt
          have hx_in_F := hF_lower n _ _ ((hmem_L n _).mp (List.getElem_mem hj')) hlt.le
          have hx_in_D := (hmem_step n _).mp (List.getElem_mem (n := i - (L n).length) (by omega))
          exact (Finset.mem_sdiff.mp hx_in_D).2 hx_in_F
        · rw [List.getElem_append_right (not_lt.mp hi'),
            List.getElem_append_right (not_lt.mp hj')] at hlt
          simp only [stepList, List.getElem_ofFn] at hlt
          have hfin_lt := hstepExt n ⟨i - (L n).length, by omega⟩ ⟨j - (L n).length, by omega⟩ hlt
          change i - (L n).length < j - (L n).length at hfin_lt; omega
  have hunb : ∀ k : ℕ, ∃ n : ℕ, k < (L n).length := by
    intro k
    let S : Finset P := (Finset.range (k + 1)).image (Infinite.natEmbedding P)
    have hScard : S.card = k + 1 := by
      rw [Finset.card_image_of_injective _ (Infinite.natEmbedding P).injective, Finset.card_range]
    let N : ℕ := S.sup (fun p => Classical.choose (henum p)) + 1
    have hSsub : S ⊆ F N := fun p hp =>
      hF_mono (Nat.succ_le_succ (Finset.le_sup (f := fun q => Classical.choose (henum q)) hp))
        (by simpa [Classical.choose_spec (henum p)] using henum_mem (Classical.choose (henum p)))
    have htoF : (L N).toFinset = F N := by ext p; rw [List.mem_toFinset]; exact hmem_L N p
    have hlen : (L N).length = (F N).card := by
      rw [← htoF, List.toFinset_card_of_nodup (hnodup_L N)]
    have hle : k + 1 ≤ (L N).length := by rw [hlen, ← hScard]; exact Finset.card_le_card hSsub
    exact ⟨N, by omega⟩
  let f : ℕ → P := fun i => (L (Classical.choose (hunb i)))[i]'(Classical.choose_spec (hunb i))
  have hf_eq : ∀ n i (hi : i < (L n).length), f i = (L n)[i]'hi := fun n i hi =>
    (hprefix (le_max_left (Classical.choose (hunb i)) n) i (Classical.choose_spec (hunb i))).symm.trans
      (hprefix (le_max_right _ n) i hi)
  have hf_inj : Function.Injective f := fun i j hij => by
    let N := max (Classical.choose (hunb i)) (Classical.choose (hunb j))
    have hi : i < (L N).length := lt_of_lt_of_le (Classical.choose_spec (hunb i))
      (hlen_mono (le_max_left _ _))
    have hj : j < (L N).length := lt_of_lt_of_le (Classical.choose_spec (hunb j))
      (hlen_mono (le_max_right _ _))
    rw [hf_eq N i hi, hf_eq N j hj] at hij
    exact (List.Nodup.getElem_inj_iff (hnodup_L N)).mp hij
  have hf_surj : Function.Surjective f := fun p => by
    obtain ⟨m, rfl⟩ := henum p
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ((hmem_L (m + 1) _).mpr (henum_mem m))
    exact ⟨i, (hf_eq (m + 1) i hi).trans heq⟩
  refine ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, fun i j hij => ?_⟩
  change f i < f j at hij
  let N := max (Classical.choose (hunb i)) (Classical.choose (hunb j))
  have hi : i < (L N).length := lt_of_lt_of_le (Classical.choose_spec (hunb i))
    (hlen_mono (le_max_left _ _))
  have hj : j < (L N).length := lt_of_lt_of_le (Classical.choose_spec (hunb j))
    (hlen_mono (le_max_right _ _))
  rw [hf_eq N i hi, hf_eq N j hj] at hij
  exact hL_ord N i j hi hj hij

end CountDataProof

open CountDataProof

/-! ### Main theorems: `count_data_exists`, `thm_countable_suff_of`, `thm_countable_of` -/

/-- **Choice of countable construction data** (`stmt_count_data_exists`, Theorem 10.1). -/
theorem count_data_exists : stmt_count_data_exists := by
  intro hsup ord κ hord hchain
  classical
  let f := blockSeq hsup κ
  have hf := blockSeq_spec hsup κ
  let vfun : ℕ → ℕ → ell2 := fun k j =>
    if h1 : κ k = true ∧ κ j = true then DistG8.nonzeroEll2
    else if h2 : κ k = false ∧ κ j = true then
      Classical.choose (DistG8.exists_notMem_range_adjoint_smul
        (β := (f j).β) (hf j h2.2).1.2.2.2.1)
    else 0
  let S₁ : ℕ → ℝ := fun j =>
    1 + ∑ i ∈ (Finset.range j).filter (fun i => κ i = true), ((f i).ζ (4 * (j - i)))⁻¹
  let S₂ : ℕ → ℝ := fun j =>
    1 + ∑ k ∈ Finset.range (j + 1), ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖
  have hS₁_ge1 : ∀ j, 1 ≤ S₁ j := fun j =>
    le_add_of_nonneg_right <| Finset.sum_nonneg fun i hi =>
      inv_nonneg.mpr ((hf i (Finset.mem_filter.mp hi).2).1.2.2.2.2.2.2.2.2.1 _).le
  have hS₂_ge1 : ∀ j, 1 ≤ S₂ j := fun j =>
    le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ => norm_nonneg _
  let W₀ : ℕ → ℝ := fun j => ((4 : ℝ)⁻¹) ^ j * (S₁ j)⁻¹ * (S₂ j)⁻¹
  have hW₀_pos : ∀ j, 0 < W₀ j := fun j =>
    mul_pos (mul_pos (by positivity) (inv_pos.mpr (by linarith [hS₁_ge1 j])))
      (inv_pos.mpr (by linarith [hS₂_ge1 j]))
  let W : ℕ → ℝ := DistG8.runMin W₀
  have hW_pos : ∀ j, 0 < W j := DistG8.runMin_pos hW₀_pos
  let d : CountData :=
    { ord := ord, κ := κ, B := fun j => (f j).B, β := fun j => (f j).β,
      u := fun j => (f j).u, m := fun j => (f j).m, ψ := fun j => (f j).ψ,
      v := vfun, w := fun _ j => W j, ζ := fun j => (f j).ζ }
  have hdiag : ∀ j, ‖d.diag j‖ ≤ 1 := fun j => by
    show ‖diagOp (κ j) (((f j).β : ℂ) • (f j).B)‖ ≤ 1
    cases hκ : κ j
    · simp [diagOp]
    · have hG := (hf j hκ).1
      have h1 : ‖((f j).β : ℂ) • (f j).B‖ ≤ 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hG.2.2.2.2.2.1.le]
        calc (f j).β * ‖(f j).B‖ ≤ 1 * 1 :=
              mul_le_mul hG.2.2.2.2.2.2.1 hG.2.1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact h1
  refine ⟨d, rfl, rfl, hdiag, hord, hchain, ?_, fun _ j _ => hW_pos j, ?_, ?_, ?_,
    fun j hκj e he => (hf j hκj).2 e he, ?_, ?_⟩
  · intro j hκj
    have hG := (hf j hκj).1
    exact ⟨hG.1, hG.2.1, hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2.1, hG.2.2.2.2.2.2.1⟩
  · intro k j _ hκk hκj
    show vfun k j ≠ 0; simp only [vfun]
    split_ifs with h1 h2
    · exact DistG8.nonzeroEll2_ne_zero
    · exact absurd ⟨hκk, hκj⟩ h1
    · exact absurd ⟨hκk, hκj⟩ h1
  · intro k j _ hκk hκj
    show vfun k j ∉ Set.range (ContinuousLinearMap.adjoint (((f j).β : ℂ) • (f j).B))
    simp only [vfun]
    split_ifs with h1 h2
    · exact absurd (hκk.symm.trans h1.1) Bool.false_ne_true
    · exact Classical.choose_spec (DistG8.exists_notMem_range_adjoint_smul
        (β := (f j).β) (hf j hκj).1.2.2.2.1)
    · exact absurd ⟨hκk, hκj⟩ h2
  · intro k₁ j₁ k₂ j₂ _ hcov₂ _ _ _ _ hle
    exact DistG8.runMin_antitone W₀ (hord j₁ j₂ (@lt_of_le_of_lt ℕ ord.toPreorder _ _ _ hle hcov₂.1)).le
  · intro k j hcov
    have hkj : k < j := hord k j hcov.1
    have hnorm : ‖d.coup k j‖ = W j * ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖ := by
      show ‖(W j : ℂ) • coupOp (κ k) (κ j) (f k).u (vfun k j)‖ = _
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hW_pos j).le]
    have hS₂_bound : (S₂ j)⁻¹ * ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖ ≤ 1 := by
      have hterm : ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖ ≤ S₂ j := by
        have hs := Finset.single_le_sum (f := fun k' => ‖coupOp (κ k') (κ j) (f k').u (vfun k' j)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : k < j + 1))
        linarith
      have hS₂pos : 0 < S₂ j := by linarith [hS₂_ge1 j]
      calc (S₂ j)⁻¹ * ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖
          ≤ (S₂ j)⁻¹ * S₂ j := mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hS₂pos.le)
        _ = 1 := inv_mul_cancel₀ hS₂pos.ne'
    have hbase : ‖d.coup k j‖ ≤ ((4 : ℝ)⁻¹) ^ j * (S₁ j)⁻¹ := by
      rw [hnorm]
      calc W j * ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖
          ≤ W₀ j * ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖ :=
            mul_le_mul_of_nonneg_right (DistG8.runMin_le W₀ j) (norm_nonneg _)
        _ = ((4 : ℝ)⁻¹) ^ j * (S₁ j)⁻¹ * ((S₂ j)⁻¹ * ‖coupOp (κ k) (κ j) (f k).u (vfun k j)‖) := by
            simp only [W₀]; ring
        _ ≤ ((4 : ℝ)⁻¹) ^ j * (S₁ j)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hS₂_bound
              (mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith [hS₁_ge1 j])))
        _ = ((4 : ℝ)⁻¹) ^ j * (S₁ j)⁻¹ := mul_one _
    refine ⟨?_, fun i hij hκi => ?_⟩
    · calc ‖d.coup k j‖ ≤ ((4 : ℝ)⁻¹) ^ j * (S₁ j)⁻¹ := hbase
        _ ≤ ((4 : ℝ)⁻¹) ^ j * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (hS₁_ge1 j)) (by positivity)
        _ = ((4 : ℝ)⁻¹) ^ j := mul_one _
    · have hζpos : 0 < (f i).ζ (4 * (j - i)) := (hf i hκi).1.2.2.2.2.2.2.2.2.1 _
      have hterm : ((f i).ζ (4 * (j - i)))⁻¹ ≤ S₁ j := by
        have hs := Finset.single_le_sum (f := fun l => ((f l).ζ (4 * (j - l)))⁻¹)
          (fun l hl => inv_nonneg.mpr
            ((hf l (Finset.mem_filter.mp hl).2).1.2.2.2.2.2.2.2.2.1 _).le)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, hκi⟩)
        linarith
      have hS₁inv : (S₁ j)⁻¹ ≤ (f i).ζ (4 * (j - i)) :=
        (inv_anti₀ (inv_pos.mpr hζpos) hterm).trans_eq (inv_inv _)
      exact hbase.trans (mul_le_mul_of_nonneg_left hS₁inv (by positivity))
  · intro i hκi
    have hG := (hf i hκi).1
    exact ⟨hG.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.2.2⟩

/-- **Theorem 10.1**, sufficiency, assembled from `stmt_tv_supply`, Theorem 8.4 (finite case), and
the countable construction (`stmt_count_qn`, `stmt_count_realizes`, `stmt_count_transport`). -/
theorem thm_countable_suff_of (hsup : stmt_tv_supply) (hFin : stmt_thmDist_suff)
    (hQn : stmt_count_qn) (hReal : stmt_count_realizes) (hTr : stmt_count_transport) :
    stmt_thm_countable_suff := by
  intro P _ _ δ hfin hδ hchain hinf
  classical
  rcases finite_or_infinite P with hPfin | hPinf
  · have hδtop : ∃ p : P, δ p = ⊤ := hinf.resolve_left (not_infinite_iff_finite.mpr hPfin)
    obtain ⟨T, K, hTqn, hTreal, hTdim⟩ := hFin P δ hδ hchain hδtop
    exact ⟨T, K, hTqn, realizesCountable_of_realizes hTreal, hTdim⟩
  · obtain ⟨e, he⟩ := exists_countable_linExt P hfin
    let ord : PartialOrder ℕ :=
      { le := fun i j => e i ≤ e j
        lt := fun i j => e i < e j
        le_refl := fun i => le_refl (e i)
        le_trans := fun _ _ _ => le_trans
        lt_iff_le_not_ge := fun _ _ => lt_iff_le_not_ge
        le_antisymm := fun _ _ h1 h2 => e.injective (le_antisymm h1 h2) }
    let κ : ℕ → Bool := fun n => decide (δ (e n) = ⊤)
    have hκ_eq : ∀ n, (if κ n then (⊤ : ℕ∞) else 1) = δ (e n) := fun n => by
      rcases hδ (e n) with h | h <;> simp [κ, h]
    have hκ_chain : ∀ i j, κ i = false → κ j = false → ord.le i j ∨ ord.le j i := by
      intro i j hi hj
      exact hchain (e i) (e j)
        ((hδ (e i)).resolve_right fun h => by simp [κ, h] at hi)
        ((hδ (e j)).resolve_right fun h => by simp [κ, h] at hj)
    obtain ⟨d, hdord, hdκ, hB, hdG⟩ := count_data_exists hsup ord κ he hκ_chain
    obtain ⟨T', K, hT'qn, hT'real, hT'dim⟩ :=
      hTr d.ord d.κ (d.op hB) (hQn d hB hdG) (hReal d hB hdG)
    have hT'real' : @RealizesCountable _ ℕ _ _ ord T' K := hdord ▸ hT'real
    let eIso : @OrderIso ℕ P ord.toLE _ := { toEquiv := e, map_rel_iff' := Iff.rfl }
    refine ⟨T', fun p => K (e.symm p), hT'qn,
      @realizesCountable_orderIso ell2 P ℕ _ _ _ ord T' K eIso hT'real', fun p => ?_⟩
    have hdim := hT'dim (e.symm p)
    rw [hdκ, hκ_eq (e.symm p), e.apply_symm_apply] at hdim
    exact hdim

/-- **Theorem 10.1** (`thm:countable`), full equivalence, assembled from necessity, sufficiency,
and `stmt_realizesCountable_downsetIso`. -/
theorem thm_countable_of (hNec : stmt_thm_countable_nec) (hSuff : stmt_thm_countable_suff)
    (hIso : stmt_realizesCountable_downsetIso) : stmt_thm_countable := by
  intro P _ _ δ hfin hδ
  constructor
  · rintro ⟨T, M, hqn, hM, hgap⟩
    exact hNec P δ hfin hδ T M hqn hM hgap
  · rintro ⟨hchain, hinf⟩
    obtain ⟨T, K, hqn, hreal, hdim⟩ := hSuff P δ hfin hδ hchain hinf
    obtain ⟨hiso', hgap'⟩ := hIso ell2 P T K hreal
    refine ⟨T, closedSumSub K, hqn, hiso', fun p S hS hpS hSp => ?_⟩
    rw [hgap' p S hS hpS hSp]
    exact hdim p

end ISP
