import ISP.CountRealizesInf
import ISP.DistStep2

/-!
# Theorem 10.1: order helpers and the 1-dimensional case (`d.κ N = false`) of Step (i)

Provides:
* `exists_covBy_of_ord_lt`: in `d.ord` (whose strict order refines `<` on `ℕ`), every `d.ord.lt a b`
  lies below some lower cover `c ⋖ b`;
* convexity of `Sᶜ` and `Sᶜ ∩ {q | q ≤ N}` for any `d.ord`-lower set `S`;
* `op_lpIncl_of_ne`, `diag_injective_of_true`, `u_notMem_range_of_good`, and downward elimination
  `eq_zero_of_op_upper` on a finite set of infinite blocks below `N`;
* `case_one_step`: for `N ∉ S` with `d.κ N = false` and a closed `T'_V`-invariant subspace
  `L ≤ H_V` (`V = Sᶜ ∩ {q | q ≤ N}`) on which `x ↦ x N` is injective, either `L = ⊥`, or
  `L = countBlockSub d.κ N` and every lower cover of `N` lies in `S`.
-/

namespace ISP

open scoped InnerProductSpace
open Filter Topology

namespace CountReal

open CountOp DistG57

/-! ### Order, convexity, and `CountData.op` helpers -/

section Helpers

/-- Every `d.ord.lt a b` lies below a lower cover `c ⋖ b` (since `{x | d.ord.lt x b} ⊆ {x | x < b}`
is finite). -/
theorem exists_covBy_of_ord_lt (d : CountData) (hd : d.Good) {a b : ℕ} (hab : d.ord.lt a b) :
    ∃ c : ℕ, d.ord.le a c ∧ @CovBy ℕ d.ord.toLT c b := by
  classical
  let F : Finset ℕ := (Finset.range b).filter fun x => d.ord.le a x ∧ d.ord.lt x b
  have haF : a ∈ F :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (good_lt d hd a b hab), d.ord.le_refl a, hab⟩
  set c : ℕ := F.max' ⟨a, haF⟩
  have hcF : c ∈ F := Finset.max'_mem F ⟨a, haF⟩
  obtain ⟨-, hac, hcb⟩ := Finset.mem_filter.1 hcF
  refine ⟨c, hac, hcb, fun y hcy hyb => ?_⟩
  have hyF : y ∈ F := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (good_lt d hd y b hyb),
      d.ord.le_trans a c y hac (@le_of_lt ℕ d.ord.toPreorder c y hcy), hyb⟩
  have hyc : y ≤ c := Finset.le_max' F y hyF
  have hlt : c < y := good_lt d hd c y hcy
  exact not_le_of_gt hlt hyc

theorem isConvex_compl (d : CountData) {S : Set ℕ} (hS : @IsLowerSet ℕ d.ord.toLE S) :
    ∀ a b c, a ∈ Sᶜ → c ∈ Sᶜ → d.ord.le a b → d.ord.le b c → b ∈ Sᶜ := by
  intro a b _ ha _ hab _ hbS
  exact ha (hS hab hbS)

theorem isConvex_inter_le (d : CountData) (hd : d.Good) {S : Set ℕ}
    (hS : @IsLowerSet ℕ d.ord.toLE S) (N : ℕ) :
    ∀ a b c, a ∈ Sᶜ ∩ {q | q ≤ N} → c ∈ Sᶜ ∩ {q | q ≤ N} → d.ord.le a b → d.ord.le b c →
      b ∈ Sᶜ ∩ {q | q ≤ N} := by
  intro a b c ha hc hab hbc
  refine ⟨isConvex_compl d hS a b c ha.1 hc.1 hab hbc, ?_⟩
  rcases @eq_or_lt_of_le ℕ d.ord _ _ hbc with rfl | hlt
  · exact hc.2
  · exact (good_lt d hd b c hlt).le.trans hc.2

open Classical in
theorem op_lpIncl_of_ne (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    {p q : ℕ} (hqp : q ≠ p) (v : blk d.κ p) :
    d.op hB (lpIncl d.κ p v) q = if @CovBy ℕ d.ord.toLT q p then d.coup q p v else 0 := by
  rw [op_apply_covBy d hB hd, lpIncl_apply_ne d.κ hqp, map_zero, zero_add]
  rw [tsum_eq_single p]
  · rw [lpIncl_apply_self]
  · intro j hjp
    split_ifs
    · rw [lpIncl_apply_ne d.κ hjp, map_zero]
    · rfl

theorem diag_injective_of_true (d : CountData) (hd : d.Good) {q : ℕ} (hq : d.κ q = true) :
    Function.Injective (d.diag q) := by
  obtain ⟨hB, -, -, -, -, hβ, -⟩ := good_inf d hd q hq
  have hinj := injective_smul_of_transitive hB hβ
  intro v₁ v₂ hv
  apply (toEll2 hq).injective
  apply hinj
  have h' := congrArg (toEll2 hq) hv
  rwa [CountData.diag, toEll2_diagOp hq, toEll2_diagOp hq] at h'

theorem u_notMem_range_of_good (d : CountData) (hd : d.Good) {q : ℕ} (hq : d.κ q = true) :
    d.u q ∉ Set.range ((d.β q : ℂ) • d.B q) := by
  obtain ⟨hB, hB1, -, -, htv, hβ, hβ1⟩ := good_inf d hd q hq
  obtain ⟨-, -, -, -, -, -, -, hu⟩ := ISP.tv_limits (d.B q) (d.u q) (d.m q) (d.ψ q) (d.β q)
    hB hB1 htv hβ hβ1 (Ultrafilter.of Filter.atTop) (Ultrafilter.of_le Filter.atTop)
  exact hu

/-- Downward elimination on a subset `A ⊆ {q | q < N}` of infinite blocks: if `d.op hB g` vanishes
on `A` and `g j = 0` for all `j > q` outside `A`, then `g` vanishes on `A`. -/
theorem eq_zero_of_op_upper (d : CountData) (hB : ∀ j, ‖d.diag j‖ ≤ 1) (hd : d.Good)
    (N : ℕ) (A : Set ℕ) {g : CountSp d.κ}
    (hA_lt : ∀ q ∈ A, q < N) (hA_inf : ∀ q ∈ A, d.κ q = true)
    (hAg : ∀ q ∈ A, d.op hB g q = 0)
    (hout : ∀ q ∈ A, ∀ j, q < j → j ∉ A → g j = 0) :
    ∀ q ∈ A, g q = 0 := by
  have hind : ∀ r : ℕ, ∀ q ∈ A, N - r ≤ q → g q = 0 := by
    intro r
    induction r with
    | zero =>
      intro q hq hqN
      have := hA_lt q hq
      omega
    | succ r ih =>
      intro q hq hqr
      by_cases hq' : N - r ≤ q
      · exact ih q hq hq'
      · have habove : ∀ j, q < j → g j = 0 := by
          intro j hqj
          by_cases hjA : j ∈ A
          · exact ih j hjA (by omega)
          · exact hout q hq j hqj hjA
        have hdiag0 : d.diag q (g q) = 0 := by
          classical
          have h0 := hAg q hq
          rw [op_apply d hB hd] at h0
          have hts : (∑' j : ℕ, if q < j ∧ @CovBy ℕ d.ord.toLT q j then
              d.coup q j (g j) else 0) = 0 := by
            refine (tsum_congr fun j => ?_).trans tsum_zero
            split_ifs with h
            · rw [habove j h.1, map_zero]
            · rfl
          rwa [hts, add_zero] at h0
        exact diag_injective_of_true d hd (hA_inf q hq) (hdiag0.trans (map_zero _).symm)
  intro q hq
  exact hind N q hq (by omega)

end Helpers

/-! ### Case 1 (`d.κ N = false`) of the finite-support step -/

section CaseOne

theorem case_one_step {d : CountData} {hB : ∀ j, ‖d.diag j‖ ≤ 1} (hd : d.Good)
    {S : Set ℕ} (hS_low : @IsLowerSet ℕ d.ord.toLE S) {N : ℕ} (hNS : N ∉ S)
    (hN : d.κ N = false) {L : Submodule ℂ (CountSp d.κ)}
    (hL_supp : ∀ x ∈ L, ∀ q ∉ Sᶜ ∩ {q | q ≤ N}, x q = 0)
    (hL_inv : ∀ x ∈ L,
      (lpProjOn d.κ (Sᶜ ∩ {q | q ≤ N}) ∘L d.op hB ∘L lpProjOn d.κ (Sᶜ ∩ {q | q ≤ N})) x ∈ L)
    (hL_inj : ∀ x ∈ L, x N = 0 → x = 0) :
    L = ⊥ ∨ (L = countBlockSub d.κ N ∧ ∀ q, @CovBy ℕ d.ord.toLT q N → q ∈ S) := by
  classical
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x₀, hx₀, hx₀0⟩ := (Submodule.ne_bot_iff L).1 hbot
  have hx₀N : x₀ N ≠ 0 := fun h => hx₀0 (hL_inj x₀ hx₀ h)
  set c₀ : ℂ := toComplex hN (x₀ N)
  have hc₀ : c₀ ≠ 0 := fun h => hx₀N ((toComplex hN).injective (by rwa [map_zero]))
  set w : CountSp d.κ := c₀⁻¹ • x₀
  have hw : w ∈ L := L.smul_mem c₀⁻¹ hx₀
  have hwN : toComplex hN (w N) = 1 := by
    change toComplex hN (c₀⁻¹ • x₀ N) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hc₀]
  have hL_span : ∀ x ∈ L, x = toComplex hN (x N) • w := by
    intro x hx
    have hdiff : x - toComplex hN (x N) • w ∈ L := L.sub_mem hx (L.smul_mem _ hw)
    have hdN : (x - toComplex hN (x N) • w) N = 0 := by
      apply (toComplex hN).injective
      change toComplex hN (x N - toComplex hN (x N) • w N) = toComplex hN 0
      rw [map_sub, map_smul, map_zero, hwN, smul_eq_mul, mul_one, sub_self]
    exact sub_eq_zero.1 (hL_inj _ hdiff hdN)
  set V : Set ℕ := Sᶜ ∩ {q | q ≤ N}
  set U0 : Set ℕ := {q | q ∉ S ∧ q < N}
  have hNV : N ∈ V := ⟨hNS, Nat.le_refl N⟩
  have hproj_w : lpProjOn d.κ V w = w :=
    (lpProjOn_eq_self_iff_mem_closedSumSub d.κ V w).2 (mem_closedSumSub_iff.2 (hL_supp w hw))
  have hCw0 : lpProjOn d.κ V (d.op hB w) = 0 := by
    have hmem : lpProjOn d.κ V (d.op hB w) ∈ L := by
      have h := hL_inv w hw
      change lpProjOn d.κ V (d.op hB (lpProjOn d.κ V w)) ∈ L at h
      rwa [hproj_w] at h
    refine hL_inj _ hmem ?_
    rw [lpProjOn_apply_mem d.κ hNV, op_apply d hB hd]
    have hdiag : d.diag N (w N) = 0 := by
      apply (toComplex hN).injective
      rw [CountData.diag, toComplex_diagOp hN, map_zero]
    rw [hdiag, zero_add]
    refine (tsum_congr fun j => ?_).trans tsum_zero
    split_ifs with h
    · have hjV : j ∉ V := fun hj => not_le_of_gt h.1 hj.2
      rw [hL_supp w hw j hjV, map_zero]
    · rfl
  set g : CountSp d.κ := lpProjOn d.κ U0 w
  have hg_out : ∀ q ∉ U0, g q = 0 := fun q hq => lpProjOn_apply_notMem d.κ hq w
  have hw_eq : w = g + lpIncl d.κ N (w N) := by
    refine lp.ext (funext fun q => ?_)
    change w q = g q + lpIncl d.κ N (w N) q
    by_cases hqN : q = N
    · subst hqN
      have hNU0 : q ∉ U0 := fun h => lt_irrefl _ h.2
      rw [hg_out q hNU0, lpIncl_apply_self, zero_add]
    · rw [lpIncl_apply_ne d.κ hqN, add_zero]
      by_cases hqU0 : q ∈ U0
      · exact (lpProjOn_apply_mem d.κ hqU0 w).symm
      · rw [hg_out q hqU0]
        have hqV : q ∉ V := fun hq => hqU0 ⟨hq.1, lt_of_le_of_ne hq.2 hqN⟩
        exact hL_supp w hw q hqV
  have hrow : ∀ q ∈ U0,
      d.op hB g q + (if @CovBy ℕ d.ord.toLT q N then d.coup q N (w N) else 0) = 0 := by
    intro q hq
    have hqV : q ∈ V := ⟨hq.1, Nat.le_of_lt hq.2⟩
    have hqN : q ≠ N := ne_of_lt hq.2
    have h0 : d.op hB w q = 0 := by
      have := congrArg (fun z : CountSp d.κ => z q) hCw0
      rwa [lpProjOn_apply_mem d.κ hqV] at this
    rw [hw_eq, map_add] at h0
    change d.op hB g q + d.op hB (lpIncl d.κ N (w N)) q = 0 at h0
    rwa [op_lpIncl_of_ne d hB hd hqN (w N)] at h0
  -- Every lower cover of `N` lies in `S`.
  have hcov : ∀ i₀, @CovBy ℕ d.ord.toLT i₀ N → i₀ ∈ S := by
    intro i₀ hi₀
    by_contra hi₀S
    have hi₀lt : i₀ < N := good_lt d hd i₀ N hi₀.1
    have hi₀U0 : i₀ ∈ U0 := ⟨hi₀S, hi₀lt⟩
    set W : Set ℕ := {r | r ∈ U0 ∧ d.ord.lt i₀ r}
    have hW_inf : ∀ r ∈ W, d.κ r = true := by
      intro r hr
      cases hrκ : d.κ r with
      | true => rfl
      | false =>
        rcases good_chain d hd r N hrκ hN with hrN | hNr
        · have hrN_lt : d.ord.lt r N :=
            @lt_of_le_of_ne ℕ d.ord r N hrN (fun h => by subst h; exact lt_irrefl _ hr.1.2)
          exact absurd hrN_lt (hi₀.2 hr.2)
        · rcases @eq_or_lt_of_le ℕ d.ord _ _ hNr with rfl | hlt
          · exact absurd hr.1.2 (lt_irrefl _)
          · exact absurd (good_lt d hd N r hlt) (not_lt_of_ge hr.1.2.le)
    set gW : CountSp d.κ := lpProjOn d.κ W g
    have hgW_zero : ∀ r ∈ W, gW r = 0 := by
      refine eq_zero_of_op_upper d hB hd N W (fun r hr => hr.1.2) hW_inf ?_
        (fun _ _ j _ hj => lpProjOn_apply_notMem d.κ hj g)
      intro r hr
      have hr_not_cov : ¬ @CovBy ℕ d.ord.toLT r N := fun h => hi₀.2 hr.2 h.1
      have hgr0 : d.op hB g r = 0 := by
        have h := hrow r hr.1
        rwa [ite_eq_right hr_not_cov, add_zero] at h
      have heq : d.op hB gW r = d.op hB g r := by
        rw [op_apply_covBy d hB hd, op_apply_covBy d hB hd, lpProjOn_apply_mem d.κ hr]
        congr 1
        refine tsum_congr fun j => ?_
        split_ifs with hrj
        · by_cases hjU0 : j ∈ U0
          · have hjW : j ∈ W := ⟨hjU0, @lt_trans ℕ d.ord.toPreorder _ _ _ hr.2 hrj.1⟩
            rw [lpProjOn_apply_mem d.κ hjW]
          · have hjW : j ∉ W := fun h => hjU0 h.1
            rw [lpProjOn_apply_notMem d.κ hjW, hg_out j hjU0]
        · rfl
      rw [heq, hgr0]
    have hg_W : ∀ r ∈ W, g r = 0 := fun r hr => by
      have := hgW_zero r hr
      rwa [lpProjOn_apply_mem d.κ hr] at this
    have hi₀_row : d.diag i₀ (g i₀) + d.coup i₀ N (w N) = 0 := by
      have h := hrow i₀ hi₀U0
      rw [ite_eq_left hi₀, op_apply_covBy d hB hd] at h
      have hsum : (∑' j : ℕ, if @CovBy ℕ d.ord.toLT i₀ j then d.coup i₀ j (g j) else 0) = 0 := by
        refine (tsum_congr fun j => ?_).trans tsum_zero
        split_ifs with hcovj
        · by_cases hjU0 : j ∈ U0
          · rw [hg_W j ⟨hjU0, hcovj.1⟩, map_zero]
          · rw [hg_out j hjU0, map_zero]
        · rfl
      rwa [hsum, add_zero] at h
    have hwpos : 0 < d.w i₀ N := good_w_pos d hd i₀ N hi₀
    have hwne : (d.w i₀ N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hwpos.ne'
    cases hi₀κ : d.κ i₀ with
    | false =>
      have h1 := congrArg (toComplex hi₀κ) hi₀_row
      rw [CountData.diag, CountData.coup, smul_apply, map_add, map_zero, toComplex_diagOp hi₀κ,
        map_smul, toComplex_coupOp_false_false hi₀κ hN, hwN, zero_add, smul_eq_mul, mul_one] at h1
      exact hwne h1
    | true =>
      have h1 := congrArg (toEll2 hi₀κ) hi₀_row
      rw [CountData.diag, CountData.coup, smul_apply, map_add, map_zero, toEll2_diagOp hi₀κ,
        map_smul, toEll2_coupOp_true_false hi₀κ hN, hwN, one_smul] at h1
      have hmem : d.u i₀ ∈ Set.range ((d.β i₀ : ℂ) • d.B i₀) :=
        ⟨-((d.w i₀ N : ℂ)⁻¹ • toEll2 hi₀κ (g i₀)), by
          rw [map_neg, map_smul]
          have h2 : ((d.β i₀ : ℂ) • d.B i₀) (toEll2 hi₀κ (g i₀)) = -((d.w i₀ N : ℂ) • d.u i₀) :=
            eq_neg_of_add_eq_zero_left h1
          rw [h2, smul_neg, neg_neg, inv_smul_smul₀ hwne]⟩
      exact u_notMem_range_of_good d hd hi₀κ hmem
  -- Every block in `U0` is infinite.
  have hU0_inf : ∀ q ∈ U0, d.κ q = true := by
    intro q hq
    cases hqκ : d.κ q with
    | true => rfl
    | false =>
      rcases good_chain d hd q N hqκ hN with hqN | hNq
      · have hqN_lt : d.ord.lt q N :=
          @lt_of_le_of_ne ℕ d.ord q N hqN (fun h => by subst h; exact lt_irrefl _ hq.2)
        obtain ⟨q₁, hqq₁, hq₁N⟩ := exists_covBy_of_ord_lt d hd hqN_lt
        exact absurd (hS_low hqq₁ (hcov q₁ hq₁N)) hq.1
      · rcases @eq_or_lt_of_le ℕ d.ord _ _ hNq with rfl | hlt
        · exact absurd hq.2 (lt_irrefl _)
        · exact absurd (good_lt d hd N q hlt) (not_lt_of_ge hq.2.le)
  have hgU0 : ∀ q ∈ U0, g q = 0 := by
    refine eq_zero_of_op_upper d hB hd N U0 (fun q hq => hq.2) hU0_inf ?_
      (fun _ _ j _ hj => hg_out j hj)
    intro q hq
    have hq_not_cov : ¬ @CovBy ℕ d.ord.toLT q N := fun h => hq.1 (hcov q h)
    have h := hrow q hq
    rwa [ite_eq_right hq_not_cov, add_zero] at h
  have hg0 : g = 0 := lp.ext (funext fun q => by
    by_cases hq : q ∈ U0
    · exact hgU0 q hq
    · exact hg_out q hq)
  have hw_incl : w = lpIncl d.κ N (w N) := by
    conv_lhs => rw [hw_eq, hg0, zero_add]
  refine ⟨?_, hcov⟩
  ext x
  constructor
  · intro hx
    rw [hL_span x hx, hw_incl, ← map_smul]
    exact lpIncl_mem_countBlockSub d.κ N _
  · rintro ⟨v, rfl⟩
    have hv : v = toComplex hN v • w N := by
      apply (toComplex hN).injective
      rw [map_smul, hwN, smul_eq_mul, mul_one]
    have hxeq : lpIncl d.κ N v = toComplex hN v • w := by
      calc lpIncl d.κ N v = lpIncl d.κ N (toComplex hN v • w N) := congrArg _ hv
        _ = toComplex hN v • lpIncl d.κ N (w N) := map_smul _ _ _
        _ = toComplex hN v • w := by rw [← hw_incl]
    change lpIncl d.κ N v ∈ L
    rw [hxeq]
    exact L.smul_mem _ hw

end CaseOne

end CountReal

end ISP
