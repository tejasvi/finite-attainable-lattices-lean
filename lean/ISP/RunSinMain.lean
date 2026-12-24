import ISP.SpecRunSin
import ISP.RunSinB
import ISP.RunElemMain

/-!
# Lemma 10.2 of version 4 and Lemma 11.8 of version 3, without a premise

The statements are in `ISP/SpecRunSin.lean` and `ISP/Spec22.lean`.

* `lem_runblock_decay`: for a countable chain first `θ` is chosen, with `0 < θ_q - θ_r < 1/4` for `r < q`: the numbers
  `runThetaVal` for the masses `2^{-e(q)}`, where `e : Ξ → ℕ` is injective. The kernel `sin (θ_q - θ_r)` is positive
  above the diagonal, so `ISP/RunSinB.lean` gives weights `w_q` with `m_q = w_q ^ 2 ≤ κ_q` and the operator with the
  entries `w_r w_q sin (θ_q - θ_r)`.
  For a convex set `Y` the closed subspaces of `ℓ²(Y)` that are invariant under the compression are given by
  `AllC.ell2_convex`. This theorem contains Lemma 10.2 of version 4 and Lemma 11.8 of version 3 as printed.
* `lem_runblock_all`: Lemma 10.2 as printed.
* `runblock_all`: the older statement `stmt_runblock` of Lemma 11.8 of version 3, for well-ordered chains. It leaves out
  the clause of (W2) on the lattices of the compressions.
-/

namespace ISP

open RunElem RunSin WFThmFProof

/-- The kernel `sin (θ_q - θ_r)`. -/
noncomputable def sinKer {Ξ : Type} [LinearOrder Ξ] (θ : Ξ → ℝ)
    (hθ : ∀ r q, r < q → 0 < θ q - θ r ∧ θ q - θ r < (4 : ℝ)⁻¹) : Ker Ξ where
  c r q := Real.sin (θ q - θ r)
  abs_le _ _ := Real.abs_sin_le_one _
  pos r q h := Real.sin_pos_of_pos_of_lt_pi (hθ r q h).1 (by linarith [Real.pi_gt_three, (hθ r q h).2])

/-- **Lemma 10.2 of version 4 and Lemma 11.8 of version 3**, for every countable chain. -/
theorem lem_runblock_decay : stmt_lem_runblock_decay := by
  classical
  intro Ξ _ _ κ ρ hκ hρ
  obtain ⟨e, he⟩ := Countable.exists_injective_nat Ξ
  -- the angles
  have ha0 : ∀ q : Ξ, 0 < (1 / 2 : ℝ) ^ e q := fun q => by positivity
  have haS : Summable fun q : Ξ => (1 / 2 : ℝ) ^ e q := summable_geometric_two.comp_injective he
  let θ : Ξ → ℝ := runThetaVal fun q : Ξ => (1 / 2 : ℝ) ^ e q
  have hθ : ∀ r q, r < q → 0 < θ q - θ r ∧ θ q - θ r < (4 : ℝ)⁻¹ := fun r q h =>
    RunBlockElemProof.runThetaVal_sub_bounds ha0 haS h
  let k : Ker Ξ := sinKer θ hθ
  let ρ' : ℕ → ℝ := fun n => if n = 0 then 1 else ρ n
  have hρ' : ∀ n, 0 < ρ' n := fun n => by
    dsimp only [ρ']
    split_ifs with h
    · exact one_pos
    · exact hρ n (Nat.one_le_iff_ne_zero.2 h)
  let κ' : ℕ → ℝ := fun n => if h : ∃ q, e q = n then Real.sqrt (κ h.choose) else 1
  have hκ0 : ∀ n, 0 < κ' n := fun n => by
    dsimp only [κ']
    split_ifs
    · exact Real.sqrt_pos.2 (hκ _)
    · exact one_pos
  have hκe : ∀ q, κ' (e q) = Real.sqrt (κ q) := fun q => by
    have h : ∃ q', e q' = e q := ⟨q, rfl⟩
    dsimp only [κ']
    rw [dite_eq_left h, he h.choose_spec]
  obtain ⟨v, hv⟩ := RunSin.exists_weights k hρ' he κ' hκ0
  have hv0 : ∀ n, 0 < v n := fun n => (hv n).1
  have hv2 := fun n => (hv n).2.2
  -- the weights as an element of `ℓ²(Ξ)`
  have hbd : ∀ q, v (e q) ^ 2 ≤ (1 / 4 : ℝ) ^ (e q + 1) := fun q => by
    have h1 : v (e q) ≤ 1 * (1 / 2 : ℝ) ^ (e q + 1) := (hv2 _ 0 (Nat.zero_le _)).trans
      (mul_le_mul_of_nonneg_right (RunSin.tol_le_one k hρ' he v 0) (by positivity))
    refine (pow_le_pow_left₀ (hv0 _).le h1 2).trans ?_
    rw [sq_half, one_pow, one_mul]
  have hsum : Summable fun q => v (e q) ^ 2 := Summable.of_nonneg_of_le (fun _ => by positivity) hbd
    (summable_of_sum_le (fun _ => by positivity) (sum_quarter_le he))
  let w : E Ξ := ⟨fun q => ((v (e q) : ℝ) : ℂ), RunBlockElemProof.memℓp_of_summable_norm_sq (hsum.congr fun q => by
    rw [Complex.norm_real, Real.norm_of_nonneg (hv0 _).le])⟩
  have hw : ∀ q, w q = ((v (e q) : ℝ) : ℂ) := fun _ => rfl
  have hLat := RunSin.lat_eq k hρ' he hv0 hv2 hw
  refine ⟨fun q => v (e q) ^ 2, θ, kop k w w, fun q => ⟨pow_pos (hv0 _) 2, ?_⟩, hsum,
    RunSin.isCompact_kop k hρ' he hv0 hv2 hw, RunSin.spectralRadius_eq_zero k hρ' he hv0 hv2 hw, fun q r => ?_,
    fun r q h => ?_, fun Y hY N => ⟨?_, ?_⟩, hLat, fun Y hY n hn => ⟨?_, ?_⟩⟩
  · have h1 : v (e q) ≤ Real.sqrt (κ q) := hκe q ▸ (hv _).2.1
    exact (pow_le_pow_left₀ (hv0 _).le h1 2).trans (Real.sq_sqrt (hκ q).le).le
  · change kop k w w (eAlpha q) r = _
    have h1 : Real.sqrt (v (e r) ^ 2 * v (e q) ^ 2) = v (e r) * v (e q) := by
      rw [← mul_pow, Real.sqrt_sq (mul_pos (hv0 _) (hv0 _)).le]
    split_ifs with h
    · rw [kop_apply, inner_single (t := q) fun p hp => Or.inr (eAlpha_apply_ne hp), row_lt k h, eAlpha_apply_self, hw,
        hw, RCLike.inner_apply, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, one_mul, h1]
      change ((v (e r) : ℝ) : ℂ) * (((Real.sin (θ q - θ r) : ℝ) : ℂ) * ((v (e q) : ℝ) : ℂ)) = _
      push_cast
      ring
    · rw [kop_apply, inner_zero, mul_zero]
      intro p
      by_cases hp : r < p
      · exact Or.inr (eAlpha_apply_ne fun h1 => h (h1 ▸ hp))
      · exact Or.inl (row_not k hp)
  · have h1 := hθ r q h
    have h2 : 0 < Real.sin (θ q - θ r) := k.pos r q h
    have h3 : 0 < Real.sqrt (v (e r) ^ 2 * v (e q) ^ 2) :=
      Real.sqrt_pos.2 (mul_pos (pow_pos (hv0 _) 2) (pow_pos (hv0 _) 2))
    exact ⟨h1.1, by linarith [h1.2], mul_pos h3 h2, mul_le_of_le_one_right h3.le (Real.sin_le_one _)⟩
  · rintro ⟨hNc, hNY, hinv⟩
    exact AllC.ell2_convex hLat (fun a b c ha hc hab hbc => hY.out ha hc ⟨hab, hbc⟩) hNc hNY hinv
  · rintro ⟨D, hDY, hD, rfl⟩
    have hmem : ∀ (E : Set Ξ) (x : lp (fun _ : Ξ => ℂ) 2), x ∈ chainSub E ↔ ∀ q ∉ E, x q = 0 := fun E x =>
      mem_ell2Sub_iff
    refine ⟨Submodule.isClosed_topologicalClosure _, fun x hx => (hmem Y x).2 fun q hq =>
      (hmem D x).1 hx q fun h => hq (hDY h), fun x hx => (hmem D _).2 fun q hq => ?_⟩
    -- the down-set of `Ξ` that is generated by `D`
    let D' : Set Ξ := {a | ∃ b ∈ D, a ≤ b}
    have hD' : chainSub D' ∈ Lat (kop k w w) := by
      rw [hLat]
      exact ⟨D', fun a b hba ⟨c, hc, hac⟩ => ⟨c, hc, hba.trans hac⟩, rfl⟩
    have hPx : ell2ProjOn Y x = x := lp.ext (funext fun r => by
      rw [RunBlockElemProof.ell2ProjOn_apply]
      split_ifs with h
      · rfl
      · exact ((hmem D x).1 hx r fun h1 => h (hDY h1)).symm)
    change ell2ProjOn Y (kop k w w (ell2ProjOn Y x)) q = 0
    rw [hPx, RunBlockElemProof.ell2ProjOn_apply]
    split_ifs with h
    · refine (hmem D' _).1 (hD'.2 x ((hmem D' x).2 fun r hr => (hmem D x).1 hx r fun h1 => hr ⟨r, h1, le_rfl⟩)) q ?_
      rintro ⟨b, hb, hqb⟩
      exact hq (hD q b hb h hqb)
    · rfl
  · rw [comp_pow (fun D hD => by rw [hLat]; exact ⟨D, hD, rfl⟩)
      (fun a b c ha hc hab hbc => hY.out ha hc ⟨hab, hbc⟩) hn]
    have h1 := RunBlockElemProof.norm_ell2ProjOn_le Y
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
  · have h1 := RunSin.norm_pow_le k hρ' he hv0 hv2 hw hn
    have h2 : ρ' n = ρ n := ite_eq_right (by omega)
    rwa [h2] at h1

/-- **Lemma 10.2** of version 4, as printed. -/
theorem lem_runblock_all : stmt_lem_runblock_all := by
  intro Ξ _ _ _ κ hκ
  obtain ⟨m, θ, W, hm, hsum, hcomp, hqn, hW1, hθ, hW2, hLat, -⟩ :=
    lem_runblock_decay Ξ κ (fun _ => 1) hκ fun _ _ => one_pos
  exact ⟨m, θ, W, hm, hsum, hcomp, hqn, hW1, hθ, hW2, hLat⟩

/-- **Lemma 11.8** of version 3 in the older form `stmt_runblock`. The clause on the lattices of the compressions is in
`lem_runblock_decay`. -/
theorem runblock_all : stmt_runblock := by
  intro α _ _ _ _ κ ρ hκ hρ
  obtain ⟨m, θ, W, hm, -, hcomp, hqn, hW1, hθ, -, hLat, hW3⟩ := lem_runblock_decay α κ ρ hκ hρ
  refine ⟨m, θ, W, hm, hcomp, hqn, fun r q h => ⟨(hθ r q h).1, by linarith [(hθ r q h).2.1]⟩, fun q r => ?_, ?_,
    fun Y hY n hn => hW3 Y ⟨fun a ha c hc b hb => hY a b c ha hc hb.1 hb.2⟩ n hn⟩
  · rw [← chainVec_single]
    exact hW1 q r
  · rw [hLat]
    refine Set.ext fun M => exists_congr fun D => and_congr ⟨fun h a b hb hab => h hab.le hb, fun h a b hab ha => ?_⟩ ?_
    · rcases hab.lt_or_eq with h1 | rfl
      · exact h b a ha h1
      · exact ha
    · have h1 : (⨆ γ ∈ D, Submodule.span ℂ {(lp.single 2 γ (1 : ℂ) : lp (fun _ : α => ℂ) 2)}).topologicalClosure =
          chainSub D := by
        unfold chainSub closedSumSub
        simp only [chainVec_single]
      rw [h1]

end ISP
