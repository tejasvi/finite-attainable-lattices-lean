import ISP.NonQnVA
import ISP.AddTopAux
import ISP.ThmAB

/-!
# `prop:nonqn`(iii), sufficiency: realizing `V = {a < p, a < q}` from a transitive `B` with `|σ(B)| ≥ 2`

Let `B` be transitive on `ℓ²` and `λ₁ ≠ λ₂` with `x_j ∉ ran(λ_j − B)`. On `H = ℓ² ⊕ ℂ ⊕ ℂ` let
`T(h, s₁, s₂) = (B h + s₁ x₁ + s₂ x₂, λ₁ s₁, λ₂ s₂)` (`veeOp`). With `K_a = ℓ² ⊕ 0 ⊕ 0`, `K_p = 0 ⊕ ℂ ⊕ 0`,
`K_q = 0 ⊕ 0 ⊕ ℂ` and `K_S` the coordinate subspace of `S` (`cS`), `Lat T = {K_S : S ∈ 𝒪(V)}` (`lat_veeOp`): for
`M ∈ Lat T`, `{h : (h, 0) ∈ M} ∈ Lat B` is `0` or `ℓ²`; a vector of `M` with `s₁ ≠ 0` gives one with `(s₁, s₂) = (1, 0)`
(apply `T − λ₂`), and similarly for `s₂`; if `{h : (h, 0) ∈ M} = 0`, then `(g, 1, 0) ∈ M` would give
`(T − λ₁)(g, 1, 0) = (B g + x₁ − λ₁ g, 0, 0) ∈ M`, so `x₁ = (λ₁ − B) g`. So `T` realizes `V` with
`dim K_a = ∞`, `dim K_p = dim K_q = 1`; a unitary `H ≃ ℓ²` transports it (`realizes_vee`). Since transitive operators
have no eigenvalues (Lemma 2.1(a)), every `λ ∈ σ(B)` gives such an `x` (`exists_not_mem_range`).
-/

namespace ISP

open scoped InnerProductSpace

namespace NonQnV

open AddTopAux

/-- `ℂ²` with the Euclidean norm. -/
abbrev E2 : Type := WithLp 2 (ℂ × ℂ)

/-- `ℓ² ⊕ ℂ ⊕ ℂ`. -/
abbrev HV : Type := WithLp 2 (ell2 × E2)

/-- `(s₁, s₂) ↦ s₁ x₁ + s₂ x₂`. -/
noncomputable def colOp (x₁ x₂ : ell2) : E2 →L[ℂ] ell2 :=
  (ContinuousLinearMap.toSpanSingleton ℂ x₁ ∘L ContinuousLinearMap.fst ℂ ℂ ℂ +
    ContinuousLinearMap.toSpanSingleton ℂ x₂ ∘L ContinuousLinearMap.snd ℂ ℂ ℂ) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).toContinuousLinearMap

/-- `diag(λ₁, λ₂)` on `ℂ²`. -/
noncomputable def diagOp (l₁ l₂ : ℂ) : E2 →L[ℂ] E2 :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm.toContinuousLinearMap ∘L
    ((l₁ • ContinuousLinearMap.id ℂ ℂ).prodMap (l₂ • ContinuousLinearMap.id ℂ ℂ)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).toContinuousLinearMap

/-- `T(h, s₁, s₂) = (B h + s₁ x₁ + s₂ x₂, λ₁ s₁, λ₂ s₂)`. -/
noncomputable def veeOp (B : ell2 →L[ℂ] ell2) (l₁ l₂ : ℂ) (x₁ x₂ : ell2) : HV →L[ℂ] HV :=
  blockOp B (colOp x₁ x₂) (diagOp l₁ l₂)

section Op

variable (B : ell2 →L[ℂ] ell2) (l₁ l₂ : ℂ) (x₁ x₂ : ell2) (z : HV)

theorem veeOp_fst : (veeOp B l₁ l₂ x₁ x₂ z).fst = B z.fst + (z.snd.fst • x₁ + z.snd.snd • x₂) := rfl

theorem veeOp_snd_fst : (veeOp B l₁ l₂ x₁ x₂ z).snd.fst = l₁ * z.snd.fst := rfl

theorem veeOp_snd_snd : (veeOp B l₁ l₂ x₁ x₂ z).snd.snd = l₂ * z.snd.snd := rfl

end Op

/-! ### Coordinate subspaces -/

/-- The coordinate subspace of `S ⊆ V`: the coordinates outside `S` vanish. -/
def cS (S : Set Vee) : Submodule ℂ HV where
  carrier := {z | (Vee.a ∉ S → z.fst = 0) ∧ (Vee.p ∉ S → z.snd.fst = 0) ∧ (Vee.q ∉ S → z.snd.snd = 0)}
  add_mem' := by
    rintro z w ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [WithLp.add_fst, h1 h, k1 h, add_zero]
    · rw [WithLp.add_snd, WithLp.add_fst, h2 h, k2 h, add_zero]
    · rw [WithLp.add_snd, WithLp.add_snd, h3 h, k3 h, add_zero]
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c z ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [WithLp.smul_fst, h1 h, smul_zero]
    · rw [WithLp.smul_snd, WithLp.smul_fst, h2 h, smul_zero]
    · rw [WithLp.smul_snd, WithLp.smul_snd, h3 h, smul_zero]

theorem mem_cS {S : Set Vee} {z : HV} :
    z ∈ cS S ↔ (Vee.a ∉ S → z.fst = 0) ∧ (Vee.p ∉ S → z.snd.fst = 0) ∧ (Vee.q ∉ S → z.snd.snd = 0) :=
  Iff.rfl

theorem cS_mono {S S' : Set Vee} (h : S ⊆ S') : cS S ≤ cS S' := fun _ hz =>
  ⟨fun ha => hz.1 fun h' => ha (h h'), fun hp => hz.2.1 fun h' => hp (h h'), fun hq => hz.2.2 fun h' => hq (h h')⟩

theorem isClosed_cS (S : Set Vee) : IsClosed (cS S : Set HV) := by
  have c1 : Continuous fun z : HV => z.snd.fst := continuous_fst'.comp continuous_snd'
  have c2 : Continuous fun z : HV => z.snd.snd := continuous_snd'.comp continuous_snd'
  exact (isClosed_imp isOpen_const (isClosed_eq continuous_fst' continuous_const)).inter
    ((isClosed_imp isOpen_const (isClosed_eq c1 continuous_const)).inter
      (isClosed_imp isOpen_const (isClosed_eq c2 continuous_const)))

/-- The blocks `K_x = cS {x}`. -/
def Kv (x : Vee) : Submodule ℂ HV := cS {x}

theorem decomp3 (z : HV) :
    z = inl₁ z.fst + inr₂ (inl₁ z.snd.fst) + inr₂ (inr₂ z.snd.snd) := by
  refine ext_fst_snd ?_ (ext_fst_snd ?_ ?_)
  · simp [inl₁_apply, inr₂_apply]
  · simp [inl₁_apply, inr₂_apply]
  · simp [inl₁_apply, inr₂_apply]

theorem sumSub_Kv (S : Set Vee) : sumSub Kv S = cS S := by
  apply le_antisymm
  · exact iSup₂_le fun x hx => cS_mono (Set.singleton_subset_iff.2 hx)
  · intro z hz
    have hK : ∀ x ∈ S, Kv x ≤ sumSub Kv S := fun x hx => le_iSup₂ (f := fun r (_ : r ∈ S) => Kv r) x hx
    rw [decomp3 z]
    refine (sumSub Kv S).add_mem ((sumSub Kv S).add_mem ?_ ?_) ?_
    · by_cases ha : Vee.a ∈ S
      · refine hK _ ha ⟨fun h => absurd rfl h, fun _ => ?_, fun _ => ?_⟩ <;> simp [inl₁_apply]
      · rw [hz.1 ha, map_zero]
        exact Submodule.zero_mem _
    · by_cases hp : Vee.p ∈ S
      · refine hK _ hp ⟨fun _ => ?_, fun h => absurd rfl h, fun _ => ?_⟩ <;> simp [inl₁_apply, inr₂_apply]
      · rw [hz.2.1 hp, map_zero, map_zero]
        exact Submodule.zero_mem _
    · by_cases hq : Vee.q ∈ S
      · refine hK _ hq ⟨fun _ => ?_, fun _ => ?_, fun h => absurd rfl h⟩ <;> simp [inr₂_apply]
      · rw [hz.2.2 hq, map_zero, map_zero]
        exact Submodule.zero_mem _

theorem inner_cS_eq_zero {S S' : Set Vee} (hd : Disjoint S S') {z w : HV} (hz : z ∈ cS S) (hw : w ∈ cS S') :
    ⟪z, w⟫_ℂ = 0 := by
  have h0 : ∀ x : Vee, x ∉ S ∨ x ∉ S' := fun x => by
    by_contra h
    push Not at h
    exact Set.disjoint_left.1 hd h.1 h.2
  have e1 : ⟪z.fst, w.fst⟫_ℂ = 0 := by
    rcases h0 Vee.a with h | h
    · rw [hz.1 h, inner_zero_left]
    · rw [hw.1 h, inner_zero_right]
  have e2 : ⟪z.snd.fst, w.snd.fst⟫_ℂ = 0 := by
    rcases h0 Vee.p with h | h
    · rw [hz.2.1 h, inner_zero_left]
    · rw [hw.2.1 h, inner_zero_right]
  have e3 : ⟪z.snd.snd, w.snd.snd⟫_ℂ = 0 := by
    rcases h0 Vee.q with h | h
    · rw [hz.2.2 h, inner_zero_left]
    · rw [hw.2.2 h, inner_zero_right]
  show ⟪z.fst, w.fst⟫_ℂ + (⟪z.snd.fst, w.snd.fst⟫_ℂ + ⟪z.snd.snd, w.snd.snd⟫_ℂ) = 0
  rw [e1, e2, e3, add_zero, add_zero]

theorem vee_le_iff {x y : Vee} : x ≤ y ↔ x = Vee.a ∨ x = y := by
  show Vee.le' x y = true ↔ x = Vee.a ∨ x = y
  cases x <;> cases y <;> decide

theorem eq_empty_of_a_notMem {S : Set Vee} (hS : IsLowerSet S) (ha : Vee.a ∉ S) : S = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  exact ha (hS (vee_le_iff.2 (Or.inl rfl)) hy)

/-! ### The lattice of `veeOp` -/

section Lat

variable {B : ell2 →L[ℂ] ell2} {l₁ l₂ : ℂ} {x₁ x₂ : ell2}

/-- `e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)`. -/
noncomputable def ev₁ : E2 := WithLp.toLp 2 (1, 0)
noncomputable def ev₂ : E2 := WithLp.toLp 2 (0, 1)

theorem cS_mem_Lat {S : Set Vee} (hS : IsLowerSet S) : cS S ∈ Lat (veeOp B l₁ l₂ x₁ x₂) := by
  refine ⟨isClosed_cS S, fun z hz => ⟨fun ha => ?_, fun hp => ?_, fun hq => ?_⟩⟩
  · have h0 := eq_empty_of_a_notMem hS ha
    subst h0
    rw [veeOp_fst, hz.1 ha, hz.2.1 (Set.notMem_empty _), hz.2.2 (Set.notMem_empty _), map_zero, zero_smul,
      zero_smul, add_zero, add_zero]
  · rw [veeOp_snd_fst, hz.2.1 hp, mul_zero]
  · rw [veeOp_snd_snd, hz.2.2 hq, mul_zero]

/-- A vector of `M ∈ Lat T` with `s₁ ≠ 0` (resp. `s₂ ≠ 0`) gives one with `(s₁, s₂) = e₁` (resp. `e₂`). -/
theorem exists_ev₁ (h12 : l₁ ≠ l₂) {M : Submodule ℂ HV} (hM : M ∈ Lat (veeOp B l₁ l₂ x₁ x₂)) {z : HV}
    (hz : z ∈ M) (h1 : z.snd.fst ≠ 0) : ∃ w ∈ M, w.snd = ev₁ := by
  have hw0 : veeOp B l₁ l₂ x₁ x₂ z - l₂ • z ∈ M := M.sub_mem (hM.2 z hz) (M.smul_mem l₂ hz)
  have hc : (l₁ - l₂) * z.snd.fst ≠ 0 := mul_ne_zero (sub_ne_zero.2 h12) h1
  refine ⟨((l₁ - l₂) * z.snd.fst)⁻¹ • (veeOp B l₁ l₂ x₁ x₂ z - l₂ • z), M.smul_mem _ hw0, ?_⟩
  refine ext_fst_snd ?_ ?_
  · rw [WithLp.smul_snd, WithLp.sub_snd, WithLp.smul_fst, WithLp.sub_fst, veeOp_snd_fst, WithLp.smul_snd,
      WithLp.smul_fst, smul_eq_mul, smul_eq_mul, ← sub_mul, inv_mul_cancel₀ hc]
    rfl
  · rw [WithLp.smul_snd, WithLp.sub_snd, WithLp.smul_snd, WithLp.sub_snd, veeOp_snd_snd, WithLp.smul_snd,
      WithLp.smul_snd, smul_eq_mul, smul_eq_mul, sub_self, mul_zero]
    rfl

theorem exists_ev₂ (h12 : l₁ ≠ l₂) {M : Submodule ℂ HV} (hM : M ∈ Lat (veeOp B l₁ l₂ x₁ x₂)) {z : HV}
    (hz : z ∈ M) (h2 : z.snd.snd ≠ 0) : ∃ w ∈ M, w.snd = ev₂ := by
  have hw0 : veeOp B l₁ l₂ x₁ x₂ z - l₁ • z ∈ M := M.sub_mem (hM.2 z hz) (M.smul_mem l₁ hz)
  have hc : (l₂ - l₁) * z.snd.snd ≠ 0 := mul_ne_zero (sub_ne_zero.2 (Ne.symm h12)) h2
  refine ⟨((l₂ - l₁) * z.snd.snd)⁻¹ • (veeOp B l₁ l₂ x₁ x₂ z - l₁ • z), M.smul_mem _ hw0, ?_⟩
  refine ext_fst_snd ?_ ?_
  · rw [WithLp.smul_snd, WithLp.sub_snd, WithLp.smul_fst, WithLp.sub_fst, veeOp_snd_fst, WithLp.smul_snd,
      WithLp.smul_fst, smul_eq_mul, smul_eq_mul, sub_self, mul_zero]
    rfl
  · rw [WithLp.smul_snd, WithLp.sub_snd, WithLp.smul_snd, WithLp.sub_snd, veeOp_snd_snd, WithLp.smul_snd,
      WithLp.smul_snd, smul_eq_mul, smul_eq_mul, ← sub_mul, inv_mul_cancel₀ hc]
    rfl

theorem veeOp_inl (h : ell2) : veeOp B l₁ l₂ x₁ x₂ (inl₁ h) = inl₁ (B h) := by
  refine ext_fst_snd ?_ (ext_fst_snd ?_ ?_)
  · rw [veeOp_fst]
    simp [inl₁_apply]
  · rw [veeOp_snd_fst]
    simp [inl₁_apply]
  · rw [veeOp_snd_snd]
    simp [inl₁_apply]

theorem eq_inl_of_snd_eq_zero {z : HV} (h : z.snd = 0) : z = inl₁ z.fst :=
  ext_fst_snd (by simp [inl₁_apply]) (by rw [h]; simp [inl₁_apply])

/-- `Lat T ⊆ {K_S : S ∈ 𝒪(V)}`. -/
theorem lat_veeOp (hB : IsTransitive B) (h12 : l₁ ≠ l₂) (hx₁ : ∀ g, (algebraMap ℂ (ell2 →L[ℂ] ell2) l₁ - B) g ≠ x₁)
    (hx₂ : ∀ g, (algebraMap ℂ (ell2 →L[ℂ] ell2) l₂ - B) g ≠ x₂) {M : Submodule ℂ HV}
    (hM : M ∈ Lat (veeOp B l₁ l₂ x₁ x₂)) : ∃ S, IsLowerSet S ∧ M = cS S := by
  let A : Submodule ℂ ell2 := M.comap (inl₁ : ell2 →ₗ[ℂ] HV)
  have hA : A ∈ Lat B := by
    refine ⟨hM.1.preimage continuous_inl₁, fun h hh => ?_⟩
    show inl₁ (B h) ∈ M
    rw [← veeOp_inl]
    exact hM.2 _ hh
  have hAB : A = ⊥ ∨ A = ⊤ := by
    have := hA
    rw [hB] at this
    exact this
  rcases hAB with hA0 | hA1
  · -- `M ∩ (ℓ² ⊕ 0) = 0`: `M = 0`
    have hno1 : ¬ ∃ w ∈ M, w.snd = ev₁ := by
      rintro ⟨w, hw, hw1⟩
      have hd : veeOp B l₁ l₂ x₁ x₂ w - l₁ • w ∈ M := M.sub_mem (hM.2 w hw) (M.smul_mem l₁ hw)
      have hs : (veeOp B l₁ l₂ x₁ x₂ w - l₁ • w).snd = 0 := by
        refine ext_fst_snd ?_ ?_
        · rw [WithLp.sub_snd, WithLp.sub_fst, veeOp_snd_fst, WithLp.smul_snd, WithLp.smul_fst, hw1]
          show l₁ * 1 - l₁ • (1 : ℂ) = 0
          rw [smul_eq_mul, sub_self]
        · rw [WithLp.sub_snd, WithLp.sub_snd, veeOp_snd_snd, WithLp.smul_snd, WithLp.smul_snd, hw1]
          show l₂ * 0 - l₁ • (0 : ℂ) = 0
          rw [mul_zero, smul_zero, sub_self]
      have hmem : (veeOp B l₁ l₂ x₁ x₂ w - l₁ • w).fst ∈ A := by
        show inl₁ _ ∈ M
        rw [← eq_inl_of_snd_eq_zero hs]
        exact hd
      rw [hA0, Submodule.mem_bot, WithLp.sub_fst, veeOp_fst, WithLp.smul_fst, hw1] at hmem
      apply hx₁ w.fst
      have e1 : (ev₁ : E2).fst = 1 := rfl
      have e2 : (ev₁ : E2).snd = 0 := rfl
      rw [e1, e2, one_smul, zero_smul, add_zero] at hmem
      rw [Algebra.algebraMap_eq_smul_one]
      show l₁ • w.fst - B w.fst = x₁
      rw [← sub_eq_zero, ← neg_eq_zero, ← hmem]
      abel
    have hno2 : ¬ ∃ w ∈ M, w.snd = ev₂ := by
      rintro ⟨w, hw, hw2⟩
      have hd : veeOp B l₁ l₂ x₁ x₂ w - l₂ • w ∈ M := M.sub_mem (hM.2 w hw) (M.smul_mem l₂ hw)
      have hs : (veeOp B l₁ l₂ x₁ x₂ w - l₂ • w).snd = 0 := by
        refine ext_fst_snd ?_ ?_
        · rw [WithLp.sub_snd, WithLp.sub_fst, veeOp_snd_fst, WithLp.smul_snd, WithLp.smul_fst, hw2]
          show l₁ * 0 - l₂ • (0 : ℂ) = 0
          rw [mul_zero, smul_zero, sub_self]
        · rw [WithLp.sub_snd, WithLp.sub_snd, veeOp_snd_snd, WithLp.smul_snd, WithLp.smul_snd, hw2]
          show l₂ * 1 - l₂ • (1 : ℂ) = 0
          rw [smul_eq_mul, sub_self]
      have hmem : (veeOp B l₁ l₂ x₁ x₂ w - l₂ • w).fst ∈ A := by
        show inl₁ _ ∈ M
        rw [← eq_inl_of_snd_eq_zero hs]
        exact hd
      rw [hA0, Submodule.mem_bot, WithLp.sub_fst, veeOp_fst, WithLp.smul_fst, hw2] at hmem
      apply hx₂ w.fst
      have e1 : (ev₂ : E2).fst = 0 := rfl
      have e2 : (ev₂ : E2).snd = 1 := rfl
      rw [e1, e2, one_smul, zero_smul, zero_add] at hmem
      rw [Algebra.algebraMap_eq_smul_one]
      show l₂ • w.fst - B w.fst = x₂
      rw [← sub_eq_zero, ← neg_eq_zero, ← hmem]
      abel
    refine ⟨∅, fun _ _ _ h => h, le_antisymm (fun z hz => ?_) ?_⟩
    · have h1 : z.snd.fst = 0 := by
        by_contra h
        exact hno1 (exists_ev₁ h12 hM hz h)
      have h2 : z.snd.snd = 0 := by
        by_contra h
        exact hno2 (exists_ev₂ h12 hM hz h)
      have hsnd : z.snd = 0 := ext_fst_snd h1 h2
      have hzA : z.fst ∈ A := by
        show inl₁ z.fst ∈ M
        rw [← eq_inl_of_snd_eq_zero hsnd]
        exact hz
      rw [hA0, Submodule.mem_bot] at hzA
      exact ⟨fun _ => hzA, fun _ => h1, fun _ => h2⟩
    · intro z hz
      have hz0 : z = 0 := ext_fst_snd (hz.1 (Set.notMem_empty _))
        (ext_fst_snd (hz.2.1 (Set.notMem_empty _)) (hz.2.2 (Set.notMem_empty _)))
      rw [hz0]
      exact M.zero_mem
  · -- `ℓ² ⊕ 0 ⊆ M`
    have hinl : ∀ h : ell2, inl₁ h ∈ M := fun h => by
      show h ∈ A
      rw [hA1]
      exact Submodule.mem_top
    let S : Set Vee := {x | x = Vee.a ∨ (x = Vee.p ∧ ∃ w ∈ M, w.snd = ev₁) ∨ (x = Vee.q ∧ ∃ w ∈ M, w.snd = ev₂)}
    have hS : IsLowerSet S := by
      intro y x hxy hy
      rcases vee_le_iff.1 hxy with rfl | rfl
      · exact Or.inl rfl
      · exact hy
    have hr1 : (∃ w ∈ M, w.snd = ev₁) → ∀ c : ℂ, inr₂ (inl₁ c) ∈ M := by
      rintro ⟨w, hw, hw1⟩ c
      have h : inr₂ ev₁ ∈ M := by
        have e : inr₂ ev₁ = w - inl₁ w.fst := ext_fst_snd (by simp [inl₁_apply, inr₂_apply])
          (by simp [inl₁_apply, inr₂_apply, hw1])
        rw [e]
        exact M.sub_mem hw (hinl _)
      have hl : (inl₁ c : E2) = c • ev₁ := ext_fst_snd (by simp [inl₁_apply, ev₁]) (by simp [inl₁_apply, ev₁])
      have e2 : (inr₂ (inl₁ c : E2) : HV) = c • (inr₂ ev₁ : HV) := by
        rw [hl, map_smul]
      rw [e2]
      exact M.smul_mem c h
    have hr2 : (∃ w ∈ M, w.snd = ev₂) → ∀ c : ℂ, inr₂ (inr₂ c) ∈ M := by
      rintro ⟨w, hw, hw2⟩ c
      have h : inr₂ ev₂ ∈ M := by
        have e : inr₂ ev₂ = w - inl₁ w.fst := ext_fst_snd (by simp [inl₁_apply, inr₂_apply])
          (by simp [inl₁_apply, inr₂_apply, hw2])
        rw [e]
        exact M.sub_mem hw (hinl _)
      have hl : (inr₂ c : E2) = c • ev₂ := ext_fst_snd (by simp [inr₂_apply, ev₂]) (by simp [inr₂_apply, ev₂])
      have e2 : (inr₂ (inr₂ c : E2) : HV) = c • (inr₂ ev₂ : HV) := by
        rw [hl, map_smul]
      rw [e2]
      exact M.smul_mem c h
    have hMS : M ≤ cS S := fun z hz => by
      refine ⟨fun ha => absurd (Or.inl rfl) ha, fun hp => ?_, fun hq => ?_⟩
      · by_contra h
        exact hp (Or.inr (Or.inl ⟨rfl, exists_ev₁ h12 hM hz h⟩))
      · by_contra h
        exact hq (Or.inr (Or.inr ⟨rfl, exists_ev₂ h12 hM hz h⟩))
    have hSM : cS S ≤ M := fun z hz => by
      rw [decomp3 z]
      refine M.add_mem (M.add_mem (hinl _) ?_) ?_
      · by_cases hp : Vee.p ∈ S
        · rcases hp with h | ⟨-, h⟩ | ⟨h, -⟩
          · exact absurd h (by decide)
          · exact hr1 h _
          · exact absurd h (by decide)
        · rw [hz.2.1 hp, map_zero, map_zero]
          exact M.zero_mem
      · by_cases hq : Vee.q ∈ S
        · rcases hq with h | ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · exact hr2 h _
        · rw [hz.2.2 hq, map_zero, map_zero]
          exact M.zero_mem
    exact ⟨S, hS, le_antisymm hMS hSM⟩

end Lat

end NonQnV

end ISP
