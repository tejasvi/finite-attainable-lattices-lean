import ISP.PropL7Aux
import ISP.DisjointChain

/-!
# Proposition 8.5: classification of `Lat (opL7 A ψ)`

Let `A` be a bounded operator on a separable infinite-dimensional complex Hilbert space `H` with
`IsKBase A` (`ISP/Spec13.lean`), and let `ψ ∈ H \ ran A^*`.

* `Lat (A ⊕ 2A) = {L₁ ⊕ L₂ : L₁, L₂ ∈ {0, H}}` by Proposition 5.6 (`ISP.prop_disjoint_gen`) with
  `T₁ = A`, `N = 1`, `C = 1`, `c_* = 1`, `c = 2`, `n = 1`.
* `Lat (A ⊕ 0_ℂ ⊕ 2A) = {L₁ ⊕ L₀ ⊕ L₂ : L₁, L₂ ∈ {0, H}, L₀ ∈ {0, ℂ}}`, since for any vector
  `(g, 1, g')` in an invariant subspace `N'`, its image `(Ag, 0, 2Ag')` lies in `N' ∩ (H ⊕ 0 ⊕ H)`,
  forcing `g ∈ L₁`, `g' ∈ L₂`, and hence `(0, 1, 0) ∈ N'`.
* The bounded operator `Ψ (h, s, k) = (h + k, s + ⟨k, ψ⟩, A k)` satisfies `Ψ (A ⊕ 0 ⊕ 2A) = T Ψ`
  and `T (h, s, k) = Ψ (A h - k, 0, 2 k)`. Pulling back `N ∈ Lat T` along `Ψ` yields
  `Lat (opL7 A ψ) = {0, u, y₁, a, 𝒞, b, H ⊕ ℂ ⊕ H}`.
-/

namespace ISP

open scoped InnerProductSpace

namespace PropL7Proof

/-! ### `Lat (A ⊕ 2A)` and `Lat (A ⊕ 0_ℂ ⊕ 2A)` -/

section DiagLattice

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Identify `H` with `PiLp 2 (Fin 1 → H)`. -/
noncomputable def toPi1 : H →L[ℂ] PiLp 2 (fun _ : Fin 1 => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 1 => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℂ H)

/-- Identify `PiLp 2 (Fin 1 → H)` with `H` via coordinate `0`. -/
noncomputable def fromPi1 : PiLp 2 (fun _ : Fin 1 => H) →L[ℂ] H :=
  ContinuousLinearMap.proj (0 : Fin 1) ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 1 => H)).toContinuousLinearMap

theorem fromPi1_toPi1 (x : H) : fromPi1 (toPi1 x) = x := rfl

theorem toPi1_fromPi1 (v : PiLp 2 (fun _ : Fin 1 => H)) : toPi1 (fromPi1 v) = v :=
  PiLp.ext fun i => congrArg v (Subsingleton.elim (0 : Fin 1) i)

theorem jordanOp_one_apply (B : H →L[ℂ] H) (v : PiLp 2 (fun _ : Fin 1 => H)) (i : Fin 1) :
    jordanOp B 1 v i = B (v i) := by
  have hi : ¬ i.val + 1 < 1 := by omega
  change B (v i) + (if h : i.val + 1 < 1 then
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => H) ⟨i.val + 1, h⟩ else 0)
    (WithLp.ofLp v) = B (v i)
  rw [dite_eq_right hi, zero_apply, add_zero]

/-- `H ⊕ H → H ⊕ (Fin 1 → H)`. -/
noncomputable def pack1 :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × PiLp 2 (fun _ : Fin 1 => H)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H (PiLp 2 (fun _ : Fin 1 => H))).symm.toContinuousLinearMap
    ∘L ((ContinuousLinearMap.fst ℂ H H).prod (toPi1 ∘L ContinuousLinearMap.snd ℂ H H)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

/-- `H ⊕ (Fin 1 → H) → H ⊕ H`. -/
noncomputable def unpack1 :
    WithLp 2 (H × PiLp 2 (fun _ : Fin 1 => H)) →L[ℂ] WithLp 2 (H × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    ((ContinuousLinearMap.fst ℂ H (PiLp 2 (fun _ : Fin 1 => H))).prod
      (fromPi1 ∘L ContinuousLinearMap.snd ℂ H (PiLp 2 (fun _ : Fin 1 => H)))) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H (PiLp 2 (fun _ : Fin 1 => H))).toContinuousLinearMap

theorem unpack1_pack1 (z : WithLp 2 (H × H)) : unpack1 (pack1 z) = z :=
  GraphCrit.ext_fst_snd rfl rfl

theorem unpack1_intertwine (A B : H →L[ℂ] H)
    (z : WithLp 2 (H × PiLp 2 (fun _ : Fin 1 => H))) :
    unpack1 (blockOp A 0 (jordanOp B 1) z) = blockOp A 0 B (unpack1 z) := by
  refine GraphCrit.ext_fst_snd ?_ ?_
  · change A z.fst + (0 : PiLp 2 (fun _ : Fin 1 => H) →L[ℂ] H) z.snd =
      A z.fst + (0 : H →L[ℂ] H) (fromPi1 z.snd)
    rw [zero_apply, zero_apply]
  · change (jordanOp B 1 z.snd) 0 = B (z.snd 0)
    exact jordanOp_one_apply B z.snd 0

/-- Every closed `(A ⊕ 2A)`-invariant subspace is `L₁ ⊕ L₂` with `L₁, L₂ ∈ {⊥, ⊤}`. -/
theorem lat_A_oplus_2A [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H}
    (hK : IsKBase A) {M : Submodule ℂ (WithLp 2 (H × H))}
    (hM : M ∈ Lat (blockOp A 0 ((2 : ℂ) • A))) :
    ∃ L₁ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)), ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)),
      M = prodSub L₁ L₂ := by
  obtain ⟨hinf, htr, hA1, -, m, ξ, ζ, hm, hξ, hζ, hpers, hratio⟩ := hK
  have hgrowth : ∀ k : ℕ, 1 ≤ k →
      ‖A ^ k‖ ≤ 1 * (k : ℝ) ^ 1 * (1 : ℝ) ^ k * ∑ s ∈ Finset.range (1 + 1), ‖A ^ (k - s)‖ := by
    intro k hk
    rw [one_mul, pow_one, one_pow, mul_one, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h0 : 0 ≤ ‖A ^ k‖ := norm_nonneg _
    have h1 : 0 ≤ ‖A ^ (k - 1)‖ := norm_nonneg _
    nlinarith
  have hsplit := (prop_disjoint_gen.{0} H H A m ξ ζ A 1 1 2 1 1 hinf htr hA1 hm hξ hζ hpers
    hratio zero_le_one hgrowth (by norm_num) le_rfl).1
  have hM' : M.comap (unpack1 (H := H)).toLinearMap ∈
      Lat (blockOp A 0 (jordanOp (((2 : ℝ) : ℂ) • A) 1)) := by
    refine ⟨hM.1.preimage (unpack1 (H := H)).continuous, fun z hz => ?_⟩
    show unpack1 (blockOp A 0 (jordanOp (((2 : ℝ) : ℂ) • A) 1) z) ∈ M
    rw [unpack1_intertwine, Complex.ofReal_ofNat]
    exact hM.2 (unpack1 z) hz
  have hMeq' := hsplit _ hM'
  have hMeq : M = prodSub (interFst M) (interSnd M) := by
    ext z
    have h1 : z ∈ M ↔ pack1 z ∈ M.comap (unpack1 (H := H)).toLinearMap := by
      show z ∈ M ↔ unpack1 (pack1 z) ∈ M
      rw [unpack1_pack1]
    rw [h1, hMeq', DisjointProof.mem_prodSub, DisjointProof.mem_prodSub]
    exact Iff.rfl
  have hFst : interFst M ∈ Lat A := by
    refine ⟨hM.1.preimage GraphCrit.incl₁.continuous, fun x hx => ?_⟩
    have h2 : blockOp A 0 ((2 : ℂ) • A) (GraphCrit.incl₁ x) ∈ M := hM.2 _ hx
    have e : blockOp A 0 ((2 : ℂ) • A) (GraphCrit.incl₁ x) = GraphCrit.incl₁ (A x) := by
      refine GraphCrit.ext_fst_snd ?_ ?_
      · change A x + (0 : H →L[ℂ] H) 0 = A x
        rw [zero_apply, add_zero]
      · change ((2 : ℂ) • A) 0 = 0
        rw [map_zero]
    rw [e] at h2
    exact h2
  have hSnd : interSnd M ∈ Lat A := by
    refine ⟨hM.1.preimage GraphCrit.incl₂.continuous, fun y hy => ?_⟩
    have h2 : blockOp A 0 ((2 : ℂ) • A) (GraphCrit.incl₂ y) ∈ M := hM.2 _ hy
    have e : blockOp A 0 ((2 : ℂ) • A) (GraphCrit.incl₂ y) = GraphCrit.incl₂ ((2 : ℂ) • A y) := by
      refine GraphCrit.ext_fst_snd ?_ ?_
      · change A 0 + (0 : H →L[ℂ] H) y = 0
        rw [map_zero, zero_apply, add_zero]
      · rfl
    rw [e] at h2
    have h3 : (2 : ℂ) • A y ∈ interSnd M := h2
    have h4 : (2 : ℂ)⁻¹ • ((2 : ℂ) • A y) ∈ interSnd M := (interSnd M).smul_mem _ h3
    rwa [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] at h4
  rw [htr] at hFst hSnd
  exact ⟨interFst M, hFst, interSnd M, hSnd, hMeq⟩

/-- The diagonal operator `A ⊕ 0_ℂ ⊕ 2A` on `H ⊕ ℂ ⊕ H`. -/
noncomputable def diagL7 (A : H →L[ℂ] H) :
    WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  blockOp (blockOp A 0 (0 : ℂ →L[ℂ] ℂ)) 0 ((2 : ℂ) • A)

theorem diagL7_fst_fst (A : H →L[ℂ] H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (diagL7 A z).fst.fst = A z.fst.fst := by
  change (A z.fst.fst + (0 : ℂ →L[ℂ] H) z.fst.snd) +
    ((0 : H →L[ℂ] WithLp 2 (H × ℂ)) z.snd).fst = A z.fst.fst
  rw [zero_apply, zero_apply, WithLp.zero_fst, add_zero, add_zero]

theorem diagL7_fst_snd (A : H →L[ℂ] H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (diagL7 A z).fst.snd = 0 := by
  change (0 : ℂ →L[ℂ] ℂ) z.fst.snd + ((0 : H →L[ℂ] WithLp 2 (H × ℂ)) z.snd).snd = 0
  rw [zero_apply, zero_apply, WithLp.zero_snd, add_zero]

theorem diagL7_snd (A : H →L[ℂ] H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (diagL7 A z).snd = (2 : ℂ) • A z.snd := rfl

/-- The embedding `(h, k) ↦ ((h, 0), k)` of `H ⊕ H` into `H ⊕ ℂ ⊕ H`. -/
noncomputable def embedNoC :
    WithLp 2 (H × H) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ (WithLp 2 (H × ℂ)) H).symm.toContinuousLinearMap ∘L
    ((((WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.inl ℂ H ℂ) ∘L ContinuousLinearMap.fst ℂ H H).prod
      (ContinuousLinearMap.snd ℂ H H)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℂ H H).toContinuousLinearMap

theorem embedNoC_apply (p : WithLp 2 (H × H)) : embedNoC p = mkL7 p.fst 0 p.snd := rfl

theorem diagL7_embedNoC (A : H →L[ℂ] H) (p : WithLp 2 (H × H)) :
    diagL7 A (embedNoC p) = embedNoC (blockOp A 0 ((2 : ℂ) • A) p) := by
  refine ext_L7 ?_ ?_ ?_
  · rw [diagL7_fst_fst]
    change A p.fst = A p.fst + (0 : H →L[ℂ] H) p.snd
    rw [zero_apply, add_zero]
  · rw [diagL7_fst_snd]; rfl
  · rw [diagL7_snd]; rfl

/-- Every closed `(A ⊕ 0_ℂ ⊕ 2A)`-invariant subspace has the form `L₁ ⊕ L₀ ⊕ L₂` with
`L₁, L₂ ∈ {⊥, ⊤}` and `L₀ ∈ {⊥, ⊤}`. -/
theorem lat_diagL7 [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H}
    (hK : IsKBase A) {N : Submodule ℂ (WithLp 2 (WithLp 2 (H × ℂ) × H))}
    (hN : N ∈ Lat (diagL7 A)) :
    ∃ L₁ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)), ∃ L₀ ∈ ({⊥, ⊤} : Set (Submodule ℂ ℂ)),
      ∃ L₂ ∈ ({⊥, ⊤} : Set (Submodule ℂ H)), N = prodSub (prodSub L₁ L₀) L₂ := by
  have hAinj : Function.Injective A := JordanProof.injective_of_transitive hK.2.1 hK.1
  have hM : N.comap (embedNoC (H := H)).toLinearMap ∈ Lat (blockOp A 0 ((2 : ℂ) • A)) := by
    refine ⟨hN.1.preimage (embedNoC (H := H)).continuous, fun p hp => ?_⟩
    show embedNoC (blockOp A 0 ((2 : ℂ) • A) p) ∈ N
    rw [← diagL7_embedNoC]
    exact hN.2 _ hp
  obtain ⟨L₁, hL₁, L₂, hL₂, hMeq⟩ := lat_A_oplus_2A hK hM
  have hmemM : ∀ (h k : H), mkL7 h 0 k ∈ N ↔ h ∈ L₁ ∧ k ∈ L₂ := fun h k => by
    have h1 : mkL7 h 0 k ∈ N ↔
        WithLp.toLp 2 (h, k) ∈ N.comap (embedNoC (H := H)).toLinearMap := Iff.rfl
    rw [h1, hMeq, DisjointProof.mem_prodSub]
    exact Iff.rfl
  by_cases h0 : ∀ z ∈ N, z.fst.snd = 0
  · refine ⟨L₁, hL₁, ⊥, Set.mem_insert _ _, L₂, hL₂, ?_⟩
    ext z
    show z ∈ N ↔ (z.fst.fst ∈ L₁ ∧ z.fst.snd ∈ (⊥ : Submodule ℂ ℂ)) ∧ z.snd ∈ L₂
    rw [Submodule.mem_bot]
    constructor
    · intro hz
      have hzs : z.fst.snd = 0 := h0 z hz
      have e : z = mkL7 z.fst.fst 0 z.snd := ext_L7 rfl hzs rfl
      rw [e, hmemM] at hz
      exact ⟨⟨hz.1, hzs⟩, hz.2⟩
    · rintro ⟨⟨h1, hzs⟩, h2⟩
      have e : z = mkL7 z.fst.fst 0 z.snd := ext_L7 rfl hzs rfl
      rw [e, hmemM]
      exact ⟨h1, h2⟩
  · push Not at h0
    obtain ⟨z₀, hz₀, hne⟩ := h0
    set w := (z₀.fst.snd)⁻¹ • z₀
    have hwN : w ∈ N := N.smul_mem _ hz₀
    have hws : w.fst.snd = 1 := by
      change (z₀.fst.snd)⁻¹ * z₀.fst.snd = 1
      exact inv_mul_cancel₀ hne
    have hDw : diagL7 A w ∈ N := hN.2 w hwN
    have hDw_eq : diagL7 A w = mkL7 (A w.fst.fst) 0 ((2 : ℂ) • A w.snd) :=
      ext_L7 (diagL7_fst_fst A w) (diagL7_fst_snd A w) (diagL7_snd A w)
    rw [hDw_eq, hmemM] at hDw
    have hw1 : w.fst.fst ∈ L₁ := by
      rcases hL₁ with rfl | rfl
      · rw [Submodule.mem_bot] at hDw ⊢
        exact hAinj (hDw.1.trans (map_zero A).symm)
      · exact Submodule.mem_top
    have hw2 : w.snd ∈ L₂ := by
      rcases hL₂ with rfl | rfl
      · rw [Submodule.mem_bot] at hDw ⊢
        exact hAinj (((smul_eq_zero.mp hDw.2).resolve_left two_ne_zero).trans (map_zero A).symm)
      · exact Submodule.mem_top
    have hmk : mkL7 w.fst.fst 0 w.snd ∈ N := (hmemM _ _).2 ⟨hw1, hw2⟩
    have heuN : eu ∈ N := by
      have e : eu = w - mkL7 w.fst.fst 0 w.snd := ext_L7
        (by change (0 : H) = w.fst.fst - w.fst.fst; rw [sub_self])
        (by change (1 : ℂ) = w.fst.snd - 0; rw [hws, sub_zero])
        (by change (0 : H) = w.snd - w.snd; rw [sub_self])
      rw [e]
      exact N.sub_mem hwN hmk
    refine ⟨L₁, hL₁, ⊤, Set.mem_insert_of_mem _ (Set.mem_singleton _), L₂, hL₂, ?_⟩
    ext z
    show z ∈ N ↔ (z.fst.fst ∈ L₁ ∧ z.fst.snd ∈ (⊤ : Submodule ℂ ℂ)) ∧ z.snd ∈ L₂
    simp only [Submodule.mem_top, and_true]
    have ez : z = mkL7 z.fst.fst 0 z.snd + z.fst.snd • eu := ext_L7
      (by change z.fst.fst = z.fst.fst + z.fst.snd • (0 : H); rw [smul_zero, add_zero])
      (by change z.fst.snd = 0 + z.fst.snd • (1 : ℂ); rw [smul_eq_mul, mul_one, zero_add])
      (by change z.snd = z.snd + z.fst.snd • (0 : H); rw [smul_zero, add_zero])
    constructor
    · intro hz
      have hsub : mkL7 z.fst.fst 0 z.snd ∈ N := by
        have e' : mkL7 z.fst.fst 0 z.snd = z - z.fst.snd • eu := eq_sub_of_add_eq ez.symm
        rw [e']
        exact N.sub_mem hz (N.smul_mem _ heuN)
      exact (hmemM _ _).1 hsub
    · intro hz
      rw [ez]
      exact N.add_mem ((hmemM _ _).2 hz) (N.smul_mem _ heuN)

end DiagLattice

/-! ### The intertwining map `Ψ` and `Lat (opL7 A ψ)` -/

section LatFull

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The bounded operator `Ψ (h, s, k) = (h + k, s + ⟨k, ψ⟩, A k)` intertwining `A ⊕ 0 ⊕ 2A`
with `opL7 A ψ`. -/
noncomputable def psiL7 (A : H →L[ℂ] H) (ψ : H) :
    WithLp 2 (WithLp 2 (H × ℂ) × H) →L[ℂ] WithLp 2 (WithLp 2 (H × ℂ) × H) :=
  blockOp (ContinuousLinearMap.id ℂ (WithLp 2 (H × ℂ)))
    ((WithLp.prodContinuousLinearEquiv 2 ℂ H ℂ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.id ℂ H).prod (innerSL ℂ ψ))
    A

theorem psiL7_fst_fst (A : H →L[ℂ] H) (ψ : H) (p : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (psiL7 A ψ p).fst.fst = p.fst.fst + p.snd := rfl

theorem psiL7_fst_snd (A : H →L[ℂ] H) (ψ : H) (p : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (psiL7 A ψ p).fst.snd = p.fst.snd + ⟪ψ, p.snd⟫_ℂ := rfl

theorem psiL7_snd (A : H →L[ℂ] H) (ψ : H) (p : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    (psiL7 A ψ p).snd = A p.snd := rfl

theorem psiL7_intertwine (A : H →L[ℂ] H) (ψ : H) (p : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    psiL7 A ψ (diagL7 A p) = opL7 A ψ (psiL7 A ψ p) := by
  refine ext_L7 ?_ ?_ ?_
  · rw [psiL7_fst_fst, diagL7_fst_fst, diagL7_snd, opL7_fst_fst, psiL7_fst_fst, psiL7_snd,
      map_add, two_smul, add_assoc]
  · rw [psiL7_fst_snd, diagL7_fst_snd, diagL7_snd, opL7_fst_snd, psiL7_snd, zero_add,
      inner_smul_right]
  · rw [psiL7_snd, diagL7_snd, opL7_snd, psiL7_snd, map_smul]

theorem opL7_eq_psiL7 (A : H →L[ℂ] H) (ψ : H) (z : WithLp 2 (WithLp 2 (H × ℂ) × H)) :
    opL7 A ψ z = psiL7 A ψ (mkL7 (A z.fst.fst - z.snd) 0 ((2 : ℂ) • z.snd)) := by
  refine ext_L7 ?_ ?_ ?_
  · rw [opL7_fst_fst, psiL7_fst_fst]
    change A z.fst.fst + z.snd = (A z.fst.fst - z.snd) + (2 : ℂ) • z.snd
    rw [two_smul]
    abel
  · rw [opL7_fst_snd, psiL7_fst_snd]
    change 2 * ⟪ψ, z.snd⟫_ℂ = 0 + ⟪ψ, (2 : ℂ) • z.snd⟫_ℂ
    rw [zero_add, inner_smul_right]
  · rw [opL7_snd, psiL7_snd]
    change (2 : ℂ) • A z.snd = A ((2 : ℂ) • z.snd)
    rw [map_smul]

theorem psiL7_of_snd_zero (A : H →L[ℂ] H) (ψ : H) {z : WithLp 2 (WithLp 2 (H × ℂ) × H)}
    (hz : z.snd = 0) : psiL7 A ψ z = z := by
  refine ext_L7 ?_ ?_ ?_
  · rw [psiL7_fst_fst, hz, add_zero]
  · rw [psiL7_fst_snd, hz, inner_zero_right, add_zero]
  · rw [psiL7_snd, hz, map_zero]

theorem psiL7_zero_zero (A : H →L[ℂ] H) (ψ : H) (k : H) :
    psiL7 A ψ (mkL7 0 0 k) = phiL7 A ψ k := by
  refine ext_L7 ?_ ?_ ?_
  · rw [psiL7_fst_fst, phiL7_fst_fst]; change 0 + k = k; exact zero_add k
  · rw [psiL7_fst_snd, phiL7_fst_snd]; change 0 + ⟪ψ, k⟫_ℂ = ⟪ψ, k⟫_ℂ; exact zero_add _
  · rfl

/-- `Lat (opL7 A ψ) = {⊥, u, y₁, a, 𝒞, b, ⊤}`. -/
theorem lat_opL7 [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : H →L[ℂ] H} {ψ : H}
    (hK : IsKBase A) (hψ : ψ ∉ LinearMap.range (ContinuousLinearMap.adjoint A : H →ₗ[ℂ] H)) :
    Lat (opL7 A ψ) = {⊥, uSubL7, y1SubL7, aSubL7, cSubL7 A ψ, bSubL7 A ψ, ⊤} := by
  have hdense : ∀ y : H, (∀ h, ⟪y, A h⟫_ℂ = 0) → y = 0 :=
    fun _ => PentagonProof.eq_zero_of_inner_range hK.2.1 hK.1
  ext N
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hN
    have hN' : N.comap (psiL7 A ψ).toLinearMap ∈ Lat (diagL7 A) := by
      refine ⟨hN.1.preimage (psiL7 A ψ).continuous, fun p hp => ?_⟩
      show psiL7 A ψ (diagL7 A p) ∈ N
      rw [psiL7_intertwine]
      exact hN.2 _ hp
    obtain ⟨L₁, hL₁, L₀, hL₀, L₂, hL₂, hLeq⟩ := lat_diagL7 hK hN'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL₁ hL₀ hL₂
    have hmem : ∀ p, psiL7 A ψ p ∈ N ↔ (p.fst.fst ∈ L₁ ∧ p.fst.snd ∈ L₀) ∧ p.snd ∈ L₂ := fun p => by
      have h1 : psiL7 A ψ p ∈ N ↔ p ∈ N.comap (psiL7 A ψ).toLinearMap := Iff.rfl
      rw [h1, hLeq]
      exact Iff.rfl
    have hkey : ∀ z ∈ N, A z.fst.fst - z.snd ∈ L₁ ∧ (2 : ℂ) • z.snd ∈ L₂ := fun z hz => by
      have h1 : opL7 A ψ z ∈ N := hN.2 z hz
      rw [opL7_eq_psiL7, hmem] at h1
      exact ⟨h1.1.1, h1.2⟩
    rcases hL₂ with rfl | rfl
    · -- `L₂ = ⊥`: every `z ∈ N` has `z.snd = 0`, hence `N = L₁ ⊕ L₀ ⊕ 0`.
      have hNeq : N = prodSub (prodSub L₁ L₀) ⊥ := by
        ext z
        show z ∈ N ↔ (z.fst.fst ∈ L₁ ∧ z.fst.snd ∈ L₀) ∧ z.snd ∈ (⊥ : Submodule ℂ H)
        rw [Submodule.mem_bot]
        constructor
        · intro hz
          have h2 : (2 : ℂ) • z.snd = 0 := (hkey z hz).2
          have hz2 : z.snd = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
          rw [← psiL7_of_snd_zero A ψ hz2, hmem] at hz
          exact ⟨hz.1, hz2⟩
        · rintro ⟨h1, hz2⟩
          rw [← psiL7_of_snd_zero A ψ hz2, hmem]
          exact ⟨h1, (Submodule.mem_bot ℂ).2 hz2⟩
      rw [hNeq]
      rcases hL₁ with rfl | rfl <;> rcases hL₀ with rfl | rfl
      · left
        ext z
        show (z.fst.fst ∈ (⊥ : Submodule ℂ H) ∧ z.fst.snd ∈ (⊥ : Submodule ℂ ℂ)) ∧
          z.snd ∈ (⊥ : Submodule ℂ H) ↔ z ∈ (⊥ : Submodule ℂ _)
        simp only [Submodule.mem_bot]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ext_L7 h1 h2 h3, fun h => by rw [h]; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
      · right; left; rfl
      · right; right; left
        ext z
        rw [mem_y1SubL7]
        show (z.fst.fst ∈ (⊤ : Submodule ℂ H) ∧ z.fst.snd ∈ (⊥ : Submodule ℂ ℂ)) ∧
          z.snd ∈ (⊥ : Submodule ℂ H) ↔ _
        simp only [Submodule.mem_top, Submodule.mem_bot, true_and]
      · right; right; right; left
        ext z
        rw [mem_aSubL7]
        show (z.fst.fst ∈ (⊤ : Submodule ℂ H) ∧ z.fst.snd ∈ (⊤ : Submodule ℂ ℂ)) ∧
          z.snd ∈ (⊥ : Submodule ℂ H) ↔ _
        simp only [Submodule.mem_top, Submodule.mem_bot, true_and]
    · -- `L₂ = ⊤`: `𝒞 ≤ N`.
      have hcN : cSubL7 A ψ ≤ N := by
        intro z hz
        obtain ⟨k, rfl⟩ := LinearMap.mem_range.mp hz
        rw [ContinuousLinearMap.coe_coe, ← psiL7_zero_zero A ψ k, hmem]
        exact ⟨⟨L₁.zero_mem, L₀.zero_mem⟩, Submodule.mem_top⟩
      rcases hL₁ with rfl | rfl
      · -- `L₁ = ⊥`: every `z ∈ N` has `z.snd = A z.fst.fst`, so `N ≤ b`.
        have hNb : N ≤ bSubL7 A ψ := fun z hz => by
          rw [mem_bSubL7]
          have h1 : A z.fst.fst - z.snd = 0 := (hkey z hz).1
          exact (sub_eq_zero.1 h1).symm
        rcases hL₀ with rfl | rfl
        · right; right; right; right; left
          refine le_antisymm (fun z hz => ?_) hcN
          have hz2 : z.snd = A z.fst.fst := mem_bSubL7.1 (hNb hz)
          have e : z = psiL7 A ψ (mkL7 0 (z.fst.snd - ⟪ψ, z.fst.fst⟫_ℂ) z.fst.fst) := by
            refine ext_L7 ?_ ?_ ?_
            · rw [psiL7_fst_fst]; change z.fst.fst = 0 + z.fst.fst; rw [zero_add]
            · rw [psiL7_fst_snd]
              change z.fst.snd = (z.fst.snd - ⟪ψ, z.fst.fst⟫_ℂ) + ⟪ψ, z.fst.fst⟫_ℂ
              rw [sub_add_cancel]
            · rw [psiL7_snd]; exact hz2
          rw [e, hmem] at hz
          have h0 : z.fst.snd - ⟪ψ, z.fst.fst⟫_ℂ = 0 := hz.1.2
          exact mem_cSubL7.2 ⟨sub_eq_zero.1 h0, hz2⟩
        · right; right; right; right; right; left
          refine le_antisymm hNb (sup_le hcN fun z hz => ?_)
          have hz' := mem_uSubL7.1 hz
          rw [← psiL7_of_snd_zero A ψ hz'.2, hmem]
          exact ⟨⟨(Submodule.mem_bot ℂ).2 hz'.1, Submodule.mem_top⟩, Submodule.mem_top⟩
      · -- `L₁ = ⊤`: `y₁ ≤ N` and `𝒞 ≤ N`, hence `N = ⊤`.
        right; right; right; right; right; right
        have hyN : y1SubL7 ≤ N := fun z hz => by
          have hz' := mem_y1SubL7.1 hz
          rw [← psiL7_of_snd_zero A ψ hz'.2, hmem]
          exact ⟨⟨Submodule.mem_top, by rw [hz'.1]; exact L₀.zero_mem⟩, Submodule.mem_top⟩
        rw [eq_top_iff, ← latSup_y1_c hdense hψ]
        exact Submodule.topologicalClosure_minimal _ (sup_le hyN hcN) hN.1
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact GraphCrit.bot_mem_Lat _
    · exact uSubL7_mem_Lat A ψ
    · exact y1SubL7_mem_Lat A ψ
    · exact aSubL7_mem_Lat A ψ
    · exact cSubL7_mem_Lat A ψ
    · exact bSubL7_mem_Lat A ψ
    · exact GraphCrit.top_mem_Lat _

end LatFull

end PropL7Proof

end ISP
