import ISP.A5E
import ISP.Base41K
import ISP.Spec22

/-!
# The premises on the construction of [10]

`A5_dual_exists : stmt_A5_dual_exists` (`ISP/Spec22.lean`) and `A5_exists : stmt_A5_exists` (`ISP/Spec16.lean`): for
every positive sequence `ρ` there are data `c : A5Data` with `IsA5Construction c`, (Q), `HasP7`, `HasP7Jordan` and a
transitive operator `c.A`, vectors `u ∉ ran T_1` and `v ∉ ran T_1^*` with `(S_u)` and `(S^*_v)`, and `0 < β ≤ 1` with
the bounds `DecayParams`. So there is an operator with the properties of the construction of [10] that the
proofs of this record use.

The operator is the one of the files `ISP/A5A.lean` to `ISP/A5E.lean`, with the multipliers `-1` and `1`. The
construction itself is that of [10]; the form used here is the one-block case of the argument of Liu and Guo, which is
formalized for finite lattices in `ISP/Base41A.lean` to `ISP/Base41O.lean`. It is not claimed here that every
admissible choice of the parameters gives a transitive operator, and the text of [10] is not verified.

A sequence of states (`Run`) gives a `Chain` (`Run.K`) and a sequence `Tw` (`Run.tw`). The isometries `ι_n : E_n → ℓ²`
with dense union (`exists_embedding`) define `J_n = ι_n U_n`, `hat n B = hat (U_n B U_n^*)` and `A = lim hat n T_n`. The
test vectors of the levels below `k` are bounded by the number `M` of the state at the level `k - 1`, since the sets of
the test vectors have one element (`testvectors`, `dual_testvectors`).
-/

set_option linter.unusedSectionVars false

namespace ISP.A5C

open Polynomial Filter Topology Base41

namespace Chain

variable (K : Chain) {η : ℕ → ℝ} {J : ∀ n, Blk K.D n →ₗᵢ[ℂ] ell2}
  {hat : ∀ n, (Blk K.D n →L[ℂ] Blk K.D n) →ₐ[ℂ] (ell2 →L[ℂ] ell2)} {A : ell2 →L[ℂ] ell2}

local notation "c" => K.data η J hat A

set_option quotPrecheck false in
/-- `th_apply` for the given data. -/
local notation "tA" => Chain.th_apply K (η := η) (J := J) (hat := hat) (A := A)

theorem norm_T_pow (n k : ℕ) : ‖(c).T n ^ k‖ = ‖(K.L n).S ^ k‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  · rw [← (K.U n).norm_map, U_T_pow, ← (K.U n).norm_map x]
    exact ContinuousLinearMap.le_opNorm _ _
  · obtain ⟨y, rfl⟩ := (K.U n).surjective x
    rw [← K.U_T_pow (η := η) (J := J) (hat := hat) (A := A), (K.U n).norm_map, (K.U n).norm_map]
    exact ContinuousLinearMap.le_opNorm _ _

theorem th_slotVec_last (n : ℕ) (b : Blk K.D n) :
    K.th n ((c).slotVec n ((c).D (n + 1) - 1) b) = emb (Fin.last (K.N n + 1)) (K.U n b) := by
  refine Cop.ext fun j => ?_
  refine (tA n _ j).trans ((congrArg (K.U n) (DualTest.slot_slotVec c n _ b j)).trans ?_)
  by_cases hj : j = Fin.last (K.N n + 1)
  · rw [hj, emb_self]
    exact congrArg (K.U n) (ite_eq_left (show ((Fin.last (K.N n + 1) : Fin (K.N n + 1 + 1)) : ℕ) = K.N n + 1 from rfl))
  · rw [emb_ne hj]
    exact (congrArg (K.U n) (ite_eq_right fun h : (j : ℕ) = K.N n + 1 => hj (Fin.ext h))).trans (map_zero _)

theorem th_embedBlk (n : ℕ) (b : Blk K.D n) : K.th n ((c).embedBlk n b) = jc (K.N n) (K.U n b) := by
  have h1 : ∀ j : Fin (K.N n + 1 + 1), (c).slot n ((c).embedBlk n b) j =
      if (j : ℕ) = 0 ∨ (j : ℕ) = K.N n + 1 then ((Real.sqrt 2)⁻¹ : ℂ) • b else 0 := fun j =>
    congrArg (fun x : PiLp 2 (fun _ : Fin ((c).D (n + 1)) => Blk K.D n) => x j)
      (((c).slot n).apply_symm_apply _)
  refine Cop.ext fun j => ?_
  refine (tA n _ j).trans ((congrArg (K.U n) (h1 j)).trans ?_)
  by_cases h0 : j = 0
  · rw [h0, jc_zero]
    exact (congrArg (K.U n) (ite_eq_left (Or.inl rfl))).trans ((K.U n).map_smul _ _)
  · by_cases h2 : j = Fin.last (K.N n + 1)
    · rw [h2, jc_last]
      exact (congrArg (K.U n) (ite_eq_left (Or.inr rfl))).trans ((K.U n).map_smul _ _)
    · rw [jc_mid _ h0 h2]
      refine (congrArg (K.U n) (ite_eq_right ?_)).trans (map_zero _)
      rintro (h | h)
      · exact h0 (Fin.ext h)
      · exact h2 (Fin.ext h)

/-- `U_{n+1}` on the embedded vectors. -/
theorem U_embedBlk (n : ℕ) (b : Blk K.D n) : K.U (n + 1) ((c).embedBlk n b) = K.V n (jc (K.N n) (K.U n b)) := by
  rw [← K.th_embedBlk (η := η) (J := J) (hat := hat) (A := A)]
  exact ((K.V n).apply_symm_apply _).symm

/-- `HasP7`. -/
theorem data_P7 (htr : ∀ n, Transfer (K.W n)) : (c).HasP7 := by
  intro n _
  have hv0 : (K.L n).v () ≠ 0 := by
    have h1 := (K.L n).lev.li.ne_zero ((), (⟨0, (K.L n).lev.pos⟩ : Fin (K.L n).d))
    exact h1
  have hran : ∀ x : Blk K.D (n + 1), (∃ y, K.W n y = K.th n x) → x ∈ Set.range ((c).T (n + 1)) := by
    rintro x ⟨y, hy⟩
    refine ⟨(K.th n).symm y, (K.th n).injective ?_⟩
    rw [th_T, LinearIsometryEquiv.apply_symm_apply, hy]
  refine ⟨fun b => hran _ ?_, ?_, K.cyc (η := η) (J := J) (hat := hat) (A := A) n, ?_⟩
  · obtain ⟨q, ⟨p, hp⟩, hq⟩ := htr n (emb 0 ((K.L n).v ())) (K.U n b) (by rwa [emb_self])
    have hB : Fintype.card (Unit × Bool) = 1 + 1 := rfl
    refine ⟨aeval (K.W n) (X * p) (emb 0 ((K.L n).v ())), ?_⟩
    rw [th_slotVec_last, ← hq, hp, hB, pow_succ, pow_one, mul_assoc, map_mul (aeval (K.W n)) X (X * p), aeval_X]
    rfl
  · rintro _ ⟨x, rfl⟩
    refine hran _ ?_
    rw [th_slotVec, U_T]
    have hspan := (K.L n).lev.span (Submodule.mem_top (x := K.U n x))
    generalize K.U n x = w at hspan ⊢
    have hadd : ∀ y z : (K.L n).E, (emb 0 (y + z) : Cop (K.L n).E (K.N n + 1)) = emb 0 y + emb 0 z := fun y z =>
      Cop.ext fun j => by
        change _ = emb 0 y j + emb 0 z j
        by_cases hj : j = 0
        · rw [hj, emb_self, emb_self, emb_self]
        · rw [emb_ne hj, emb_ne hj, emb_ne hj, add_zero]
    have hsmul : ∀ (r : ℂ) (y : (K.L n).E), (emb 0 (r • y) : Cop (K.L n).E (K.N n + 1)) = r • emb 0 y := fun r y =>
      Cop.ext fun j => by
        change _ = r • emb 0 y j
        by_cases hj : j = 0
        · rw [hj, emb_self, emb_self]
        · rw [emb_ne hj, emb_ne hj, smul_zero]
    have hzero : (emb 0 (0 : (K.L n).E) : Cop (K.L n).E (K.N n + 1)) = 0 := by
      have h1 := hsmul 0 0
      rwa [zero_smul, zero_smul] at h1
    induction hspan using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨_, l⟩, rfl⟩ := hy
      have hev : ∀ r, evec (K.L n).S (K.τ n) (K.a n) (K.N n + 1) ((K.L n).v ()) r 0 =
          emb 0 (((K.L n).S ^ r) ((K.L n).v ())) := fun r => Cop.ext fun j => by
        change (xop (K.L n).S (K.N n + 1) ^ r) (emb 0 ((K.L n).v ())) j = _
        rw [xop_pow_apply]
        by_cases hj : j = 0
        · rw [hj, emb_self, emb_self]
        · rw [emb_ne hj, emb_ne hj, map_zero]
      change ∃ z, K.W n z = emb 0 ((K.L n).S (((K.L n).S ^ (l : ℕ)) ((K.L n).v ())))
      rw [← pow_succ_apply]
      rcases Nat.lt_or_ge ((l : ℕ) + 1) (K.L n).d with h1 | h1
      · exact ⟨_, ((K.stepOp n).chain l 0 h1 (Nat.zero_le _)).trans (hev _)⟩
      · refine ⟨0, ?_⟩
        rw [pow_apply_eq_zero (K.L n).lev.pow h1, hzero, map_zero]
    | zero => exact ⟨0, by rw [map_zero, map_zero, hzero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', hy'⟩ := hy
      obtain ⟨z', hz'⟩ := hz
      exact ⟨y' + z', by rw [map_add, map_add, hy', hz', hadd]⟩
    | smul r y _ hy =>
      obtain ⟨y', hy'⟩ := hy
      exact ⟨r • y', by rw [map_smul, map_smul, hy', hsmul]⟩
  · rintro ⟨x, hx⟩
    have hd := (K.L (n + 1)).lev.pos
    have h1 : (K.L (n + 1)).S (K.U (n + 1) x) = (K.L (n + 1)).v () := by
      rw [← K.U_T (η := η) (J := J) (hat := hat) (A := A), hx]
      exact K.U_cyc (η := η) (J := J) (hat := hat) (A := A) (n + 1)
    refine (K.L (n + 1)).lev.li.ne_zero ((), ⟨(K.L (n + 1)).d - 1, by omega⟩) ?_
    change ((K.L (n + 1)).S ^ ((K.L (n + 1)).d - 1)) ((K.L (n + 1)).v ()) = 0
    rw [← h1, ← clm_mul_apply, ← pow_succ, Nat.sub_add_cancel hd, (K.L (n + 1)).lev.pow]
    rfl

theorem U_adjoint (n : ℕ) (x : Blk K.D n) :
    K.U n (ContinuousLinearMap.adjoint ((c).T n) x) = adj (K.L n).S (K.U n x) := by
  refine ext_inner_left ℂ fun y => ?_
  obtain ⟨y, rfl⟩ := (K.U n).surjective y
  rw [inner_adj, (K.U n).inner_map_map, ContinuousLinearMap.adjoint_inner_right, ← (K.U n).inner_map_map, U_T]

theorem U_adjoint_pow (n k : ℕ) (x : Blk K.D n) :
    K.U n ((ContinuousLinearMap.adjoint ((c).T n) ^ k) x) = (adj (K.L n).S ^ k) (K.U n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_apply, pow_succ_apply, U_adjoint, ih]

end Chain

/-! ### The data of a sequence of states -/

/-- A sequence of states. -/
structure Run (ρ : ℕ → ℝ) where
  s : ℕ → St
  o : ℕ → Choice
  V : ∀ n, Cop (s n).L.E ((o n).N + 1) ≃ₗᵢ[ℂ] (s (n + 1)).L.E
  zero : s 0 = st0
  next : ∀ n, Next ρ n (s n) (s (n + 1)) (o n) (V n)

namespace Run

variable {ρ : ℕ → ℝ} (R : Run ρ)

/-- The sequence of steps. -/
noncomputable abbrev K : Chain where
  L n := (R.s n).L
  N n := (R.o n).N
  V := R.V
  τ n := (R.o n).τ
  ε n := (R.o n).ε
  a n := (R.o n).a
  d_zero := by rw [R.zero]; rfl
  S_zero := by rw [R.zero]; rfl
  norm_v_zero := by rw [R.zero]; exact (norm_one : ‖(1 : ℂ)‖ = 1)
  d_succ n := (R.next n).d_eq
  v_succ n := (R.next n).v_eq
  τ_pos n := (R.next n).τ_pos
  τ_le n := (R.next n).τ_le
  ε_pos n := (R.next n).ε_pos
  N_pos n := (R.next n).N_pos
  nodes n := (R.next n).nodes
  step n := by
    obtain ⟨W, h1, -, h2⟩ := (R.next n).step
    exact ⟨W, h1, h2⟩

theorem transfer (n : ℕ) : Transfer (R.K.W n) := by
  obtain ⟨W, -, h1, h2⟩ := (R.next n).step
  have h3 : R.K.W n = W := ContinuousLinearMap.ext fun x => (R.V n).injective ((R.K.S_V n x).symm.trans (h2 x))
  rw [h3]
  exact h1

/-- The sequence with the properties for transitivity. -/
noncomputable abbrev tw : Tw where
  L n := (R.s n).L
  lam n := (R.s n).lam
  K n := ⟨(R.o n).N, (R.V n).toLinearIsometry⟩
  good n := (R.next n).good
  lam_zero_pos := (R.s 0).lam_pos
  lam_zero_le := (R.s 0).lam_le

theorem exists_em : Nonempty (Em R.tw ell2) := by
  obtain ⟨ι, h1, h2⟩ := exists_embedding (fun n => (R.s n).L.E) (fun n => R.tw.J n)
    (fun n => by
      have hd := (R.s n).L.lev.pos
      rw [(R.s n).L.lev.finrank, (R.s (n + 1)).L.lev.finrank, Fintype.card_unit, one_mul, one_mul, (R.next n).d_eq]
      nlinarith)
    (by
      rw [(R.s 0).L.lev.finrank, Fintype.card_unit, one_mul]
      exact (R.s 0).L.lev.pos)
  exact ⟨⟨ι, h1, h2⟩⟩

/-- The isometries into `ℓ²`. -/
noncomputable def e : Em R.tw ell2 := R.exists_em.some

/-- `U_n B U_n^*`. -/
noncomputable def cn (n : ℕ) (B : Blk R.K.D n →L[ℂ] Blk R.K.D n) : (R.s n).L.E →L[ℂ] (R.s n).L.E :=
  (R.K.U n).toContinuousLinearEquiv.toContinuousLinearMap ∘L B ∘L
    (R.K.U n).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem cn_U (n : ℕ) (B : Blk R.K.D n →L[ℂ] Blk R.K.D n) (x : Blk R.K.D n) : R.cn n B (R.K.U n x) = R.K.U n (B x) :=
  congrArg (fun y => R.K.U n (B y)) ((R.K.U n).symm_apply_apply x)

theorem norm_cn (n : ℕ) (B : Blk R.K.D n →L[ℂ] Blk R.K.D n) : ‖R.cn n B‖ = ‖B‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_)
  · obtain ⟨y, rfl⟩ := (R.K.U n).surjective x
    rw [cn_U]
    refine ((R.K.U n).norm_map _).trans_le ((B.le_opNorm y).trans_eq ?_)
    exact congrArg (‖B‖ * ·) ((R.K.U n).norm_map y).symm
  · have h1 := (R.cn n B).le_opNorm (R.K.U n x)
    rw [cn_U] at h1
    exact ((R.K.U n).norm_map (B x)).symm.trans_le (h1.trans_eq (congrArg (_ * ·) ((R.K.U n).norm_map x)))

/-- `J_n = ι_n U_n`. -/
noncomputable def J (n : ℕ) : Blk R.K.D n →ₗᵢ[ℂ] ell2 := (R.e.ι n).comp (R.K.U n).toLinearIsometry

theorem J_apply (n : ℕ) (x : Blk R.K.D n) : R.J n x = R.e.ι n (R.K.U n x) := rfl

/-- `hat n` on the operators on `K_n`. -/
noncomputable def hat (n : ℕ) : (Blk R.K.D n →L[ℂ] Blk R.K.D n) →ₐ[ℂ] (ell2 →L[ℂ] ell2) :=
  AlgHom.ofLinearMap
    { toFun := fun B => R.e.hat n (R.cn n B)
      map_add' := fun B B' => by
        rw [← R.e.hat_add]
        congr 1
        exact ContinuousLinearMap.ext fun x => (R.K.U n).map_add _ _
      map_smul' := fun r B => by
        rw [RingHom.id_apply, ← R.e.hat_smul]
        congr 1
        exact ContinuousLinearMap.ext fun x => (R.K.U n).map_smul _ _ }
    (by
      have h1 : R.cn n 1 = 1 := ContinuousLinearMap.ext fun x => (R.K.U n).apply_symm_apply x
      change R.e.hat n (R.cn n 1) = 1
      rw [h1]
      exact R.e.hat_one n)
    (fun B B' => by
      have h1 : R.cn n (B * B') = R.cn n B * R.cn n B' := ContinuousLinearMap.ext fun x =>
        congrArg (fun y => R.K.U n (B y)) ((R.K.U n).symm_apply_apply _).symm
      change R.e.hat n (R.cn n (B * B')) = _
      rw [h1]
      exact R.e.hat_mul n _ _)

theorem hat_apply (n : ℕ) (B : Blk R.K.D n →L[ℂ] Blk R.K.D n) : R.hat n B = R.e.hat n (R.cn n B) := rfl

/-- The numbers `η_n = 2^{-(n+2)}`; the sum over `n ≥ 2` is `1/8`. -/
noncomputable def et (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 2)

theorem et_pos (n : ℕ) : 0 < et n := by
  unfold et
  positivity

theorem summable_et : Summable fun n => et (n + 2) := by
  refine ((summable_geometric_two).mul_left ((1 / 2 : ℝ) ^ 4)).congr fun n => ?_
  rw [et, ← pow_add]
  congr 1
  omega

theorem tsum_et : ∑' n, et (n + 2) ≤ 1 / 8 := by
  have h1 : ∑' n, et (n + 2) = (1 / 2 : ℝ) ^ 4 * 2 := by
    have h2 : (1 / 2 : ℝ) ^ 4 * 2 = (1 / 2 : ℝ) ^ 4 * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := by rw [tsum_geometric_two]
    rw [h2, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [et, ← pow_add]
    congr 1
    omega
  refine h1.le.trans ?_
  norm_num

/-- The data. -/
noncomputable abbrev c : A5Data := R.K.data et R.J R.hat R.e.T

theorem cn_T (n : ℕ) : R.cn n (R.c.T n) = (R.s n).L.S := ContinuousLinearMap.ext fun x => by
  obtain ⟨y, rfl⟩ := (R.K.U n).surjective x
  rw [cn_U]
  exact R.K.U_T n y

theorem near (n : ℕ) : ‖(R.s (n + 1)).L.S - gam (R.V n).toLinearIsometry (R.s n).L.S‖ ≤ (R.o n).τ := by
  have h1 : (R.s (n + 1)).L.S - gam (R.V n).toLinearIsometry (R.s n).L.S =
      cj (R.V n).toLinearIsometry (R.K.W n - xop (R.s n).L.S ((R.o n).N + 1)) := by
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (R.V n).surjective y
    refine Eq.trans ?_ (cj_apply_map (R.V n).toLinearIsometry _ x).symm
    have h2 := cj_apply_map (R.V n).toLinearIsometry (xop (R.s n).L.S ((R.o n).N + 1)) x
    have h3 := R.K.S_V n x
    rw [sub_apply, sub_apply, map_sub]
    exact congrArg₂ (· - ·) h3 h2
  rw [h1]
  exact (norm_cj_le _ _).trans (R.K.stepOp n).near

theorem τ_half (n : ℕ) : (R.o (n + 1)).τ ≤ (R.o n).τ / 2 := by
  have h1 := (R.next (n + 1)).bounds.half
  rwa [(R.next n).τ_eq] at h1

theorem blockDim (n : ℕ) : blockDim R.c.D n = (R.s n).L.d := R.K.blockDim_eq n

theorem norm_T_pow (n k : ℕ) : ‖R.c.T n ^ k‖ = ‖(R.s n).L.S ^ k‖ := R.K.norm_T_pow n k

theorem nil (n : ℕ) : R.c.T n ^ _root_.ISP.blockDim R.c.D n = 0 ∧
    ∀ k < _root_.ISP.blockDim R.c.D n, R.c.T n ^ k ≠ 0 := by
  have h1 := R.K.data_nil (η := et) (J := R.J) (hat := R.hat) (A := R.e.T) n
  exact h1

set_option maxRecDepth 4000 in
theorem p3 (n : ℕ) : ‖R.c.yOp n‖ ≤ 2 ∧ ‖R.c.yOp n ^ 2 - R.c.zOp n ^ 2‖ ≤ 6 * R.c.τ (n + 1) := by
  have h1 := R.K.data_P3 (η := et) (J := R.J) (hat := R.hat) (A := R.e.T) n
  exact h1

/-- `IsA5Construction` from its clauses, for a variable `c`. -/
theorem isA5_of {c : A5Data} (hD : ∀ n, 1 ≤ n → 3 ≤ c.D n)
    (hnil : ∀ n, c.T n ^ _root_.ISP.blockDim c.D n = 0 ∧ ∀ k < _root_.ISP.blockDim c.D n, c.T n ^ k ≠ 0)
    (hP1 : ∀ n, 0 < c.ε (n + 1) ∧ c.T (n + 1) ^ _root_.ISP.blockDim c.D n = (c.ε (n + 1) : ℂ) • c.yOp n)
    (hP2 : ∀ n, ‖c.T (n + 1) - c.xOp n‖ ≤ c.τ (n + 1)) (hT : ∀ n, ‖c.T n‖ ≤ 1)
    (hP3 : ∀ n, ‖c.yOp n‖ ≤ 2 ∧ ‖c.yOp n ^ 2 - c.zOp n ^ 2‖ ≤ 6 * c.τ (n + 1))
    (hJ : ∀ n b, c.J (n + 1) (c.embedBlk n b) = c.J n b)
    (hhat : ∀ n (B : Blk c.D n →L[ℂ] Blk c.D n), ‖c.hat n B‖ = ‖B‖ ∧ ∀ b, c.hat n B (c.J n b) = c.J n (B b))
    (hA : ‖c.A‖ ≤ 1) (hAT : ∀ n, ‖c.A - c.hat n (c.T n)‖ ≤ 2 * c.τ (n + 1)) (hη : ∀ n, 0 < c.η n)
    (hη1 : Summable fun n => c.η (n + 2)) (hη2 : ∑' n, c.η (n + 2) ≤ 1 / 8)
    (hS : ∀ m k, 1 ≤ k → k < _root_.ISP.blockDim c.D m →
      c.τ (m + 1) * (4 * _root_.ISP.blockDim c.D m + 6) ≤ c.η (m + 1) * ‖c.T m ^ k‖) : IsA5Construction c := by
  refine ⟨hD, fun n _ => hnil n, fun n _ => hP1 n, fun n _ => hP2 n, fun n _ => hT n, fun n _ => hP3 n, fun n _ => hJ n,
    fun n _ => hhat n, hA, fun n _ => hAT n, fun n _ => hη n, hη1, hη2, fun n k hn hk hkd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hS m k hk hkd

set_option maxRecDepth 4000 in
theorem isA5 : IsA5Construction R.c := by
  have hD := R.K.data_D (η := et) (J := R.J) (hat := R.hat) (A := R.e.T)
  have hP1 := R.K.data_P1 (η := et) (J := R.J) (hat := R.hat) (A := R.e.T)
  have hP2 := R.K.data_P2 (η := et) (J := R.J) (hat := R.hat) (A := R.e.T)
  have hT := R.K.data_norm_T (η := et) (J := R.J) (hat := R.hat) (A := R.e.T)
  refine isA5_of (c := R.c) hD R.nil hP1 hP2 hT R.p3 (fun n b => ?_) (fun n B => ⟨?_, fun b => ?_⟩) R.e.norm_T_le
    (fun n => ?_) et_pos summable_et tsum_et (fun m k hk hkd => ?_)
  · refine (congrArg (R.e.ι (n + 1)) (R.K.U_embedBlk n b)).trans ?_
    exact R.e.ι_J n (R.K.U n b)
  · exact (R.e.norm_hat n _).trans (R.norm_cn n B)
  · refine (R.e.hat_self n (R.cn n B) (R.K.U n b)).trans ?_
    rw [cn_U]
    rfl
  · have h1 := R.e.norm_T_sub_le_two (t := fun n => (R.o n).τ) (fun n => (R.next n).τ_pos.le) R.near R.τ_half n
    change ‖R.e.T - R.e.hat n (R.cn n (R.c.T n))‖ ≤ 2 * (R.o n).τ
    rw [cn_T]
    exact h1
  · have h1 := (R.next m).bounds.sep k hk (hkd.trans_eq (R.blockDim m))
    have hc : ((_root_.ISP.blockDim R.c.D m : ℕ) : ℝ) = (R.s m).L.d := congrArg Nat.cast (R.blockDim m)
    rw [hc, R.norm_T_pow]
    exact h1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))

theorem satisfiesQ : R.c.SatisfiesQ := fun n _ => by
  have h1 := (R.next n).bounds.sum
  have h2 : ∑ k ∈ Finset.range (_root_.ISP.blockDim R.c.D n), (n : ℝ) ^ (k + 1) * ‖R.c.T n ^ k‖ =
      ∑ k ∈ Finset.range (R.s n).L.d, (n : ℝ) ^ (k + 1) * ‖(R.s n).L.S ^ k‖ :=
    Finset.sum_congr (congrArg Finset.range (R.blockDim n)) fun k _ => by rw [R.norm_T_pow]
  rw [h2]
  exact h1

theorem hasP7 : R.c.HasP7 := R.K.data_P7 R.transfer

theorem hasP7Jordan : R.c.HasP7Jordan := R.K.data_jordan

theorem isTransitive : IsTransitive R.c.A := R.e.isTransitive

/-! ### The vectors and the scaling -/

/-- The vector `u ∈ K_1`. -/
noncomputable def u : Blk R.c.D 1 := (R.K.U 1).symm (R.s 1).u

/-- The vector `v ∈ K_1`. -/
noncomputable def v : Blk R.c.D 1 := (R.K.U 1).symm (R.s 1).w

theorem U_iter {x : Blk R.c.D 1} {y : ∀ n, (R.s n).L.E} (h0 : R.K.U 1 x = y 1)
    (h : ∀ n, 1 ≤ n → y (n + 1) = R.V n (jc (R.o n).N (y n))) (k : ℕ) :
    R.K.U (k + 1) (R.c.iterEmbed k x) = y (k + 1) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    refine (R.K.U_embedBlk (k + 1) _).trans ?_
    rw [ih, h (k + 1) (Nat.succ_pos k)]

theorem U_u (k : ℕ) : R.K.U (k + 1) (R.c.iterEmbed k R.u) = (R.s (k + 1)).u :=
  R.U_iter (y := fun n => (R.s n).u) ((R.K.U 1).apply_symm_apply _) (fun n hn => (R.next n).u_succ hn) k

theorem U_v (k : ℕ) : R.K.U (k + 1) (R.c.iterEmbed k R.v) = (R.s (k + 1)).w :=
  R.U_iter (y := fun n => (R.s n).w) ((R.K.U 1).apply_symm_apply _) (fun n hn => (R.next n).w_succ hn) k

theorem norm_u (k : ℕ) : ‖(R.s (k + 1)).u‖ = ‖R.u‖ := by
  induction k with
  | zero => exact ((R.K.U 1).symm.norm_map _).symm
  | succ k ih => rw [← ih, (R.next (k + 1)).u_succ (Nat.succ_pos k), (R.V (k + 1)).norm_map, norm_jc]

theorem norm_v (k : ℕ) : ‖(R.s (k + 1)).w‖ = ‖R.v‖ := by
  induction k with
  | zero => exact ((R.K.U 1).symm.norm_map _).symm
  | succ k ih => rw [← ih, (R.next (k + 1)).w_succ (Nat.succ_pos k), (R.V (k + 1)).norm_map, norm_jc]

theorem β_eq (k : ℕ) : (R.s (k + 1)).β = (R.s 1).β := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← ih, (R.next (k + 1)).β_succ (Nat.succ_pos k)]

theorem mSeq_eq (k : ℕ) : mSeq R.c.D (k + 1) = (R.s (k + 1)).m := by
  induction k with
  | zero => exact ((R.next 0).m_zero rfl).symm
  | succ k ih =>
    rw [(R.next (k + 1)).m_succ (Nat.succ_pos k), ← ih, ← R.blockDim (k + 1)]
    rfl

theorem u_notMem : R.u ∉ Set.range (R.c.T 1) := by
  rintro ⟨x, hx⟩
  refine (R.next 0).u_zero rfl ⟨R.K.U 1 x, ?_⟩
  refine (R.K.U_T (η := et) (J := R.J) (hat := R.hat) (A := R.e.T) 1 x).symm.trans ?_
  rw [hx]
  exact (R.K.U 1).apply_symm_apply _

theorem v_notMem : R.v ∉ LinearMap.range (ContinuousLinearMap.adjoint (R.c.T 1) : Blk R.c.D 1 →ₗ[ℂ] Blk R.c.D 1) := by
  rintro ⟨x, hx⟩
  refine (R.next 0).w_zero rfl ⟨R.K.U 1 x, ?_⟩
  refine (R.K.U_adjoint (η := et) (J := R.J) (hat := R.hat) (A := R.e.T) 1 x).symm.trans ?_
  exact (congrArg (R.K.U 1) hx).trans ((R.K.U 1).apply_symm_apply _)

/-! ### The test vectors -/

theorem mem_testE (k : ℕ) (ψ : Blk R.c.D (k + 1)) :
    ψ ∈ R.c.testSet R.u k 1 ↔ R.K.U (k + 1) ψ ∈ testE (R.s (k + 1)).L.S (R.s (k + 1)).m (R.s (k + 1)).u := by
  have hp : ∀ j x, R.K.U (k + 1) ((R.c.T (k + 1) ^ j) x) = ((R.s (k + 1)).L.S ^ j) (R.K.U (k + 1) x) := fun j x =>
    R.K.U_T_pow (k + 1) j x
  have hi : ∀ j, inner ℂ (R.K.U (k + 1) ψ) (((R.s (k + 1)).L.S ^ j) (R.s (k + 1)).u) =
      inner ℂ ψ ((R.c.T (k + 1) ^ j) (R.c.iterEmbed k R.u)) := fun j => by
    rw [← R.U_u k, ← hp]
    exact (R.K.U (k + 1)).inner_map_map _ _
  change ((∀ w, inner ℂ ψ ((R.c.T (k + 1) ^ mSeq R.c.D (k + 1)) w) = 0) ∧ ∀ j < mSeq R.c.D (k + 1), _ = _) ↔ _
  rw [R.mSeq_eq k, R.norm_T_pow]
  refine and_congr ⟨fun h x => ?_, fun h x => ?_⟩ (forall₂_congr fun j _ => by rw [hi j])
  · obtain ⟨y, rfl⟩ := (R.K.U (k + 1)).surjective x
    refine Eq.trans ?_ (h y)
    refine (congrArg (inner ℂ _) (hp _ y).symm).trans ?_
    exact (R.K.U (k + 1)).inner_map_map _ _
  · refine Eq.trans ?_ (h (R.K.U (k + 1) x))
    refine Eq.trans ?_ (congrArg (inner ℂ _) (hp _ x))
    exact ((R.K.U (k + 1)).inner_map_map _ _).symm

theorem mem_dualE (k : ℕ) (φ : Blk R.c.D (k + 1)) :
    φ ∈ R.c.dualTestSet R.v k 1 ↔ R.K.U (k + 1) φ ∈ dualE (R.s (k + 1)).L.S (R.s (k + 1)).m (R.s (k + 1)).w := by
  have hp : R.K.U (k + 1) ((R.c.T (k + 1) ^ (R.s (k + 1)).m) φ) =
      ((R.s (k + 1)).L.S ^ (R.s (k + 1)).m) (R.K.U (k + 1) φ) :=
    R.K.U_T_pow (k + 1) _ φ
  have hi : ∀ j, inner ℂ (R.K.U (k + 1) φ) ((adj (R.s (k + 1)).L.S ^ j) (R.s (k + 1)).w) =
      inner ℂ φ ((ContinuousLinearMap.adjoint (R.c.T (k + 1)) ^ j) (R.c.iterEmbed k R.v)) := fun j => by
    rw [← R.U_v k]
    refine (congrArg (inner ℂ _) (R.K.U_adjoint_pow (η := et) (J := R.J) (hat := R.hat)
      (A := R.e.T) (k + 1) j _).symm).trans ?_
    exact (R.K.U (k + 1)).inner_map_map _ _
  change ((R.c.T (k + 1) ^ mSeq R.c.D (k + 1)) φ = 0 ∧ ∀ j < mSeq R.c.D (k + 1), _ = _) ↔ _
  rw [R.mSeq_eq k, R.norm_T_pow]
  refine and_congr ?_ (forall₂_congr fun j _ => by rw [hi j])
  rw [← hp]
  exact ((R.K.U (k + 1)).map_eq_zero_iff).symm

theorem M_mono {n m : ℕ} (h : n ≤ m) : (R.s n).M ≤ (R.s m).M := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (R.next m).M_le

theorem image_singleton {k : ℕ} {A : Set (Blk R.c.D (k + 1))} {B : Set (R.s (k + 1)).L.E}
    (h : ∀ ψ, ψ ∈ A ↔ R.K.U (k + 1) ψ ∈ B) {ψ₁ : Blk R.c.D (k + 1)} (hA : A = {ψ₁}) : B = {R.K.U (k + 1) ψ₁} := by
  refine Set.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (R.K.U (k + 1)).surjective x
  rw [← h, hA, Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ((R.K.U (k + 1)).injective.eq_iff).symm

theorem norm_test_le {k : ℕ} (hk : 1 ≤ k) {ψ : Blk R.c.D (k + 1)} (hψ : ψ ∈ R.c.testSet R.u k 1) :
    ‖ψ‖ ≤ (R.s (k + 1)).M := by
  obtain ⟨ψ₁, h1, -⟩ := (testvectors R.c R.u R.isA5 R.hasP7 R.u_notMem).2 k hk
  have h2 := norm_le_supNorm (R.image_singleton (R.mem_testE k) h1) ((R.mem_testE k ψ).1 hψ)
  exact ((R.K.U (k + 1)).norm_map ψ).symm.trans_le (h2.trans (R.next k).M_test)

theorem norm_dual_le {k : ℕ} (hk : 1 ≤ k) {φ : Blk R.c.D (k + 1)} (hφ : φ ∈ R.c.dualTestSet R.v k 1) :
    ‖φ‖ ≤ (R.s (k + 1)).M := by
  obtain ⟨φ₁, h1, -⟩ := dual_testvectors R.c R.v R.isA5 R.hasP7Jordan R.v_notMem k hk
  have h2 := norm_le_supNorm (R.image_singleton (R.mem_dualE k) h1) ((R.mem_dualE k φ).1 hφ)
  exact ((R.K.U (k + 1)).norm_map φ).symm.trans_le (h2.trans (R.next k).M_dual)

/-- The number `η'` satisfies the condition on the test vectors. -/
theorem eta_mul_le (j : ℕ) {b r : ℝ} (hb : b = ‖R.u‖ ∨ b = ‖R.v‖) (hr0 : 0 ≤ r) (hr : r ≤ (R.s (j + 1)).M) :
    (R.s (j + 1)).eta (j + 1) * (1 + (1 + b) * r) ≤ (1 / 2 : ℝ) ^ (j + 2) := by
  have hu := norm_nonneg R.u
  have hv := norm_nonneg R.v
  have hM := (R.s (j + 1)).M_nonneg
  have hb0 : 0 ≤ b := by rcases hb with rfl | rfl <;> assumption
  have hb1 : b ≤ ‖R.u‖ + ‖R.v‖ := by rcases hb with rfl | rfl <;> linarith
  have h1 : (R.s (j + 1)).eta (j + 1) ≤
      (1 / 2 : ℝ) ^ (j + 1 + 1) / (1 + (1 + ‖R.u‖ + ‖R.v‖) * (R.s (j + 1)).M) := by
    rw [← R.norm_u j, ← R.norm_v j]
    exact min_le_right _ _
  have h2 : 1 + (1 + b) * r ≤ 1 + (1 + ‖R.u‖ + ‖R.v‖) * (R.s (j + 1)).M := by
    have := mul_le_mul (show 1 + b ≤ 1 + ‖R.u‖ + ‖R.v‖ by linarith) hr hr0 (by linarith)
    linarith
  have h3 : 0 < 1 + (1 + ‖R.u‖ + ‖R.v‖) * (R.s (j + 1)).M := by positivity
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (le_of_eq ?_)
  exact div_mul_cancel₀ _ h3.ne'

theorem sep_eta (j k : ℕ) (hk : 1 ≤ k) (hkd : k < _root_.ISP.blockDim R.c.D (j + 1)) :
    R.c.τ (j + 1 + 1) * (4 * _root_.ISP.blockDim R.c.D (j + 1) + 6) ≤
      (R.s (j + 1)).eta (j + 1) * ‖R.c.T (j + 1) ^ k‖ := by
  have hc : ((_root_.ISP.blockDim R.c.D (j + 1) : ℕ) : ℝ) = (R.s (j + 1)).L.d := congrArg Nat.cast (R.blockDim (j + 1))
  rw [hc, R.norm_T_pow]
  exact (R.next (j + 1)).bounds.sep k hk (hkd.trans_eq (R.blockDim (j + 1)))

theorem satisfiesSu : R.c.SatisfiesSu R.u := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  refine ⟨(R.s (j + 1)).eta (j + 1), (R.s (j + 1)).eta_pos _, min_le_left _ _, fun n hn hnk ψ hψ => ?_,
    fun i h1 h2 => R.sep_eta j i h1 h2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := R.norm_test_le (show 1 ≤ m by omega) hψ
  have h2 := R.eta_mul_le j (Or.inl rfl) (norm_nonneg ψ) (h1.trans (R.M_mono (by omega)))
  refine h2.trans (le_of_eq ?_)
  rw [one_div, inv_pow]

theorem satisfiesSuStar : R.c.SatisfiesSuStar R.v := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  refine ⟨(R.s (j + 1)).eta (j + 1), (R.s (j + 1)).eta_pos _, min_le_left _ _, fun n φ hn hnk hφ => ?_,
    fun i h1 h2 => R.sep_eta j i h1 h2⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := R.norm_dual_le (show 1 ≤ m by omega) hφ
  have h2 := R.eta_mul_le j (Or.inr rfl) (norm_nonneg φ) (h1.trans (R.M_mono (by omega)))
  refine h2.trans (le_of_eq ?_)
  rw [one_div]

theorem decayParams : R.c.DecayParams (R.s 1).β ρ := by
  refine ⟨fun j h1 h2 => ?_, fun n hn j h1 h2 => ?_, fun n hn j h1 h2 => ?_⟩
  · rw [R.blockDim 1] at h2
    exact (R.next 0).β_zero rfl j h1 h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [R.blockDim] at h1 h2
    have h3 := (R.next (m + 1)).bounds.decay_ε j h1 h2
    rwa [R.β_eq m] at h3
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [R.blockDim] at h2
    have h3 := (R.next (m + 1)).bounds.decay_τ j h1 h2
    rwa [R.β_eq m] at h3

end Run

theorem exists_run {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j) : Nonempty (Run ρ) := by
  obtain ⟨s, o, V, h0, h⟩ := exists_seq hρ
  exact ⟨⟨s, o, V, h0, h⟩⟩

end ISP.A5C

namespace ISP

/-- **The input for Theorems 11.1 and 11.7**: data with the properties that the proofs of this record use exist. -/
theorem A5_dual_exists : stmt_A5_dual_exists := fun ρ hρ => by
  obtain ⟨R⟩ := A5C.exists_run hρ
  exact ⟨R.c, R.u, R.v, (R.s 1).β, R.isA5, R.satisfiesQ, R.isTransitive, R.hasP7, R.hasP7Jordan, R.u_notMem,
    R.satisfiesSu, R.v_notMem, R.satisfiesSuStar, (R.s 1).β_pos, (R.s 1).β_le, R.decayParams⟩

/-- **The input for Theorem 8.4**: data with the properties that the proofs of this record use exist. -/
theorem A5_exists : stmt_A5_exists := fun ρ hρ => by
  obtain ⟨c, u, _, β, h1, h2, h3, h4, -, h5, h6, -, -, h7, h8, h9⟩ := A5_dual_exists ρ hρ
  exact ⟨c, u, β, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end ISP
