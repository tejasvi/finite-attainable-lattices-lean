import ISP.A5A
import ISP.Base41J
import ISP.DualKer
import ISP.LevelEstimateAux

/-!
# From a sequence of steps to data of the form `A5Data`

`Chain`: a sequence of levels with one block, `(E_n, S_n, v_n)`, that starts with `E_0 = ℂ v_0` and `S_0 = 0`, where
`E_{n+1}` is identified with `N_n + 2` copies of `E_n` by a unitary `V_n` and `S_{n+1}` is a next operator in the sense
of `StepOp` (`ISP/A5A.lean`).

The structure `A5Data` (`ISP/Spec10.lean`) uses the spaces `K_n = ℂ^{d_n}`. Since `dim E_n = d_n`, there are unitaries
`U_n : K_n → E_n`; for `n = 0` it maps `1` to `v_0`. No relation between the `U_n` is needed: `T_n = U_n^* S_n U_n`, and
`slot n` is the map `K_{n+1} → E_{n+1} → E_n^{N_n+2} → K_n^{N_n+2}` (`Chain.data`). The unitary
`Θ_n : K_{n+1} → E_n^{N_n+2}` carries `x`, `y_{n+1}`, `T_{n+1}`, `Z_{n+1}^2` and the slot-`0` vectors to the operators
and vectors of the step (`th_xOp`, `th_yOp`, `th_T`, `th_zOp_sq`, `th_slotVec`). This gives, for all choices of `J`,
`hat`, `A` and `η` in the data:

* `data_D`: `D_n ≥ 3` for `n ≥ 1`; `data_nil`: `T_n^{d_n} = 0` and `T_n^k ≠ 0` for `k < d_n`;
* `data_P1`, `data_P2`, `data_norm_T`, `data_P3`: the facts (P1)–(P3) in the form of `IsA5Construction`;
* `data_jordan`: `HasP7Jordan`.

The construction itself is that of [10]; the form used here is the one-block case of the argument of Liu and Guo.
-/

set_option linter.unusedSectionVars false

namespace ISP.A5C

open Base41

/-! ### Norms in one step -/

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S : E →L[ℂ] E}

theorem norm_yop_le {N : ℕ} {τ : ℝ} {a : ℕ → ℂ} (h : Nodes N τ a) (hS : ‖S‖ ≤ 1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) :
    ‖yop S τ a (N + 1)‖ ≤ 2 := by
  have h1 : ‖(dg fun j : Fin (N + 1 + 1) => a j • S)‖ ≤ 1 := norm_dg_le zero_le_one fun j => by
    rw [norm_smul]
    exact (mul_le_mul (h.le_one hτ (Nat.lt_succ_iff.1 j.2)) hS (norm_nonneg _) zero_le_one).trans (one_mul 1).le
  have h2 : ‖(τ : ℂ) • sh E (N + 1)‖ ≤ τ := norm_smul_sh_le hτ0
  refine (norm_add_le _ _).trans ?_
  linarith

/-- `Y` is close to `diag (-S, 0, …, 0, S)`. -/
theorem norm_yop_sub_le {N : ℕ} {τ : ℝ} {a : ℕ → ℂ} (h : Nodes N τ a) (hS : ‖S‖ ≤ 1) (hτ0 : 0 ≤ τ) :
    ‖yop S τ a (N + 1) - dl (N + 1) (-S) S‖ ≤ 2 * τ := by
  have e : yop S τ a (N + 1) - dl (N + 1) (-S) S = (dg fun j : Fin (N + 1 + 1) => a j • S -
      if j = 0 then -S else if j = Fin.last (N + 1) then S else 0) + (τ : ℂ) • sh E (N + 1) := by
    have h1 : (dg fun j : Fin (N + 1 + 1) => a j • S - if j = 0 then -S else if j = Fin.last (N + 1) then S else 0) =
        dg (fun j : Fin (N + 1 + 1) => a j • S) - dl (N + 1) (-S) S := rfl
    rw [h1, yop]
    abel
  have h1 : ‖(dg fun j : Fin (N + 1 + 1) => a j • S - if j = 0 then -S else if j = Fin.last (N + 1) then S else 0)‖ ≤
      τ := by
    refine norm_dg_le hτ0 fun j => ?_
    by_cases hj : j = 0
    · rw [ite_eq_left hj, hj, Fin.val_zero, h.first, neg_smul, one_smul, sub_self, norm_zero]
      exact hτ0
    · rw [ite_eq_right hj]
      by_cases hj' : j = Fin.last (N + 1)
      · rw [ite_eq_left hj', hj', Fin.val_last, h.last, one_smul, sub_self, norm_zero]
        exact hτ0
      · rw [ite_eq_right hj', sub_zero, norm_smul]
        have h3 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
        have h4 : (j : ℕ) < N + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h => hj' (Fin.ext h)
        exact (mul_le_mul (h.mid j h3 (by omega)) hS (norm_nonneg _) hτ0).trans (mul_one τ).le
  have h2 : ‖(τ : ℂ) • sh E (N + 1)‖ ≤ τ := norm_smul_sh_le hτ0
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-- `Y² - diag (S², 0, …, 0, S²)` is small, because the squares of `-1` and `1` are equal. -/
theorem norm_yop_sq_sub_le {N : ℕ} {τ : ℝ} {a : ℕ → ℂ} (h : Nodes N τ a) (hS : ‖S‖ ≤ 1) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) :
    ‖yop S τ a (N + 1) ^ 2 - dl (N + 1) (S ^ 2) (S ^ 2)‖ ≤ 6 * τ := by
  set Y := yop S τ a (N + 1) with hY
  set Z := dl (N + 1) (-S) S with hZ
  have h1 : dl (N + 1) (S ^ 2) (S ^ 2) = Z * Z := by
    rw [hZ]
    unfold dl
    rw [dg_mul]
    congr 1
    funext j
    split_ifs
    · rw [neg_mul_neg, sq]
    · rw [sq]
    · rw [mul_zero]
  have h2 : ‖Z‖ ≤ 1 := norm_dl_le zero_le_one (by rwa [norm_neg]) hS
  have h3 : ‖Y‖ ≤ 2 := norm_yop_le h hS hτ0 hτ
  have h4 : ‖Y - Z‖ ≤ 2 * τ := norm_yop_sub_le h hS hτ0
  have h5 : Y ^ 2 - Z * Z = Y * (Y - Z) + (Y - Z) * Z := by noncomm_ring
  rw [h1, h5]
  refine (norm_add_le _ _).trans ?_
  have h6 : ‖Y * (Y - Z)‖ ≤ 2 * (2 * τ) :=
    (norm_mul_le _ _).trans (mul_le_mul h3 h4 (norm_nonneg _) zero_le_two)
  have h7 : ‖(Y - Z) * Z‖ ≤ 2 * τ * 1 := (norm_mul_le _ _).trans (mul_le_mul h4 h2 (norm_nonneg _) (by positivity))
  linarith

end Norms

/-! ### The slots of `y_{n+1} v` -/

theorem slot_yOp_of_zero (c : A5Data) (n : ℕ) (v : Blk c.D (n + 1)) (j : Fin (c.D (n + 1))) (hj : j.val = 0) :
    c.slot n (c.yOp n v) j = c.u (n + 1) j • c.T n (c.slot n v j) := by
  rw [DualTest.slot_yOp, dite_eq_right (by omega), add_zero]

theorem slot_yOp_of_pos (c : A5Data) (n : ℕ) (v : Blk c.D (n + 1)) (j j' : Fin (c.D (n + 1)))
    (hj : j.val = j'.val + 1) :
    c.slot n (c.yOp n v) j = c.u (n + 1) j • c.T n (c.slot n v j) + (c.τ (n + 1) : ℂ) • c.slot n v j' := by
  have h1 : (⟨j.val - 1, by omega⟩ : Fin (c.D (n + 1))) = j' := Fin.ext (by simp [hj])
  rw [DualTest.slot_yOp, dite_eq_left (by omega), h1]

/-! ### The sequence -/

/-- A sequence of steps. The numbers `τ n`, `ε n` and `a n` belong to the step from `n` to `n + 1`. -/
structure Chain where
  /-- The levels. -/
  L : ℕ → Lv Unit
  /-- The number of copies is `N n + 2`. -/
  N : ℕ → ℕ
  /-- The identification of `E_{n+1}` with the copies of `E_n`. -/
  V : ∀ n, Cop (L n).E (N n + 1) ≃ₗᵢ[ℂ] (L (n + 1)).E
  τ : ℕ → ℝ
  ε : ℕ → ℝ
  a : ℕ → ℕ → ℂ
  d_zero : (L 0).d = 1
  S_zero : (L 0).S = 0
  norm_v_zero : ‖(L 0).v ()‖ = 1
  d_succ : ∀ n, (L (n + 1)).d = (N n + 2) * (L n).d
  v_succ : ∀ n, (L (n + 1)).v () = V n (emb 0 ((L n).v ()))
  τ_pos : ∀ n, 0 < τ n
  τ_le : ∀ n, τ n ≤ 1
  ε_pos : ∀ n, 0 < ε n
  N_pos : ∀ n, 1 ≤ N n
  nodes : ∀ n, Nodes (N n) (τ n) (a n)
  step : ∀ n, ∃ W : Cop (L n).E (N n + 1) →L[ℂ] Cop (L n).E (N n + 1),
    StepOp (L n).S ((L n).v ()) (L n).d (N n) (τ n) (ε n) (a n) W ∧ ∀ x, (L (n + 1)).S (V n x) = V n (W x)

namespace Chain

variable (K : Chain)

/-- The slot numbers `D_{n+1} = N_n + 2`. -/
def D : ℕ → ℕ
  | 0 => 0
  | n + 1 => K.N n + 2

theorem blockDim_eq (n : ℕ) : blockDim K.D n = (K.L n).d := by
  induction n with
  | zero => exact K.d_zero.symm
  | succ n ih => rw [K.d_succ, ← ih, mul_comm]; rfl

theorem finrank_eq (n : ℕ) : Module.finrank ℂ (K.L n).E = blockDim K.D n := by
  rw [(K.L n).lev.finrank, blockDim_eq, Fintype.card_unit, one_mul]

theorem exists_U (n : ℕ) : Nonempty (Blk K.D n ≃ₗᵢ[ℂ] (K.L n).E) :=
  ⟨((stdOrthonormalBasis ℂ (K.L n).E).reindex (finCongr (K.finrank_eq n))).repr.symm⟩

theorem exists_U_zero : ∃ U : Blk K.D 0 ≃ₗᵢ[ℂ] (K.L 0).E,
    U (EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (1 : ℂ)) = (K.L 0).v () := by
  have h0 : (K.L 0).v () ≠ 0 := norm_ne_zero_iff.1 (by rw [K.norm_v_zero]; exact one_ne_zero)
  have h1 : Orthonormal ℂ (fun _ : Fin (blockDim K.D 0) => (K.L 0).v ()) :=
    ⟨fun _ => K.norm_v_zero, fun i j hij => absurd (Subsingleton.elim (α := Fin 1) i j) hij⟩
  have h2 : ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin (blockDim K.D 0) => (K.L 0).v ()) := by
    have h3 := (finrank_eq_one_iff_of_nonzero _ h0).1 (K.finrank_eq 0)
    have : Nonempty (Fin (blockDim K.D 0)) := ⟨⟨0, Nat.zero_lt_one⟩⟩
    rw [Set.range_const, h3]
  refine ⟨(OrthonormalBasis.mk h1 h2).repr.symm, ?_⟩
  rw [OrthonormalBasis.repr_symm_single, OrthonormalBasis.coe_mk]

/-- The unitaries `U_n : K_n → E_n`. -/
noncomputable def U : ∀ n, Blk K.D n ≃ₗᵢ[ℂ] (K.L n).E
  | 0 => Classical.choose K.exists_U_zero
  | n + 1 => (K.exists_U (n + 1)).some

theorem U_zero : K.U 0 (EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (1 : ℂ)) = (K.L 0).v () :=
  Classical.choose_spec K.exists_U_zero

/-- `K_n^{N_n+2} → E_n^{N_n+2}`. -/
noncomputable def cU (n : ℕ) : PiLp 2 (fun _ : Fin (K.D (n + 1)) => Blk K.D n) ≃ₗᵢ[ℂ] Cop (K.L n).E (K.N n + 1) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin (K.N n + 1 + 1) => K.U n

theorem cU_apply (n : ℕ) (x : PiLp 2 (fun _ : Fin (K.D (n + 1)) => Blk K.D n)) (j : Fin (K.N n + 1 + 1)) :
    K.cU n x j = K.U n (x j) := rfl

/-- The unitary `Θ_n : K_{n+1} → E_n^{N_n+2}`. -/
noncomputable def th (n : ℕ) : Blk K.D (n + 1) ≃ₗᵢ[ℂ] Cop (K.L n).E (K.N n + 1) := (K.U (n + 1)).trans (K.V n).symm

/-- The numbers with the index of the level that is reached. -/
def shift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => f n

/-- The data. The entries `η`, `J`, `hat` and `A` are left open. -/
noncomputable abbrev data (η : ℕ → ℝ) (J : ∀ n, Blk K.D n →ₗᵢ[ℂ] ell2)
    (hat : ∀ n, (Blk K.D n →L[ℂ] Blk K.D n) →ₐ[ℂ] (ell2 →L[ℂ] ell2)) (A : ell2 →L[ℂ] ell2) : A5Data where
  D := K.D
  slot n := (K.th n).trans (K.cU n).symm
  T n := (K.U n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L (K.L n).S ∘L
    (K.U n).toContinuousLinearEquiv.toContinuousLinearMap
  τ := shift K.τ
  ε := shift K.ε
  η := η
  u
    | 0 => fun _ => 0
    | n + 1 => fun j => K.a n j
  J := J
  hat := hat
  A := A

section Data

variable {η : ℕ → ℝ} {J : ∀ n, Blk K.D n →ₗᵢ[ℂ] ell2}
  {hat : ∀ n, (Blk K.D n →L[ℂ] Blk K.D n) →ₐ[ℂ] (ell2 →L[ℂ] ell2)} {A : ell2 →L[ℂ] ell2}

local notation "c" => K.data η J hat A

theorem U_T (n : ℕ) (x : Blk K.D n) : K.U n ((c).T n x) = (K.L n).S (K.U n x) :=
  (K.U n).apply_symm_apply _

theorem U_T_pow (n k : ℕ) (x : Blk K.D n) : K.U n (((c).T n ^ k) x) = ((K.L n).S ^ k) (K.U n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_apply, pow_succ_apply, U_T, ih]

/-- The components of `Θ_n x` are the images of the slots of `x`. -/
theorem th_apply (n : ℕ) (x : Blk K.D (n + 1)) (j : Fin (K.N n + 1 + 1)) :
    K.th n x j = K.U n ((c).slot n x j) := by
  have h1 : K.cU n ((c).slot n x) = K.th n x := (K.cU n).apply_symm_apply _
  rw [← h1, cU_apply]

set_option quotPrecheck false in
/-- `th_apply` for the given data. -/
local notation "tA" => Chain.th_apply K (η := η) (J := J) (hat := hat) (A := A)

theorem th_slotVec (n : ℕ) (b : Blk K.D n) : K.th n ((c).slotVec n 0 b) = emb 0 (K.U n b) := by
  refine Cop.ext fun j => ?_
  refine (tA n _ j).trans ((congrArg (K.U n) (DualTest.slot_slotVec c n 0 b j)).trans ?_)
  by_cases hj : j = 0
  · rw [hj, emb_self]
    rfl
  · rw [emb_ne hj]
    exact (congrArg (K.U n) (ite_eq_right fun h : (j : ℕ) = 0 => hj (Fin.ext h))).trans (map_zero _)

theorem th_xOp (n : ℕ) (x : Blk K.D (n + 1)) : K.th n ((c).xOp n x) = xop (K.L n).S (K.N n + 1) (K.th n x) := by
  refine Cop.ext fun j => ?_
  refine (tA n _ j).trans ((congrArg (K.U n) (LevelEst.slot_dg c n _ x j)).trans ?_)
  rw [xop_apply, tA]
  exact K.U_T n _

theorem th_yOp (n : ℕ) (x : Blk K.D (n + 1)) :
    K.th n ((c).yOp n x) = yop (K.L n).S (K.τ n) (K.a n) (K.N n + 1) (K.th n x) := by
  refine Cop.ext fun j => ?_
  have h1 : ∀ (r : ℂ) (y : Blk K.D n), K.U n (r • (c).T n y) = r • (K.L n).S (K.U n y) := fun r y =>
    ((K.U n).map_smul r _).trans (congrArg (r • ·) (K.U_T n y))
  refine Fin.cases ?_ (fun i => ?_) j
  · refine (tA n _ 0).trans ((congrArg (K.U n) (slot_yOp_of_zero c n x (0 : Fin (K.N n + 1 + 1)) rfl)).trans ?_)
    rw [yop_zero, tA]
    exact h1 _ _
  · refine (tA n _ i.succ).trans ((congrArg (K.U n) (slot_yOp_of_pos c n x i.succ i.castSucc rfl)).trans ?_)
    rw [yop_succ, tA, tA]
    exact ((K.U n).map_add _ _).trans (congrArg₂ (· + ·) (h1 _ _) ((K.U n).map_smul _ _))

theorem th_xOp_pow (n k : ℕ) (x : Blk K.D (n + 1)) :
    K.th n (((c).xOp n ^ k) x) = (xop (K.L n).S (K.N n + 1) ^ k) (K.th n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_apply, pow_succ_apply, th_xOp, ih]

theorem th_yOp_pow (n k : ℕ) (x : Blk K.D (n + 1)) :
    K.th n (((c).yOp n ^ k) x) = (yop (K.L n).S (K.τ n) (K.a n) (K.N n + 1) ^ k) (K.th n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_apply, pow_succ_apply, th_yOp, ih]

/-- The operator `W` of the step. -/
noncomputable def W (n : ℕ) : Cop (K.L n).E (K.N n + 1) →L[ℂ] Cop (K.L n).E (K.N n + 1) := Classical.choose (K.step n)

theorem stepOp (n : ℕ) : StepOp (K.L n).S ((K.L n).v ()) (K.L n).d (K.N n) (K.τ n) (K.ε n) (K.a n) (K.W n) :=
  (Classical.choose_spec (K.step n)).1

theorem S_V (n : ℕ) (x : Cop (K.L n).E (K.N n + 1)) : (K.L (n + 1)).S (K.V n x) = K.V n (K.W n x) :=
  (Classical.choose_spec (K.step n)).2 x

theorem th_T (n : ℕ) (x : Blk K.D (n + 1)) : K.th n ((c).T (n + 1) x) = K.W n (K.th n x) := by
  change (K.V n).symm (K.U (n + 1) ((c).T (n + 1) x)) = _
  rw [U_T, LinearIsometryEquiv.symm_apply_eq, ← S_V]
  congr 1
  exact ((K.V n).apply_symm_apply _).symm

theorem th_T_pow (n k : ℕ) (x : Blk K.D (n + 1)) : K.th n (((c).T (n + 1) ^ k) x) = (K.W n ^ k) (K.th n x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ_apply, pow_succ_apply, th_T, ih]

/-- Operators that correspond under `Θ_n` satisfy the same bounds. -/
theorem norm_le_of_th {n : ℕ} {P : Blk K.D (n + 1) →L[ℂ] Blk K.D (n + 1)}
    {Q : Cop (K.L n).E (K.N n + 1) →L[ℂ] Cop (K.L n).E (K.N n + 1)} (h : ∀ x, K.th n (P x) = Q (K.th n x)) {r : ℝ}
    (hr : ‖Q‖ ≤ r) : ‖P‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hr) fun x => ?_
  rw [← (K.th n).norm_map, h, ← (K.th n).norm_map x]
  exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

/-! ### The facts -/

theorem data_D (n : ℕ) (hn : 1 ≤ n) : 3 ≤ (c).D n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := K.N_pos k
  change 3 ≤ K.N k + 2
  omega

theorem data_nil (n : ℕ) : (c).T n ^ blockDim (c).D n = 0 ∧ ∀ k < blockDim (c).D n, (c).T n ^ k ≠ 0 := by
  have hD : blockDim (c).D n = (K.L n).d := K.blockDim_eq n
  refine ⟨(congrArg (fun k => (c).T n ^ k) hD).trans (ContinuousLinearMap.ext fun x => (K.U n).injective ?_),
    fun k hk h0 => ?_⟩
  · rw [U_T_pow, (K.L n).lev.pow]
    exact (map_zero (K.U n)).symm
  · refine (K.L n).lev.li.ne_zero ((), ⟨k, hk.trans_eq hD⟩) ?_
    have h1 := K.U_T_pow (η := η) (J := J) (hat := hat) (A := A) n k ((K.U n).symm ((K.L n).v ()))
    rw [h0, LinearIsometryEquiv.apply_symm_apply] at h1
    exact h1.symm.trans (map_zero (K.U n))

/-- (P2), second part: `‖T_n‖ ≤ 1`. -/
theorem data_norm_T (n : ℕ) : ‖(c).T n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [← (K.U n).norm_map, U_T, ← (K.U n).norm_map x]
  exact ((K.L n).S.le_opNorm _).trans (mul_le_mul_of_nonneg_right (K.L n).lev.norm.le (norm_nonneg _))

/-- (P1): `ε_{n+1} > 0` and `T_{n+1}^{d_n} = ε_{n+1} y_{n+1}`. -/
theorem data_P1 (n : ℕ) : 0 < (c).ε (n + 1) ∧
    (c).T (n + 1) ^ blockDim (c).D n = ((c).ε (n + 1) : ℂ) • (c).yOp n := by
  have hD : blockDim (c).D n = (K.L n).d := K.blockDim_eq n
  refine ⟨K.ε_pos n, (congrArg (fun k => (c).T (n + 1) ^ k) hD).trans
    (ContinuousLinearMap.ext fun x => (K.th n).injective ?_)⟩
  rw [th_T_pow, (K.stepOp n).pow, smul_apply, smul_apply, map_smul, th_yOp]
  rfl

/-- (P2), first part: `‖T_{n+1} - x‖ ≤ τ_{n+1}`; the second part `‖T_n‖ ≤ 1` is `data_norm_T`. -/
theorem data_P2 (n : ℕ) : ‖(c).T (n + 1) - (c).xOp n‖ ≤ (c).τ (n + 1) := by
  refine K.norm_le_of_th (Q := K.W n - xop (K.L n).S (K.N n + 1)) (fun x => ?_) (K.stepOp n).near
  rw [sub_apply, map_sub, th_T, th_xOp, sub_apply]

theorem th_zOp_sq (n : ℕ) (x : Blk K.D (n + 1)) :
    K.th n (((c).zOp n ^ 2) x) = dl (K.N n + 1) ((K.L n).S ^ 2) ((K.L n).S ^ 2) (K.th n x) := by
  have h1 := LevelEst.Q_eq c n (K.data_D (n + 1) (Nat.succ_pos n)) 0
  rw [pow_zero, one_mul, zero_add] at h1
  rw [h1]
  refine Cop.ext fun j => ?_
  refine (tA n _ j).trans
    ((congrArg (K.U n) (LevelEst.slot_dg c n _ x j)).trans ?_)
  have hl : (c).D (n + 1) - 1 = K.N n + 1 := rfl
  rw [hl, dl, dg_apply]
  by_cases h0 : j = 0
  · rw [ite_eq_left h0, ite_eq_left (Or.inl (by rw [h0]; rfl)), tA]
    exact K.U_T_pow n 2 _
  · by_cases h2 : j = Fin.last (K.N n + 1)
    · rw [ite_eq_right h0, ite_eq_left h2, ite_eq_left (Or.inr (by rw [h2]; rfl)), tA]
      exact K.U_T_pow n 2 _
    · rw [ite_eq_right h0, ite_eq_right h2, ite_eq_right, zero_apply, map_zero, zero_apply]
      rintro (h | h)
      · exact h0 (Fin.ext h)
      · exact h2 (Fin.ext h)

/-- (P3): `‖y_{n+1}‖ ≤ 2` and `‖y_{n+1}² - Z_{n+1}²‖ ≤ 6 τ_{n+1}`. -/
theorem data_P3 (n : ℕ) : ‖(c).yOp n‖ ≤ 2 ∧ ‖(c).yOp n ^ 2 - (c).zOp n ^ 2‖ ≤ 6 * (c).τ (n + 1) := by
  have hS := (K.L n).lev.norm.le
  refine ⟨K.norm_le_of_th (K.th_yOp n) (norm_yop_le (K.nodes n) hS (K.τ_pos n).le (K.τ_le n)),
    K.norm_le_of_th (Q := yop (K.L n).S (K.τ n) (K.a n) (K.N n + 1) ^ 2 -
      dl (K.N n + 1) ((K.L n).S ^ 2) ((K.L n).S ^ 2)) (fun x => ?_)
      (norm_yop_sq_sub_le (K.nodes n) hS (K.τ_pos n).le (K.τ_le n))⟩
  rw [sub_apply, map_sub, th_yOp_pow, th_zOp_sq, sub_apply]

/-- The cyclic vectors `e_0 = 1`, `e_{n+1} = [e_n]_0`. -/
noncomputable def cyc : ∀ n, Blk K.D n
  | 0 => EuclideanSpace.single ⟨0, Nat.zero_lt_one⟩ (1 : ℂ)
  | n + 1 => (c).slotVec n 0 (cyc n)

theorem U_cyc (n : ℕ) : K.U n (K.cyc (η := η) (J := J) (hat := hat) (A := A) n) = (K.L n).v () := by
  induction n with
  | zero => exact K.U_zero
  | succ n ih =>
    rw [K.v_succ, ← ih, ← K.th_slotVec (η := η) (J := J) (hat := hat) (A := A)]
    exact ((K.V n).apply_symm_apply _).symm

/-- `HasP7Jordan`. -/
theorem data_jordan : (c).HasP7Jordan := by
  refine ⟨?_, fun n => (K.τ_pos n).ne', (K.ε_pos 0).ne', K.cyc (η := η) (J := J) (hat := hat) (A := A), rfl,
    fun _ => rfl, fun n => ?_⟩
  · refine ContinuousLinearMap.ext fun x => (K.U 0).injective ?_
    rw [U_T, K.S_zero]
    exact (map_zero (K.U 0)).symm
  have hD : blockDim (c).D n = (K.L n).d := K.blockDim_eq n
  have hd := (K.L n).lev.pos
  have hg : ∀ i j, K.th n (((c).xOp n ^ i) (((c).yOp n ^ j)
      ((c).slotVec n 0 (K.cyc (η := η) (J := J) (hat := hat) (A := A) n)))) =
      evec (K.L n).S (K.τ n) (K.a n) (K.N n + 1) ((K.L n).v ()) i j := fun i j => by
    rw [th_xOp_pow, th_yOp_pow, th_slotVec, U_cyc]
    rfl
  have hN : (c).D (n + 1) = K.N n + 2 := rfl
  intro g
  refine ⟨fun i j hi hj => (K.th n).injective ?_, fun j hj => (K.th n).injective ?_,
    (K.th n).injective ?_⟩
  · rw [th_T, hg, hg]
    exact (K.stepOp n).chain i j (hi.trans_eq hD) (by omega)
  · rw [th_T, hg, map_smul, hg]
    exact (K.stepOp n).chain_last _ j (by omega) (by omega)
  · rw [th_T, hg, (K.stepOp n).chain_last _ _ (by omega) (by omega), map_zero]
    have h1 : (c).D (n + 1) - 1 + 1 = K.N n + 2 := rfl
    rw [h1, evec, (K.stepOp n).nil, zero_apply, map_zero, smul_zero]

end Data

end Chain

end ISP.A5C
