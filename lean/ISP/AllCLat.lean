import ISP.AllCCapB
import ISP.AllCRun

/-!
# The closed invariant subspaces of `T` (proof of Theorem 10.1)

`realizes_op`: if the data have the properties `Good`, `TV.Good` and `RunOK`, and `ε_{qp} ≠ 0` whenever `q < p` and `q`
or `p` is an infinite block, then the closed invariant subspaces of `T` are exactly the `H_S`, `S` a down-set.

Let `M` be closed and invariant, `S = {p : H_{↓p} ⊆ M}`, `U` the complement of `S`, and `M' = M ∩ H_U`. Then `M' = 0`:
* If no element of `M'` has a component in an infinite block, then `M' = H_D` for a down-set `D` of `U ∩ Ξ`
  (`run_convex`). For `q ∈ D` there is no infinite block of `U` below `q`, because the couplings are not `0`. So
  `H_{↓q} ⊆ M` and `q ∈ S`, a contradiction.
* Otherwise let `j` be the infinite block with the least number in which some element of `M'` has a component. By
  `capture`, `H_j ⊆ M'`. Let `F` be the infinite blocks of `U ∩ ↓j` that are contained in `M'`, and let `Z` be the rest
  of `U ∩ ↓j`. The image of the vector `v_j` gives an element of `M' ∩ H_Z` without a zero component. If `Z` contains an
  infinite block, then `capture` for `Z` gives a contradiction to the definition of `F`. So `Z ⊆ Ξ`, and
  `H_Z ⊆ M'` by `run_convex`. So `H_{↓j} ⊆ M` and `j ∈ S`, a contradiction.
-/

namespace ISP.AllC

open CountOp DistG57 Dat
open scoped InnerProductSpace

variable {d : Dat} {t : TV}

/-- `H_A`. -/
noncomputable abbrev HS (d : Dat) (A : Set ℕ) : Submodule ℂ (CountSp d.κ) := closedSumSub (countBlockSub d.κ) A

theorem P_self {A : Set ℕ} {x : CountSp d.κ} (hx : ∀ q ∉ A, x q = 0) : (pr d).P A x = x :=
  (lpProjOn_eq_self_iff_mem_closedSumSub d.κ A x).2 (mem_closedSumSub_iff.2 hx)

theorem HS_le {A : Set ℕ} {M : Submodule ℂ (CountSp d.κ)} (hM : IsClosed (M : Set (CountSp d.κ)))
    (h : ∀ q ∈ A, ∀ v, lpIncl d.κ q v ∈ M) : HS d A ≤ M := by
  refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun q hq => ?_) hM
  rintro _ ⟨v, rfl⟩
  exact h q hq v

theorem incl_ne {A : Set ℕ} {p r : ℕ} (hp : p ∈ A) (hr : r ∉ A) (v : blk d.κ p) : lpIncl d.κ p v r = 0 :=
  lpIncl_apply_ne d.κ (by
    rintro rfl
    exact hr hp) v

/-- A component of `T` on one block. -/
theorem op_incl_apply (hd : d.Good) {q p : ℕ} (h : d.ord.lt q p) (y : blk d.κ p) :
    d.op hd (lpIncl d.κ p y) q = d.coup q p y := by
  have hne : q ≠ p := fun h1 => by
    subst h1
    exact @lt_irrefl ℕ d.ord.toPreorder _ h
  have h1 := DFunLike.congr_fun (block_entry hd hne) (lpIncl d.κ p y)
  have h2 : (pr d).P {p} (lpIncl d.κ p y) = lpIncl d.κ p y := P_self fun j hj => lpIncl_apply_ne d.κ hj y
  change (pr d).P {q} (d.op hd ((pr d).P {p} (lpIncl d.κ p y))) = _ at h1
  rw [h2] at h1
  have h3 : (pr d).P {q} (d.op hd (lpIncl d.κ p y)) q = d.op hd (lpIncl d.κ p y) q :=
    lpProjOn_apply_mem d.κ (Set.mem_singleton q) _
  rw [← h3, h1, cop, ite_eq_left h]
  change lpIncl d.κ q (d.coup q p (lpIncl d.κ p y p)) q = _
  rw [lpIncl_apply_self, lpIncl_apply_self]

/-- A vector in the block `p` on which the functional does not vanish. -/
theorem exists_fB_ne (ht : t.Good d) (p : ℕ) : ∃ y : blk d.κ p, fB (d.κ p) (d.v p) y ≠ 0 := by
  rcases Bool.eq_false_or_eq_true (d.κ p) with hp | hp
  · refine ⟨(toEll2 hp).symm (d.v p), ?_⟩
    rw [fB_toEll2 hp, LinearIsometryEquiv.apply_symm_apply]
    exact inner_self_ne_zero.2 (ht.v_ne p hp)
  · refine ⟨(toComplex hp).symm 1, ?_⟩
    rw [fB_uB_false hp]
    exact one_ne_zero

theorem uB_ne (ht : t.Good d) (q : ℕ) : uB (d.κ q) (d.u q) ≠ 0 := fun h => by
  rcases Bool.eq_false_or_eq_true (d.κ q) with hq | hq
  · refine ht.u_ne q hq ?_
    rw [← toEll2_uB hq (d.u q), h, map_zero]
  · have h1 := toComplex_uB hq (d.u q)
    rw [h, map_zero] at h1
    exact zero_ne_one h1

theorem coup_ne (ht : t.Good d) {q p : ℕ} (he : d.e q p ≠ 0) {y : blk d.κ p} (hy : fB (d.κ p) (d.v p) y ≠ 0) :
    d.coup q p y ≠ 0 := by
  rw [coup, smul_apply, ContinuousLinearMap.smulRight_apply]
  exact smul_ne_zero he (smul_ne_zero hy (uB_ne ht q))

section Lattice

variable (hd : d.Good) (ht : t.Good d)

/-- `T` maps `H_A` into `H_B`, where `B` contains all blocks below the blocks in `A`. -/
theorem op_supp {A B : Set ℕ} (hB : ∀ q p, d.ord.le q p → p ∈ A → q ∈ B) {x : CountSp d.κ}
    (hx : ∀ q ∉ A, x q = 0) : ∀ q ∉ B, d.op hd x q = 0 := fun q hq => by
  have h1 := triangular hd A {q} fun k hk p hp hle => hq (by
    rw [Set.mem_singleton_iff.1 hk] at hle
    exact hB q p hle hp)
  have h2 := DFunLike.congr_fun h1 x
  change (pr d).P {q} (d.op hd ((pr d).P A x)) = 0 at h2
  rw [P_self hx] at h2
  have h3 : (pr d).P {q} (d.op hd x) q = d.op hd x q := lpProjOn_apply_mem d.κ (Set.mem_singleton q) _
  rw [← h3, h2]
  rfl

variable {M : Submodule ℂ (CountSp d.κ)} (hM : IsClosed (M : Set (CountSp d.κ))) (hinv : ∀ x ∈ M, d.op hd x ∈ M)

/-- `S = {p : H_{↓p} ⊆ M}`. -/
def capt (M : Submodule ℂ (CountSp d.κ)) : Set ℕ := {p | HS d {q | d.ord.le q p} ≤ M}

theorem capt_lower {M : Submodule ℂ (CountSp d.κ)} {q p : ℕ} (h : d.ord.le q p) (hp : p ∈ capt M) : q ∈ capt M := by
  change HS d {r | d.ord.le r q} ≤ M
  exact le_trans (fun _ hx => mem_closedSumSub_iff.2 fun r hr => mem_closedSumSub_iff.1 hx r fun h1 =>
    hr (d.ord.le_trans _ _ _ h1 h)) hp

include hM in
theorem capt_le : HS d (capt M) ≤ M := HS_le hM fun q hq v => hq (mem_closedSumSub_iff.2 fun _ hr =>
  incl_ne (A := {r | d.ord.le r q}) (d.ord.le_refl q) hr v)

include hM in
/-- `p ∈ S` if the part of `H_{↓p}` outside `S` is contained in `M`. -/
theorem mem_capt {p : ℕ} (h : HS d ({q | d.ord.le q p} \ capt M) ≤ M) : p ∈ capt M := fun x hx => by
  have h1 : (pr d).P (capt M) x + (pr d).P (capt M)ᶜ x = x := lpProjOn_add_compl d.κ _ x
  rw [← h1]
  refine M.add_mem (capt_le hM (lpProjOn_mem_closedSumSub d.κ _ x)) (h (mem_closedSumSub_iff.2 fun q hq => ?_))
  by_cases hqS : q ∈ capt M
  · exact lpProjOn_apply_notMem d.κ (show q ∉ (capt M)ᶜ from fun h => h hqS) _
  · exact (lpProjOn_apply_mem d.κ (show q ∈ (capt M)ᶜ from hqS) x).trans
      (mem_closedSumSub_iff.1 hx q fun h2 => hq ⟨h2, hqS⟩)

/-- `M' = M ∩ H_U`. -/
noncomputable def rest (M : Submodule ℂ (CountSp d.κ)) : Submodule ℂ (CountSp d.κ) := M ⊓ HS d (capt M)ᶜ

theorem rest_supp {M : Submodule ℂ (CountSp d.κ)} {x : CountSp d.κ} (hx : x ∈ rest M) : ∀ q ∉ (capt M)ᶜ, x q = 0 :=
  mem_closedSumSub_iff.1 hx.2

include hM in
theorem rest_closed : IsClosed (rest M : Set (CountSp d.κ)) := hM.inter (isClosed_closedSumSub d.κ _)

include hM in
theorem P_mem_rest {x : CountSp d.κ} (hx : x ∈ M) : (pr d).P (capt M)ᶜ x ∈ rest M := by
  refine ⟨?_, lpProjOn_mem_closedSumSub d.κ _ x⟩
  have h1 : (pr d).P (capt M) x + (pr d).P (capt M)ᶜ x = x := lpProjOn_add_compl d.κ _ x
  change (pr d).P (capt M)ᶜ x ∈ M
  rw [eq_sub_iff_add_eq'.2 h1]
  exact M.sub_mem hx (capt_le hM (lpProjOn_mem_closedSumSub d.κ (capt M) x))

include hM hinv in
theorem rest_inv {x : CountSp d.κ} (hx : x ∈ rest M) : (pr d).P (capt M)ᶜ (d.op hd x) ∈ rest M :=
  P_mem_rest hM (hinv x hx.1)

include hM in
/-- If `Z ∪ F ⊆ U` contains the support of `x ∈ M'` and the blocks in `F` are contained in `M'`, then `P_Z x ∈ M'`. -/
theorem P_mem_of {Z F : Set ℕ} (hZF : Disjoint Z F) (hF : ∀ q ∈ F, ∀ v, lpIncl d.κ q v ∈ rest M) {x : CountSp d.κ}
    (hx : x ∈ rest M) (hxs : ∀ q ∉ Z ∪ F, x q = 0) : (pr d).P Z x ∈ rest M := by
  have h1 := P_self hxs
  rw [(pr d).add _ _ hZF, add_apply] at h1
  rw [eq_sub_iff_add_eq.2 h1]
  exact (rest M).sub_mem hx (HS_le (rest_closed hM) hF (lpProjOn_mem_closedSumSub d.κ F x))

variable (hR : RunOK d) (he : ∀ q p, d.ord.lt q p → d.κ q = true ∨ d.κ p = true → d.e q p ≠ 0)

include ht hR he hM hinv in
/-- No element of `M'` has a component in an infinite block. -/
theorem no_infinite {j : ℕ} (hj : d.κ j = true) : ∀ x ∈ rest M, x j = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ j, d.κ j = true ∧ ∃ x ∈ rest M, x j ≠ 0 := ⟨j, hj, hcon⟩
  clear hcon hj j
  obtain ⟨hj, x, hx, hxj⟩ := Nat.find_spec hex
  have hjmin : ∀ k < Nat.find hex, d.κ k = true → ∀ x ∈ rest M, x k = 0 := fun k hk hκ x hx => by
    by_contra h
    exact Nat.find_min hex hk ⟨hκ, x, hx, h⟩
  set j := Nat.find hex with hjdef
  have hjU : j ∈ (capt M)ᶜ := by
    by_contra h
    exact hxj (rest_supp hx j h)
  have hcut : ∀ x ∈ rest M, (pr d).cut (d.op hd) (capt M)ᶜ x ∈ rest M := fun x hx => by
    change (pr d).P _ (d.op hd ((pr d).P _ x)) ∈ _
    rw [P_self (rest_supp hx)]
    exact rest_inv hd hM hinv hx
  have hjM : ∀ v, lpIncl d.κ j v ∈ rest M := capture hd ht (rest_closed hM) (fun x hx => rest_supp hx) hcut hjU hj
    (fun k _ hκ hk => hjmin k hk hκ) hx hxj
  -- the sets `F` and `Z`
  let F : Set ℕ := {k | k ∈ (capt M)ᶜ ∧ d.ord.le k j ∧ d.κ k = true ∧ ∀ v, lpIncl d.κ k v ∈ rest M}
  let Z : Set ℕ := {k | k ∈ (capt M)ᶜ ∧ d.ord.le k j ∧ k ∉ F}
  have hZF : Disjoint Z F := Set.disjoint_left.2 fun k hk => hk.2.2
  have hZFU : ∀ k, k ∈ (capt M)ᶜ → d.ord.le k j → k ∈ Z ∪ F := fun k h1 h2 => by
    by_cases hk : k ∈ F
    · exact Or.inr hk
    · exact Or.inl ⟨h1, h2, hk⟩
  have hjF : j ∈ F := ⟨hjU, d.ord.le_refl j, hj, hjM⟩
  have hZj : ∀ k ∈ Z, d.ord.lt k j := fun k hk =>
    @lt_of_le_of_ne ℕ d.ord k j hk.2.1 fun h => hk.2.2 (h ▸ hjF)
  let MZ : Submodule ℂ (CountSp d.κ) := rest M ⊓ HS d Z
  have hMZc : IsClosed (MZ : Set (CountSp d.κ)) := (rest_closed hM).inter (isClosed_closedSumSub d.κ _)
  have hMZs : ∀ x ∈ MZ, ∀ q ∉ Z, x q = 0 := fun x hx => mem_closedSumSub_iff.1 hx.2
  -- the images under `P_Z T`
  have hPZ : ∀ x ∈ rest M, (∀ q, ¬ d.ord.le q j → x q = 0) → (pr d).P Z (d.op hd x) ∈ MZ := fun x hx hxj => by
    refine ⟨?_, lpProjOn_mem_closedSumSub d.κ Z _⟩
    have h1 := op_supp hd (A := {q | d.ord.le q j}) (B := {q | d.ord.le q j})
      (fun q p hqp hp => d.ord.le_trans _ _ _ hqp hp) hxj
    have h2 := P_mem_of hM hZF (fun q hq => hq.2.2.2) (rest_inv hd hM hinv hx) fun q hq => by
      by_cases hqU : q ∈ (capt M)ᶜ
      · exact (lpProjOn_apply_mem d.κ hqU _).trans (h1 q fun h => hq (hZFU q hqU h))
      · exact lpProjOn_apply_notMem d.κ hqU _
    have h3 : (pr d).P Z ((pr d).P (capt M)ᶜ (d.op hd x)) = (pr d).P Z (d.op hd x) :=
      DFunLike.congr_fun ((pr d).mul_sub fun k (hk : k ∈ Z) => hk.1) _
    rwa [h3] at h2
  have hMZinv : ∀ x ∈ MZ, (pr d).cut (d.op hd) Z x ∈ MZ := fun x hx => by
    change (pr d).P Z (d.op hd ((pr d).P Z x)) ∈ _
    rw [P_self (hMZs x hx)]
    exact hPZ x hx.1 fun q hq => hMZs x hx q fun h => hq h.2.1
  -- an element without a zero component
  obtain ⟨y, hy⟩ := exists_fB_ne ht j
  have hgM : (pr d).P Z (d.op hd (lpIncl d.κ j y)) ∈ MZ := hPZ _ (hjM y) fun q hq =>
    incl_ne (A := {r | d.ord.le r j}) (d.ord.le_refl j) hq y
  have hgne : ∀ k ∈ Z, (pr d).P Z (d.op hd (lpIncl d.κ j y)) k ≠ 0 := fun k hk => by
    have h1 : (pr d).P Z (d.op hd (lpIncl d.κ j y)) k = d.op hd (lpIncl d.κ j y) k := lpProjOn_apply_mem d.κ hk _
    rw [h1, op_incl_apply hd (hZj k hk)]
    exact coup_ne ht (he k j (hZj k hk) (Or.inr hj)) hy
  -- there is no infinite block in `Z`
  have hZκ : ∀ k ∈ Z, d.κ k = false := by
    by_contra hcon
    have hex' : ∃ k, k ∈ Z ∧ d.κ k = true := by
      push Not at hcon
      obtain ⟨k, hk, hκ⟩ := hcon
      exact ⟨k, hk, by simpa using hκ⟩
    obtain ⟨hiZ, hi⟩ := Nat.find_spec hex'
    refine hiZ.2.2 ⟨hiZ.1, hiZ.2.1, hi, fun v => ?_⟩
    exact (capture hd ht hMZc hMZs hMZinv hiZ hi
      (fun k hk hκ hlt => absurd ⟨hk, hκ⟩ (Nat.find_min hex' hlt)) hgM (hgne _ hiZ) v).1
  obtain ⟨D, hDZ, -, hD⟩ := run_convex hd hR hZκ (fun a b c ha hc hb hab hbc =>
    ⟨fun h => ha.1 (capt_lower hab h), d.ord.le_trans _ _ _ hbc hc.2.1, fun h =>
      Bool.false_ne_true (hb.symm.trans h.2.2.1)⟩) hMZc hMZs hMZinv
  have hZD : Z ⊆ D := fun k hk => by
    by_contra h
    exact hgne k hk ((hD _).1 hgM k h)
  refine hjU (mem_capt hM (HS_le hM fun q hq v => ?_))
  rcases hZFU q hq.2 hq.1 with h | h
  · exact ((hD _).2 fun r hr => incl_ne (hZD h) hr v).1.1
  · exact (h.2.2.2 v).1

include ht hR he hM hinv in
theorem rest_eq_bot : rest M = ⊥ := by
  have hno := fun j (hj : d.κ j = true) => no_infinite hd ht hM hinv hR he hj
  let Y : Set ℕ := {k | k ∈ (capt M)ᶜ ∧ d.κ k = false}
  have hsupp : ∀ x ∈ rest M, ∀ q ∉ Y, x q = 0 := fun x hx q hq => by
    rcases Bool.eq_false_or_eq_true (d.κ q) with hκ | hκ
    · exact hno q hκ x hx
    · exact rest_supp hx q fun h => hq ⟨h, hκ⟩
  have hinvY : ∀ x ∈ rest M, (pr d).cut (d.op hd) Y x ∈ rest M := fun x hx => by
    have h1 := rest_inv hd hM hinv hx
    have h2 : (pr d).P Y ((pr d).P (capt M)ᶜ (d.op hd x)) = (pr d).P Y (d.op hd x) :=
      DFunLike.congr_fun ((pr d).mul_sub fun k (hk : k ∈ Y) => hk.1) _
    change (pr d).P Y (d.op hd ((pr d).P Y x)) ∈ _
    rw [P_self (hsupp x hx), ← h2, P_self (hsupp _ h1)]
    exact h1
  obtain ⟨D, hDY, hDlow, hD⟩ := run_convex hd hR (fun q hq => hq.2)
    (fun a b c ha _ hb hab _ => (⟨fun h => ha.1 (capt_lower hab h), hb⟩ : b ∈ Y)) (rest_closed hM) hsupp hinvY
  have hDe : ∀ q, q ∉ D := fun q hq => by
    obtain ⟨y, hy⟩ := exists_fB_ne ht q
    have hyM : lpIncl d.κ q y ∈ rest M := (hD _).2 fun r hr => incl_ne hq hr y
    have hbelow : ∀ p ∈ (capt M)ᶜ, d.ord.le p q → p ∈ D := fun p hpU hpq => by
      rcases @eq_or_lt_of_le ℕ d.ord p q hpq with h | h
      · exact h ▸ hq
      · rcases Bool.eq_false_or_eq_true (d.κ p) with hκ | hκ
        · exfalso
          have h1 := hno p hκ _ (rest_inv hd hM hinv hyM)
          have h2 : (pr d).P (capt M)ᶜ (d.op hd (lpIncl d.κ q y)) p = d.op hd (lpIncl d.κ q y) p :=
            lpProjOn_apply_mem d.κ hpU _
          rw [h2, op_incl_apply hd h] at h1
          exact coup_ne ht (he p q h (Or.inl hκ)) hy h1
        · exact hDlow p q hq ⟨hpU, hκ⟩ hpq
    refine (hDY hq).1 (mem_capt hM (HS_le hM fun p hp v => ?_))
    exact ((hD _).2 fun r hr => incl_ne (hbelow p hp.2 hp.1) hr v).1
  refine (Submodule.eq_bot_iff _).2 fun x hx => lp.ext (funext fun q => ?_)
  exact (hD x).1 hx q (hDe q)

include ht hR he in
/-- **The lattice of `T`.** -/
theorem realizes_op : @RealizesCountable _ ℕ _ _ d.ord (d.op hd) (countBlockSub d.κ) := by
  let _ := d.ord
  refine ⟨countBlockSub_ne_bot d.κ, isClosed_countBlockSub d.κ, pairwise_orthogonal_countBlockSub d.κ,
    iSup_countBlockSub_closure d.κ, Set.ext fun M => ⟨fun hM => ?_, ?_⟩⟩
  · refine ⟨capt M, fun p q hqp hp => capt_lower hqp hp, le_antisymm (fun x hx => ?_) (capt_le hM.1)⟩
    have h1 := P_mem_rest hM.1 hx
    rw [rest_eq_bot hd ht hM.1 hM.2 hR he] at h1
    have h2 : (pr d).P (capt M) x + (pr d).P (capt M)ᶜ x = x := lpProjOn_add_compl d.κ _ x
    rw [(Submodule.mem_bot ℂ).1 h1, add_zero] at h2
    exact (lpProjOn_eq_self_iff_mem_closedSumSub d.κ _ x).1 h2
  · rintro ⟨S, hS, rfl⟩
    exact ⟨isClosed_closedSumSub d.κ S, fun x hx => mem_closedSumSub_iff.2
      (op_supp hd (fun q p hqp hp => hS hqp hp) (mem_closedSumSub_iff.1 hx))⟩

end Lattice

end ISP.AllC
