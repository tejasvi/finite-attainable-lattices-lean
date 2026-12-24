import ISP.AllCOp
import ISP.SpecAllC
import ISP.WFThmFRun

/-!
# The one-dimensional blocks: convex sets

* `ell2_convex`: let `W` be an operator on `ℓ²(Ξ)` whose closed invariant subspaces are the `ℓ²(D)`, `D` a down-set of
  `Ξ`. For a convex set `Y ⊆ Ξ` the closed subspaces of `ℓ²(Y)` that are invariant under the compression of `W` are the
  `ℓ²(D)`, `D` a down-set of `Y`.
* `RunOK d`: the couplings between the one-dimensional blocks of `d` are the entries of such an operator.
* `run_convex`: the same for the operator `T` on the block space: if `Y` is a convex set of one-dimensional blocks, the
  closed subspaces of `H_Y` that are invariant under `T_Y` are the `H_D`, `D` a down-set of `Y`.

The proof of `ell2_convex` and the transport to the block space are adapted from `ISP/WFThmFRun.lean`, where they are
given for well-ordered chains.
-/

set_option linter.unusedSectionVars false

namespace ISP.AllC

open CountOp Filter Topology WFThmFProof Dat
open scoped InnerProductSpace

section Convex

variable {Ξ : Type} [PartialOrder Ξ]

theorem ell2_convex {W : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] lp (fun _ : Ξ => ℂ) 2}
    (hW : Lat W = {M | ∃ D : Set Ξ, IsLowerSet D ∧ M = ell2Sub D}) {Y : Set Ξ}
    (hY : ∀ a b c, a ∈ Y → c ∈ Y → a ≤ b → b ≤ c → b ∈ Y) {N : Submodule ℂ (lp (fun _ : Ξ => ℂ) 2)}
    (hNc : IsClosed (N : Set (lp (fun _ : Ξ => ℂ) 2))) (hNY : N ≤ ell2Sub Y)
    (hinv : ∀ x ∈ N, (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) x ∈ N) :
    ∃ D ⊆ Y, (∀ a b, b ∈ D → a ∈ Y → a ≤ b → a ∈ D) ∧ N = ell2Sub D := by
  set I₁ : Set Ξ := {a | ∃ b ∈ Y, a ≤ b} \ Y with hI₁
  set I₂ : Set Ξ := I₁ ∪ Y with hI₂
  have hI₁_low : IsLowerSet I₁ := fun b a hab ⟨⟨c, hcY, hbc⟩, hbY⟩ =>
    ⟨⟨c, hcY, hab.trans hbc⟩, fun haY => hbY (hY a b c haY hcY hab hbc)⟩
  have hI₂_low : IsLowerSet I₂ := fun b a hab hb => by
    by_cases haY : a ∈ Y
    · exact Or.inr haY
    · rcases hb with hb | hb
      · exact Or.inl (hI₁_low hab hb)
      · exact Or.inl ⟨⟨b, hb, hab⟩, haY⟩
  have hdisj : Disjoint I₁ Y := Set.disjoint_left.2 fun _ h => h.2
  have hI₁_lat : ell2Sub I₁ ∈ Lat W := by rw [hW]; exact ⟨I₁, hI₁_low, rfl⟩
  have hI₂_lat : ell2Sub I₂ ∈ Lat W := by rw [hW]; exact ⟨I₂, hI₂_low, rfl⟩
  have horth : ell2Sub I₁ ⟂ N := Submodule.isOrtho_iff_inner_eq.2 fun x hx y hy =>
    (isOrtho_ell2Sub_of_disjoint hdisj).inner_eq hx (hNY hy)
  have hsup : ell2Sub I₁ ⊔ N ∈ Lat W := by
    refine ⟨CountNecProof.isClosed_sup_of_isOrtho (isClosed_ell2Sub I₁) hNc horth, fun z hz => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hI₁_lat.2 a ha)) ?_
    have hWb2 : W b ∈ ell2Sub I₂ := hI₂_lat.2 b (mem_ell2Sub_iff.2 fun γ hγ =>
      mem_ell2Sub_iff.1 (hNY hb) γ fun hγY => hγ (Or.inr hγY))
    have hdecomp : W b = ell2ProjOn I₁ (W b) + (ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) b := by
      change W b = ell2ProjOn I₁ (W b) + ell2ProjOn Y (W (ell2ProjOn Y b))
      rw [ell2ProjOn_eq_self_of_mem (hNY hb)]
      refine lp.ext (funext fun γ => ?_)
      change W b γ = ell2ProjOn I₁ (W b) γ + ell2ProjOn Y (W b) γ
      by_cases hγ1 : γ ∈ I₁
      · rw [ell2ProjOn_apply_mem hγ1, ell2ProjOn_apply_notMem (Set.disjoint_left.1 hdisj hγ1), add_zero]
      · by_cases hγY : γ ∈ Y
        · rw [ell2ProjOn_apply_notMem hγ1, ell2ProjOn_apply_mem hγY, zero_add]
        · rw [ell2ProjOn_apply_notMem hγ1, ell2ProjOn_apply_notMem hγY, add_zero,
            mem_ell2Sub_iff.1 hWb2 γ (fun h => h.elim hγ1 hγY)]
    rw [hdecomp]
    exact Submodule.add_mem_sup (ell2ProjOn_mem_ell2Sub I₁ _) (hinv b hb)
  rw [hW] at hsup
  obtain ⟨I, hI_low, hI_eq⟩ := hsup
  refine ⟨I ∩ Y, Set.inter_subset_right, fun a b hb ha hab => ⟨hI_low hab hb.1, ha⟩, le_antisymm (fun x hx => ?_)
    fun x hx => ?_⟩
  · have h1 : x ∈ ell2Sub I := hI_eq ▸ Submodule.mem_sup_right hx
    refine mem_ell2Sub_iff.2 fun γ hγ => ?_
    by_cases hγI : γ ∈ I
    · exact mem_ell2Sub_iff.1 (hNY hx) γ fun h => hγ ⟨hγI, h⟩
    · exact mem_ell2Sub_iff.1 h1 γ hγI
  · have h1 : x ∈ ell2Sub I₁ ⊔ N := hI_eq ▸ mem_ell2Sub_iff.2 fun γ hγ => mem_ell2Sub_iff.1 hx γ fun h => hγ h.1
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    have ha0 : a = 0 := lp.ext (funext fun γ => by
      by_cases hγ : γ ∈ I₁
      · have hγY : γ ∉ Y := Set.disjoint_left.1 hdisj hγ
        have h2 : a γ + b γ = x γ := congrArg (fun z : lp (fun _ : Ξ => ℂ) 2 => z γ) hab
        rw [mem_ell2Sub_iff.1 (hNY hb) γ hγY, add_zero, mem_ell2Sub_iff.1 hx γ fun h => hγY h.2] at h2
        exact h2
      · exact mem_ell2Sub_iff.1 ha γ hγ)
    rw [← hab, ha0, zero_add]
    exact hb

/-- Operators on `ℓ²(Ξ)` that agree on the `e_q` are equal. -/
theorem ell2_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X X' : lp (fun _ : Ξ => ℂ) 2 →L[ℂ] E}
    (h : ∀ q, X (eAlpha q) = X' (eAlpha q)) : X = X' := by
  have h1 : (⊤ : Submodule ℂ (lp (fun _ : Ξ => ℂ) 2)) ≤ LinearMap.ker ((X - X' : _ →L[ℂ] E) : _ →ₗ[ℂ] E) := by
    have h2 : ell2Sub (Set.univ : Set Ξ) = ⊤ := top_unique fun x _ => mem_ell2Sub_iff.2 fun γ hγ =>
      absurd (Set.mem_univ γ) hγ
    rw [← h2]
    refine Submodule.topologicalClosure_minimal _ (iSup₂_le fun q _ => ?_) (X - X').isClosed_ker
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change X (eAlpha q) - X' (eAlpha q) = 0
    rw [h q, sub_self]
  refine ContinuousLinearMap.ext fun x => sub_eq_zero.1 ?_
  exact LinearMap.mem_ker.1 (h1 (Submodule.mem_top (x := x)))

end Convex

/-! ### The block space -/

variable {d : Dat}

/-- The couplings between the one-dimensional blocks are the entries of an operator `W` on `ℓ²(Ξ)`,
`Ξ = {q : κ q = false}`, whose closed invariant subspaces are the `ℓ²(D)`, `D` a down-set. -/
def RunOK (d : Dat) : Prop :=
  ∃ W : lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2 →L[ℂ] lp (fun _ : {q : ℕ // d.κ q = false} => ℂ) 2,
    (∀ p q : {q : ℕ // d.κ q = false}, d.ord.lt q.1 p.1 → W (eAlpha p) q = d.e q.1 p.1) ∧
    (∀ p q : {q : ℕ // d.κ q = false}, ¬ d.ord.lt q.1 p.1 → W (eAlpha p) q = 0) ∧
    Lat W = {M | ∃ D : Set {q : ℕ // d.κ q = false}, (∀ a b, b ∈ D → d.ord.le a.1 b.1 → a ∈ D) ∧ M = ell2Sub D}

/-- The part of `T` from the block `p` to another block `q` is the coupling. -/
theorem block_entry (hd : d.Good) {q p : ℕ} (h : q ≠ p) : (pr d).P {q} * d.op hd * (pr d).P {p} = d.cop (q, p) := by
  rw [comp_op, proj_diag hd (Set.disjoint_singleton.2 h), zero_add, tsum_eq_single (q, p)]
  · exact proj_cop_mem (q, p) _ _ rfl rfl
  · rintro ⟨a, b⟩ hab
    refine proj_cop _ _ _ ?_
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hab (Prod.ext hcon.1 hcon.2)

theorem fB_uB_false {b : Bool} (hb : b = false) (v : ell2) (z : ℂ) :
    fB b v ((DistG57.toComplex hb).symm z) = z := by
  subst hb
  rfl

theorem toComplex_uB {b : Bool} (hb : b = false) (u : ell2) : DistG57.toComplex hb (uB b u) = 1 := by
  subst hb
  rfl

open Classical in
/-- The entries of `T` between one-dimensional blocks. -/
theorem entry_one (hd : d.Good) (p q : {q : ℕ // d.κ q = false}) :
    xiToLp d.κ (d.op hd (lpToXi d.κ (eAlpha p))) q = if d.ord.lt q.1 p.1 then d.e q.1 p.1 else 0 := by
  classical
  rw [lpToXi_single, xiToLp_apply, WFFinProof.blockAsC_eq_toComplex q.2]
  set v := (DistG57.toComplex p.2).symm 1 with hv
  have h1 : (pr d).P {p.1} (lpIncl d.κ p.1 v) = lpIncl d.κ p.1 v := lp.ext (funext fun j => by
    by_cases hj : j = p.1
    · exact lpProjOn_apply_mem d.κ (Set.mem_singleton_iff.2 hj) _
    · exact (lpProjOn_apply_notMem d.κ (fun h => hj (Set.mem_singleton_iff.1 h)) _).trans
        (lpIncl_apply_ne d.κ hj v).symm)
  have h2 : ∀ y : CountSp d.κ, ((pr d).P {q.1} y) q.1 = y q.1 := fun y =>
    lpProjOn_apply_mem d.κ (Set.mem_singleton q.1) y
  have h3 : d.op hd (lpIncl d.κ p.1 v) q.1 = ((pr d).P {q.1} * d.op hd * (pr d).P {p.1}) (lpIncl d.κ p.1 v) q.1 := by
    change _ = (pr d).P {q.1} (d.op hd ((pr d).P {p.1} (lpIncl d.κ p.1 v))) q.1
    rw [h1, h2]
  rw [h3]
  by_cases hqp : q.1 = p.1
  · have hqp' : q = p := Subtype.ext hqp
    subst hqp'
    have h4 := cut_single hd q.1 (lpIncl d.κ q.1 v)
    rw [ProjSys.cut] at h4
    have h5 := diag_pow_false q.2 le_rfl
    rw [pow_one] at h5
    rw [h4, h5, zero_apply, map_zero, ite_eq_right (@lt_irrefl ℕ d.ord.toPreorder q.1)]
    exact map_zero _
  · rw [block_entry hd hqp]
    by_cases hlt : d.ord.lt q.1 p.1
    · rw [ite_eq_left hlt, cop, ite_eq_left hlt]
      change DistG57.toComplex q.2 (lpIncl d.κ q.1 (d.coup q.1 p.1 (lpIncl d.κ p.1 v p.1)) q.1) = _
      rw [lpIncl_apply_self, lpIncl_apply_self, coup, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul,
        map_smul, toComplex_uB, hv, fB_uB_false, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    · rw [ite_eq_right hlt, cop_of_not _ hlt]
      exact map_zero _

/-- **Convex sets of one-dimensional blocks.** -/
theorem run_convex (hd : d.Good) (hR : RunOK d) {Y : Set ℕ} (hYκ : ∀ q ∈ Y, d.κ q = false)
    (hY : ∀ a b c, a ∈ Y → c ∈ Y → d.κ b = false → d.ord.le a b → d.ord.le b c → b ∈ Y)
    {N : Submodule ℂ (CountSp d.κ)} (hNc : IsClosed (N : Set (CountSp d.κ))) (hN : ∀ x ∈ N, ∀ q ∉ Y, x q = 0)
    (hinv : ∀ x ∈ N, (pr d).cut (d.op hd) Y x ∈ N) :
    ∃ D ⊆ Y, (∀ a b, b ∈ D → a ∈ Y → d.ord.le a b → a ∈ D) ∧ ∀ x, x ∈ N ↔ ∀ q ∉ D, x q = 0 := by
  classical
  obtain ⟨W, hW1, hW2, hW3⟩ := hR
  let Ξ := {q : ℕ // d.κ q = false}
  let iP : PartialOrder Ξ := @PartialOrder.lift Ξ ℕ d.ord Subtype.val Subtype.val_injective
  have hWT : xiToLp d.κ ∘L d.op hd ∘L lpToXi d.κ = W := ell2_ext fun p => lp.ext (funext fun q => by
    change xiToLp d.κ (d.op hd (lpToXi d.κ (eAlpha p))) q = _
    rw [entry_one]
    split_ifs with h
    · exact (hW1 p q h).symm
    · exact (hW2 p q h).symm)
  let Y' : Set Ξ := {γ | γ.1 ∈ Y}
  let N' : Submodule ℂ (lp (fun _ : Ξ => ℂ) 2) := N.comap (lpToXi d.κ : _ →ₗ[ℂ] CountSp d.κ)
  have hback : ∀ x ∈ N, lpToXi d.κ (xiToLp d.κ x) = x := fun x hx => by
    rw [lpToXi_xiToLp]
    exact lp.ext (funext fun q => by
      by_cases hq : d.κ q = false
      · exact lpProjOn_apply_mem d.κ hq x
      · exact (lpProjOn_apply_notMem d.κ hq x).trans (hN x hx q fun h => hq (hYκ q h)).symm)
  have hproj : ∀ (S : Set ℕ), (∀ q ∈ S, d.κ q = false) → ∀ x, lpToXi d.κ (xiToLp d.κ (lpProjOn d.κ S x)) =
      lpProjOn d.κ S x := fun S hS x => by
    have h0 : {q : ℕ | d.κ q = false} ∩ S = S := Set.inter_eq_right.2 fun q hq => hS q hq
    rw [lpToXi_xiToLp, lpProjOn_lpProjOn_apply, h0]
  have hcut : ∀ y : lp (fun _ : Ξ => ℂ) 2, lpToXi d.κ ((ell2ProjOn Y' ∘L W ∘L ell2ProjOn Y') y) =
      (pr d).cut (d.op hd) Y (lpToXi d.κ y) := fun y => by
    have h1 : ell2ProjOn Y' = xiToLp d.κ ∘L lpProjOn d.κ Y ∘L lpToXi d.κ := (xiToLp_lpProjOn_lpToXi d.κ Y).symm
    rw [h1, ← hWT]
    change lpToXi d.κ (xiToLp d.κ (lpProjOn d.κ Y (lpToXi d.κ (xiToLp d.κ (d.op hd (lpToXi d.κ (xiToLp d.κ
      (lpProjOn d.κ Y (lpToXi d.κ y))))))))) = lpProjOn d.κ Y (d.op hd (lpProjOn d.κ Y (lpToXi d.κ y)))
    have h0 : Y ∩ {q : ℕ | d.κ q = false} = Y := Set.inter_eq_left.2 fun q hq => hYκ q hq
    rw [hproj Y hYκ, hproj Y hYκ, lpToXi_xiToLp, lpProjOn_lpProjOn_apply, h0]
  obtain ⟨D', hD'Y, hD'low, hD'⟩ := ell2_convex (Ξ := Ξ) (W := W) (Y := Y') (N := N')
    (by
      rw [hW3]
      exact Set.ext fun M => exists_congr fun D => and_congr
        ⟨fun h b a hab hb => h a b hb hab, fun h a b hb hab => h hab hb⟩ Iff.rfl)
    (fun a b c ha hc hab hbc => hY a.1 b.1 c.1 ha hc b.2 hab hbc) (hNc.preimage (lpToXi d.κ).continuous)
    (fun y hy => mem_ell2Sub_iff.2 fun γ hγ => by
      have h1 : lpToXi d.κ y γ.1 = 0 := hN _ hy γ.1 hγ
      rw [lpToXi_apply_mem d.κ y γ.2] at h1
      exact (DistG57.toComplex γ.2).symm.injective (h1.trans (map_zero _).symm))
    (fun y hy => by
      change lpToXi d.κ _ ∈ N
      rw [hcut]
      exact hinv _ hy)
  refine ⟨Subtype.val '' D', ?_, ?_, fun x => ⟨fun hx q hq => ?_, fun hx => ?_⟩⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hD'Y hγ
  · rintro a _ ⟨γ, hγ, rfl⟩ ha hab
    exact ⟨⟨a, hYκ a ha⟩, hD'low ⟨a, hYκ a ha⟩ γ hγ ha hab, rfl⟩
  · have h1 : xiToLp d.κ x ∈ N' := by
      change lpToXi d.κ (xiToLp d.κ x) ∈ N
      rw [hback x hx]
      exact hx
    rw [hD'] at h1
    by_cases hqκ : d.κ q = false
    · have h2 := mem_ell2Sub_iff.1 h1 ⟨q, hqκ⟩ fun h => hq ⟨_, h, rfl⟩
      rw [xiToLp_apply, WFFinProof.blockAsC_eq_toComplex hqκ] at h2
      exact (DistG57.toComplex hqκ).injective (h2.trans (map_zero _).symm)
    · exact hN x hx q fun h => hqκ (hYκ q h)
  · have h1 : xiToLp d.κ x ∈ N' := by
      rw [hD']
      refine mem_ell2Sub_iff.2 fun γ hγ => ?_
      rw [xiToLp_apply, WFFinProof.blockAsC_eq_toComplex γ.2,
        hx γ.1 fun ⟨γ', h, h'⟩ => hγ (Subtype.ext h' ▸ h), map_zero]
    change lpToXi d.κ (xiToLp d.κ x) ∈ N at h1
    have h2 : lpToXi d.κ (xiToLp d.κ x) = x := by
      rw [lpToXi_xiToLp]
      exact lp.ext (funext fun q => by
        by_cases hq : d.κ q = false
        · exact lpProjOn_apply_mem d.κ hq x
        · refine (lpProjOn_apply_notMem d.κ hq x).trans (hx q ?_).symm
          rintro ⟨γ, _, rfl⟩
          exact hq γ.2)
    rwa [h2] at h1

end ISP.AllC
