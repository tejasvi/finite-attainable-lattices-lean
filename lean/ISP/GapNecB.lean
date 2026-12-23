import ISP.GapNecA
import ISP.NecA
import ISP.NecFull
import ISP.GapAdm

/-!
# Theorem 9.1 (i) ⇒ (ii)

Let `T` be a quasinilpotent operator on `ℓ²` and `e : L ≃o Lat T` an isomorphism carrying `δ` to the gap dimensions;
`Lat T` is finite. The three conditions of `IsAdmissible3` are the conditions of Theorem 8.1 and Corollary 8.2(a)
transported along `e` (GapNecA).
* (A1): a maximal chain of `L` gives a maximal chain of `Lat T`, which contains an `∞`-cover (Corollary 8.2(a),
  `cor_nec_abcd_of`).
* (A2): for a `1`-cover `x ⋖ x'` (which has an eigenvalue, `exists_eigenvalue`) and `x ≤ y`, `x' ≰ y`, Theorem 8.1(a)
  (`thm_nec_of`) gives the isomorphism `[E x, E y] × 2 ≃o [E x, E x' ∨ E y]`, which `iccIso` turns into
  `[x, y] × 2 ≃o [x, x' ⊔ y]`, the `1`-covers `w ⋖ w ∨ x'`, and, as `T` is quasinilpotent, the `∞`-covers in `[x, y]`.
* (A3): dually, Theorem 8.1(b).
The four-condition form `IsAdmissible` follows by `adm_iff_three`.
-/

namespace ISP
namespace GapNec

open CorNecProof

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
  {L : Type*} [Lattice L] [BoundedOrder L] (e : L ≃o ↥(Lat T)) {δ : L → L → Bool}
  (hd : ∀ a b : L, a ⋖ b → HasDim ((e b : Submodule ℂ H) ⊓ (e a : Submodule ℂ H)ᗮ) (if δ a b then 1 else ⊤))
  (hnec : stmt_thm_nec.{u}) (hfin : (Lat T).Finite) (hqn : spectralRadius ℂ T = 0)

omit [CompleteSpace H] in
include hd in
/-- (A1): every maximal chain of `L` contains an `∞`-cover. -/
theorem a1_of (hcor : ∀ (n : ℕ) (c : ℕ → Submodule ℂ H), IsCoverChain T ⊥ ⊤ n c →
      ∃ i < n, IsInfCover T (c i) (c (i + 1))) :
    ∀ n c, IsMaxChain (⊥ : L) ⊤ n c → ∃ i < n, IsInfCov δ (c i) (c (i + 1)) := by
  intro n c hc
  have hchain : IsCoverChain T ⊥ ⊤ n (fun i => (e (c i) : Submodule ℂ H)) := by
    refine ⟨?_, ?_, fun i hi => (iso_cover e).1 (hc.2.2 i hi)⟩
    · show (e (c 0) : Submodule ℂ H) = ⊥
      rw [hc.1]
      exact iso_bot e
    · show (e (c n) : Submodule ℂ H) = ⊤
      rw [hc.2.1]
      exact iso_top e
  obtain ⟨i, hi, hinfc⟩ := hcor n _ hchain
  exact ⟨i, hi, (isInfCov_iff e hd (hc.2.2 i hi)).2 hinfc⟩

omit [BoundedOrder L] in
include hd hnec hfin hqn in
/-- (A2): the splitting condition above a `1`-cover. -/
theorem a2_of (x x' y : L) (h1 : IsOneCov δ x x') (hxy : x ≤ y) (hx'y : ¬ x' ≤ y) :
    (∀ a b, x ≤ a → b ≤ y → a ⋖ b → δ a b = false) ∧
    (∃ e' : Set.Icc x y × Bool ≃o Set.Icc x (x' ⊔ y),
      (∀ w : Set.Icc x y, (e' (w, false)).val = w.val) ∧ (∀ w : Set.Icc x y, (e' (w, true)).val = w.val ⊔ x')) ∧
    ∀ w : L, x ≤ w → w ≤ y → IsOneCov δ w (w ⊔ x') := by
  obtain ⟨μ, hone⟩ := exists_eigenvalue ((isOneCov_iff e hd h1.1).1 h1)
  have hy : (e y : Submodule ℂ H) ∈ Lat T := (e y).2
  have hxy' : (e x : Submodule ℂ H) ≤ e y := e.monotone hxy
  have hx'y' : ¬ (e x' : Submodule ℂ H) ≤ e y := fun h => hx'y (e.le_iff_le.1 h)
  obtain ⟨-, ⟨φ, hφ⟩, h3⟩ := (hnec H T hfin _ _ μ hone).1 _ hy hxy' hx'y'
  have hq := ((hnec H T hfin _ _ μ hone).2.2 hqn).1 _ hy hxy' hx'y'
  refine ⟨fun a b hxa hby hab => ?_,
    ⟨(prodBool (iccIso e x y rfl rfl)).trans (φ.trans (iccIso e x (x' ⊔ y) rfl (iso_sup e x' y)).symm),
      fun w => ?_, fun w => ?_⟩, fun w hxw hwy => ?_⟩
  · have hinf := hq (e a) ⟨(e a).2, e.monotone hxa, e.monotone (hab.le.trans hby)⟩ (e b)
      ⟨(e b).2, e.monotone (hxa.trans hab.le), e.monotone hby⟩ ((iso_cover e).1 hab)
    exact ((isInfCov_iff e hd hab).2 hinf).2
  · apply eq_of_coe_eq e
    have h4 := iccIso_symm_val e x (x' ⊔ y) rfl (iso_sup e x' y) (φ (iccIso e x y rfl rfl w, false))
    rw [(hφ _).1, iccIso_val] at h4
    exact h4
  · apply eq_of_coe_eq e
    have h4 := iccIso_symm_val e x (x' ⊔ y) rfl (iso_sup e x' y) (φ (iccIso e x y rfl rfl w, true))
    rw [(hφ _).2, iccIso_val, ← iso_sup e (w : L) x'] at h4
    exact h4
  · have hw : (e w : Submodule ℂ H) ∈ latIcc T (e x) (e y) := ⟨(e w).2, e.monotone hxw, e.monotone hwy⟩
    have h4 := h3 _ hw
    rw [← iso_sup e w x'] at h4
    exact (isOneCov_iff e hd ((iso_cover e).2 h4.1.1)).2 h4.1

omit [BoundedOrder L] in
include hd hnec hfin hqn in
/-- (A3): the splitting condition below a `1`-cover. -/
theorem a3_of (x x' z : L) (h1 : IsOneCov δ x x') (hzx' : z ≤ x') (hzx : ¬ z ≤ x) :
    (∀ a b, z ≤ a → b ≤ x' → a ⋖ b → δ a b = false) ∧
    (∃ e' : Set.Icc z x' × Bool ≃o Set.Icc (z ⊓ x) x',
      (∀ w : Set.Icc z x', (e' (w, false)).val = w.val ⊓ x) ∧ (∀ w : Set.Icc z x', (e' (w, true)).val = w.val)) ∧
    ∀ w : L, z ≤ w → w ≤ x' → IsOneCov δ (w ⊓ x) w := by
  obtain ⟨μ, hone⟩ := exists_eigenvalue ((isOneCov_iff e hd h1.1).1 h1)
  have hz : (e z : Submodule ℂ H) ∈ Lat T := (e z).2
  have hzx'' : (e z : Submodule ℂ H) ≤ e x' := e.monotone hzx'
  have hzx2 : ¬ (e z : Submodule ℂ H) ≤ e x := fun h => hzx (e.le_iff_le.1 h)
  obtain ⟨-, ⟨φ, hφ⟩, h3⟩ := (hnec H T hfin _ _ μ hone).2.1 _ hz hzx'' hzx2
  have hq := ((hnec H T hfin _ _ μ hone).2.2 hqn).2 _ hz hzx'' hzx2
  have hA : (e (z ⊓ x) : Submodule ℂ H) = (e x : Submodule ℂ H) ⊓ e z := by
    rw [iso_inf, inf_comm]
  refine ⟨fun a b hza hbx hab => ?_,
    ⟨(prodBool (iccIso e z x' rfl rfl)).trans (φ.trans (iccIso e (z ⊓ x) x' hA rfl).symm),
      fun w => ?_, fun w => ?_⟩, fun w hzw hwx => ?_⟩
  · have hinf := hq (e a) ⟨(e a).2, e.monotone hza, e.monotone (hab.le.trans hbx)⟩ (e b)
      ⟨(e b).2, e.monotone (hza.trans hab.le), e.monotone hbx⟩ ((iso_cover e).1 hab)
    exact ((isInfCov_iff e hd hab).2 hinf).2
  · apply eq_of_coe_eq e
    have h4 := iccIso_symm_val e (z ⊓ x) x' hA rfl (φ (iccIso e z x' rfl rfl w, false))
    rw [(hφ _).2, iccIso_val, ← iso_inf e (w : L) x] at h4
    exact h4
  · apply eq_of_coe_eq e
    have h4 := iccIso_symm_val e (z ⊓ x) x' hA rfl (φ (iccIso e z x' rfl rfl w, true))
    rw [(hφ _).1, iccIso_val] at h4
    exact h4
  · have hw : (e w : Submodule ℂ H) ∈ latIcc T (e z) (e x') := ⟨(e w).2, e.monotone hzw, e.monotone hwx⟩
    have h4 := h3 _ hw
    rw [← iso_inf e w x] at h4
    exact (isOneCov_iff e hd ((iso_cover e).2 h4.1.1)).2 h4.1

end GapNec

open GapNec in
/-- **Theorem 9.1** (`thm:gappatterns`), **(i) ⇒ (ii)**. -/
theorem thm_gap_i_ii : stmt_thm_gap_i_ii := by
  intro L _ _ _ δ hR
  obtain ⟨T, e, hqn, hd⟩ := hR
  have hfin : (Lat T).Finite := Set.finite_coe_iff.1 (Finite.of_equiv L e.toEquiv)
  have hinf : ¬ FiniteDimensional ℂ ell2 := by
    intro h
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
      (default : HilbertBasis ℕ ℂ ell2).orthonormal.linearIndependent
  have hnec : stmt_thm_nec.{0} := thm_nec_of thm_nec_a (thm_nec_b_of_a thm_nec_a)
  have hcor := cor_nec_abcd_of hnec ell2 T hinf hfin
  exact ⟨a1_of e hd hcor.1, fun x x' y h1 hxy hx'y => a2_of e hd hnec hfin hqn x x' y h1 hxy hx'y,
    fun x x' z h1 hzx' hzx => a3_of e hd hnec hfin hqn x x' z h1 hzx' hzx⟩

/-- **Theorem 9.1 (i) ⇒ (ii)** with the four-condition definition of admissibility (`adm_iff_three`). -/
theorem thm_gap_i_ii_four (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] (δ : L → L → Bool)
    (h : GapRealizable L δ) : IsAdmissible L δ :=
  (adm_iff_three L δ).2 (thm_gap_i_ii L δ h)

end ISP
