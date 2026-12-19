import ISP.DoubSemimod
import ISP.DoubQuotAdm

/-!
# Theorem 9.4: characterization of doubling-generated admissible assignments

Given Theorem 9.1 (`stmt_thm_F3`), Lemma 9.2 (`stmt_lem_badpairinv`), and Example 9.6
(`stmt_ex_H2`), we prove Theorem 9.4 (`stmt_thm_doubling`):
1. Every doubling-generated assignment is admissible and bad-pair-free.
2. If every admissible assignment on every quotient of `L` is bad-pair-free, then every admissible
   assignment on `L` is doubling-generated; in particular this holds when `L` is upper or lower
   semimodular (hence when `L` is modular).
3. There exists an admissible assignment on a `14`-element lattice that is not doubling-generated.
-/

namespace ISP

namespace DoubThm

/-! ### Isomorphism invariance and base cases of admissibility -/

/-- Order isomorphism between closed intervals induced by an ambient order isomorphism. -/
def orderIsoIcc {L₁ L₂ : Type*} [PartialOrder L₁] [PartialOrder L₂]
    (f : L₁ ≃o L₂) {a b : L₁} {a' b' : L₂} (ha : f a = a') (hb : f b = b') :
    Set.Icc a b ≃o Set.Icc a' b' where
  toFun x := ⟨f x.val, ha ▸ f.monotone x.2.1, hb ▸ f.monotone x.2.2⟩
  invFun y := ⟨f.symm y.val,
    by
      have h1 : f.symm a' = a := by rw [← ha, f.symm_apply_apply]
      exact h1 ▸ f.symm.monotone y.2.1,
    by
      have h2 : f.symm b' = b := by rw [← hb, f.symm_apply_apply]
      exact h2 ▸ f.symm.monotone y.2.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)
  map_rel_iff' := by
    intro x y
    exact f.le_iff_le

/-- Admissibility is invariant under order isomorphisms preserving `δ` on covers. -/
lemma isAdmissible_of_iso {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [Lattice L₂] [BoundedOrder L₂] {δ₁ : L₁ → L₁ → Bool} {δ₂ : L₂ → L₂ → Bool}
    (f : L₁ ≃o L₂) (hδ : ∀ a b : L₁, a ⋖ b → δ₁ a b = δ₂ (f a) (f b))
    (hAdm : IsAdmissible L₁ δ₁) : IsAdmissible L₂ δ₂ := by
  have hδ_symm : ∀ x y : L₂, x ⋖ y → δ₂ x y = δ₁ (f.symm x) (f.symm y) := by
    intro x y hxy
    have hcov : f.symm x ⋖ f.symm y := orderIso_covBy f.symm hxy
    have h := hδ (f.symm x) (f.symm y) hcov
    rw [f.apply_symm_apply, f.apply_symm_apply] at h
    exact h.symm
  have hone_symm : ∀ x y : L₂, IsOneCov δ₂ x y ↔ IsOneCov δ₁ (f.symm x) (f.symm y) := by
    intro x y
    constructor
    · intro h
      refine ⟨orderIso_covBy f.symm h.1, ?_⟩
      rw [← hδ_symm x y h.1]; exact h.2
    · intro h
      have hcov : x ⋖ y := by
        simpa [f.apply_symm_apply] using orderIso_covBy f h.1
      refine ⟨hcov, ?_⟩
      rw [hδ_symm x y hcov]; exact h.2
  have hchain : ∀ a b n c, IsMaxChain a b n c →
      IsMaxChain (f.symm a) (f.symm b) n (fun i => f.symm (c i)) := by
    intro a b n c hc
    exact ⟨congrArg f.symm hc.1, congrArg f.symm hc.2.1,
      fun i hi => orderIso_covBy f.symm (hc.2.2 i hi)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (A1)
    intro n c hc
    have hc' : IsMaxChain (⊥ : L₁) ⊤ n (fun i => f.symm (c i)) := by
      have h := hchain ⊥ ⊤ n c hc
      rwa [map_bot f.symm, map_top f.symm] at h
    obtain ⟨i, hi, hinf⟩ := hAdm.1 n _ hc'
    refine ⟨i, hi, hc.2.2 i hi, ?_⟩
    rw [hδ_symm _ _ (hc.2.2 i hi)]
    exact hinf.2
  · -- (A2)
    intro a b ⟨n₁, c₁, hc₁, h1⟩ n₂ c₂ hc₂ i hi
    have h1' : ∀ j < n₁, IsOneCov δ₁ (f.symm (c₁ j)) (f.symm (c₁ (j + 1))) :=
      fun j hj => (hone_symm _ _).mp (h1 j hj)
    have hall := hAdm.2.1 (f.symm a) (f.symm b) ⟨n₁, _, hchain a b n₁ c₁ hc₁, h1'⟩
      n₂ _ (hchain a b n₂ c₂ hc₂)
    exact (hone_symm _ _).mpr (hall i hi)
  · -- (A3)
    intro x x' y hxx' hxy hnx'y
    have hA3 := hAdm.2.2.1 (f.symm x) (f.symm x') (f.symm y)
      ((hone_symm x x').mp hxx') (f.symm.monotone hxy)
      (fun h => hnx'y (by simpa using f.monotone h))
    refine ⟨?_, ?_, ?_⟩
    · intro a b hxa hby hab
      rw [hδ_symm a b hab]
      exact hA3.1 (f.symm a) (f.symm b) (f.symm.monotone hxa) (f.symm.monotone hby)
        (orderIso_covBy f.symm hab)
    · rcases hA3.2.1 with ⟨e₁, heF, heT⟩
      let g₀ : Set.Icc x y ≃o Set.Icc (f.symm x) (f.symm y) := orderIsoIcc f.symm rfl rfl
      let g₁ : Set.Icc (f.symm x) (f.symm x' ⊔ f.symm y) ≃o Set.Icc x (x' ⊔ y) :=
        orderIsoIcc f (f.apply_symm_apply x)
          (by rw [map_sup f, f.apply_symm_apply, f.apply_symm_apply])
      refine ⟨(prodIsoBool g₀).trans (e₁.trans g₁), ?_, ?_⟩
      · intro w
        change f (e₁ (g₀ w, false)).val = w.val
        have hg₀ : (g₀ w).val = f.symm w.val := rfl
        rw [heF, hg₀]
        exact f.apply_symm_apply w.val
      · intro w
        change f (e₁ (g₀ w, true)).val = w.val ⊔ x'
        have hg₀ : (g₀ w).val = f.symm w.val := rfl
        rw [heT, hg₀, map_sup f, f.apply_symm_apply, f.apply_symm_apply]
    · intro w hxw hwy
      have h1 := hA3.2.2 (f.symm w) (f.symm.monotone hxw) (f.symm.monotone hwy)
      rw [← map_sup f.symm] at h1
      exact (hone_symm w (w ⊔ x')).mpr h1
  · -- (A4)
    intro x x' z hxx' hzx' hnzx
    have hA4 := hAdm.2.2.2 (f.symm x) (f.symm x') (f.symm z)
      ((hone_symm x x').mp hxx') (f.symm.monotone hzx')
      (fun h => hnzx (by simpa using f.monotone h))
    refine ⟨?_, ?_, ?_⟩
    · intro a b hza hbx' hab
      rw [hδ_symm a b hab]
      exact hA4.1 (f.symm a) (f.symm b) (f.symm.monotone hza) (f.symm.monotone hbx')
        (orderIso_covBy f.symm hab)
    · rcases hA4.2.1 with ⟨e₁, heF, heT⟩
      let g₀ : Set.Icc z x' ≃o Set.Icc (f.symm z) (f.symm x') := orderIsoIcc f.symm rfl rfl
      let g₁ : Set.Icc (f.symm z ⊓ f.symm x) (f.symm x') ≃o Set.Icc (z ⊓ x) x' :=
        orderIsoIcc f (by rw [map_inf f, f.apply_symm_apply, f.apply_symm_apply])
          (f.apply_symm_apply x')
      refine ⟨(prodIsoBool g₀).trans (e₁.trans g₁), ?_, ?_⟩
      · intro w
        change f (e₁ (g₀ w, false)).val = w.val ⊓ x
        have hg₀ : (g₀ w).val = f.symm w.val := rfl
        rw [heF, hg₀, map_inf f, f.apply_symm_apply, f.apply_symm_apply]
      · intro w
        change f (e₁ (g₀ w, true)).val = w.val
        have hg₀ : (g₀ w).val = f.symm w.val := rfl
        rw [heT, hg₀]
        exact f.apply_symm_apply w.val
    · intro w hzw hwx'
      have h1 := hA4.2.2 (f.symm w) (f.symm.monotone hzw) (f.symm.monotone hwx')
      rw [← map_inf f.symm] at h1
      exact (hone_symm (w ⊓ x) w).mpr h1

/-- Constant `∞` assignment on a finite lattice with at least two elements is admissible. -/
lemma isAdmissible_of_all_inf {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hcard : 2 ≤ Fintype.card L) (hinf : ∀ a b : L, a ⋖ b → δ a b = false) :
    IsAdmissible L δ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n c hc
    have hpos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hbt : (⊥ : L) = ⊤ := hc.1.symm.trans hc.2.1
      have hsub : Subsingleton L := ⟨fun x y => by
        have hx : x = ⊥ := le_antisymm (le_top.trans hbt.symm.le) bot_le
        have hy : y = ⊥ := le_antisymm (le_top.trans hbt.symm.le) bot_le
        exact hx.trans hy.symm⟩
      have hle1 : Fintype.card L ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    exact ⟨0, hpos, hc.2.2 0 hpos, hinf _ _ (hc.2.2 0 hpos)⟩
  · intro a b ⟨n₁, c₁, hc₁, h1⟩ n₂ c₂ hc₂ i hi
    have hn₁ : n₁ = 0 := by
      by_contra h0
      have hpos : 0 < n₁ := Nat.pos_of_ne_zero h0
      have h10 := h1 0 hpos
      have hf := hinf _ _ h10.1
      rw [h10.2] at hf
      exact Bool.noConfusion hf
    subst hn₁
    have hab : a = b := hc₁.1.symm.trans hc₁.2.1
    subst hab
    have hn₂ : n₂ = 0 := isMaxChain_length_zero_of_eq hc₂
    omega
  · intro x x' _ hxx'
    have hf := hinf x x' hxx'.1
    rw [hxx'.2] at hf
    exact Bool.noConfusion hf
  · intro x x' _ hxx'
    have hf := hinf x x' hxx'.1
    rw [hxx'.2] at hf
    exact Bool.noConfusion hf

/-- Any finite lattice admitting an admissible assignment has at least two elements. -/
lemma two_le_card_of_isAdmissible {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) : 2 ≤ Fintype.card L := by
  by_contra hlt
  have hle1 : Fintype.card L ≤ 1 := by omega
  have hsub : Subsingleton L := Fintype.card_le_one_iff_subsingleton.mp hle1
  have hbt : (⊥ : L) = ⊤ := Subsingleton.elim ⊥ ⊤
  have hc : IsMaxChain (⊥ : L) ⊤ 0 (fun _ => ⊥) :=
    ⟨rfl, hbt, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨i, hi, _⟩ := hAdm.1 0 (fun _ => ⊥) hc
  exact Nat.not_lt_zero i hi

/-! ### Quotients of semimodular lattices and modular lattices -/

lemma map_finset_sup'_const {L M : Type*} [Lattice L] [Lattice M]
    (φ : LatticeHom L M) {s : Finset L} (hs : s.Nonempty) {p : M}
    (hp : ∀ x ∈ s, φ x = p) : φ (s.sup' hs id) = p := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp [hp a (Finset.mem_singleton_self a)]
  | cons a t hat ht ih =>
    rw [Finset.sup'_cons ht, map_sup]
    change φ a ⊔ φ (t.sup' ht id) = p
    rw [hp a (Finset.mem_cons_self a t),
      ih (fun x hx => hp x (Finset.mem_cons_of_mem hx)), sup_idem]

/-- Every homomorphic image of a finite upper semimodular lattice is upper semimodular. -/
lemma isUpperSemimod_of_surj {L M : Type*} [Lattice L] [Fintype L] [Lattice M]
    (φ : LatticeHom L M) (hφ : Function.Surjective φ) (hUSM : IsUpperSemimod L) :
    IsUpperSemimod M := by
  classical
  intro p q₁ q₂ h1 h2 hne
  let S : Finset L := Finset.univ.filter (fun x => φ x = p)
  obtain ⟨x₀, hx₀⟩ := hφ p
  have hS : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩⟩
  let pHat : L := S.sup' hS id
  have hpHat : φ pHat = p :=
    map_finset_sup'_const φ hS fun x hx => (Finset.mem_filter.mp hx).2
  have hpHat_max : ∀ x : L, φ x = p → x ≤ pHat := fun x hx =>
    Finset.le_sup' (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  have hlift : ∀ q : M, p ⋖ q → ∃ a : L, pHat ⋖ a ∧ φ a = q := by
    intro q hpq
    obtain ⟨w, hw⟩ := hφ q
    have hφsup : φ (pHat ⊔ w) = q := by
      rw [map_sup, hpHat, hw, sup_eq_right.mpr hpq.le]
    have hlt : pHat < pHat ⊔ w :=
      lt_of_le_of_ne le_sup_left fun heq => hpq.lt.ne (hpHat.symm.trans ((congrArg φ heq).trans hφsup))
    obtain ⟨a, ha_cov, ha_le⟩ := exists_covBy_le hlt
    have hm1 : p ≤ φ a := hpHat ▸ OrderHomClass.mono φ ha_cov.le
    have hm2 : φ a ≤ q := hφsup ▸ OrderHomClass.mono φ ha_le
    rcases hpq.eq_or_eq hm1 hm2 with hEqP | hEqQ
    · exfalso
      exact not_le_of_gt ha_cov.lt (hpHat_max a hEqP)
    · exact ⟨a, ha_cov, hEqQ⟩
  obtain ⟨a₁, ha₁, hφ₁⟩ := hlift q₁ h1
  obtain ⟨a₂, ha₂, hφ₂⟩ := hlift q₂ h2
  have hane : a₁ ≠ a₂ := fun heq => hne (hφ₁.symm.trans ((congrArg φ heq).trans hφ₂))
  have hcov : a₁ ⋖ a₁ ⊔ a₂ := hUSM pHat a₁ a₂ ha₁ ha₂ hane
  rcases surj_covBy_or_eq φ hφ hcov with heq | hcovM
  · exfalso
    rw [map_sup, hφ₁, hφ₂] at heq
    have hq21 : q₂ ≤ q₁ := le_sup_right.trans heq.symm.le
    rcases h1.eq_or_eq h2.le hq21 with h2p | h21
    · exact h2.lt.ne h2p.symm
    · exact hne h21.symm
  · rwa [map_sup, hφ₁, hφ₂] at hcovM

/-- Order-dual lattice homomorphism `Lᵒᵈ → Mᵒᵈ`. -/
def dualLatticeHom {L M : Type*} [Lattice L] [Lattice M] (φ : LatticeHom L M) :
    LatticeHom Lᵒᵈ Mᵒᵈ where
  toFun x := OrderDual.toDual (φ (OrderDual.ofDual x))
  map_sup' a b := congrArg OrderDual.toDual (map_inf φ (OrderDual.ofDual a) (OrderDual.ofDual b))
  map_inf' a b := congrArg OrderDual.toDual (map_sup φ (OrderDual.ofDual a) (OrderDual.ofDual b))

/-- Every homomorphic image of a finite lower semimodular lattice is lower semimodular. -/
lemma isLowerSemimod_of_surj {L M : Type*} [Lattice L] [Fintype L] [Lattice M]
    (φ : LatticeHom L M) (hφ : Function.Surjective φ) (hLSM : IsLowerSemimod L) :
    IsLowerSemimod M := by
  have hsurj : Function.Surjective (dualLatticeHom φ) := by
    intro y
    obtain ⟨x, hx⟩ := hφ (OrderDual.ofDual y)
    exact ⟨OrderDual.toDual x, congrArg OrderDual.toDual hx⟩
  exact isUpperSemimod_dual_iff.mp
    (isUpperSemimod_of_surj (dualLatticeHom φ) hsurj (isUpperSemimod_dual_iff.mpr hLSM))

/-- Every modular lattice is upper semimodular. -/
lemma isUpperSemimod_of_modular (L : Type*) [Lattice L] [IsModularLattice L] :
    IsUpperSemimod L := by
  intro u a b hua hub hab
  have hlt : a < a ⊔ b := by
    refine lt_of_le_of_ne le_sup_left fun heq => ?_
    have hba : b ≤ a := le_sup_right.trans heq.symm.le
    rcases hua.eq_or_eq hub.le hba with hbu | hba'
    · exact hub.lt.ne hbu.symm
    · exact hab hba'.symm
  refine ⟨hlt, fun x hax hxab => ?_⟩
  have hmod : x ≤ a ⊔ b ⊓ x := by
    have h := IsModularLattice.sup_inf_le_assoc_of_le b hax.le
    rwa [inf_eq_right.mpr hxab.le] at h
  have hubx : u ≤ b ⊓ x := le_inf hub.le (le_trans hua.le hax.le)
  rcases hub.eq_or_eq hubx inf_le_left with hbxu | hbxb
  · rw [hbxu, sup_eq_left.mpr hua.le] at hmod
    exact not_le_of_gt hax hmod
  · have hbx : b ≤ x := hbxb ▸ inf_le_right
    exact not_le_of_gt hxab (sup_le hax.le hbx)

/-! ### Main induction for Theorem 9.4(i) and (ii) -/

lemma thm_doubling_part1 (hF3 : stmt_thm_F3) (hBP : stmt_lem_badpairinv) :
    ∀ A : AdmLat, IsDoubGen A → IsAdmissible A.L A.δ ∧ BadPairFree A.L A.δ := by
  intro A hA
  refine ⟨?_, hBP A hA⟩
  induction hA with
  | base A hcard hinf =>
    exact isAdmissible_of_all_inf hcard hinf
  | step M A C instL instB instF _ hconv hcond htw hiso ih =>
    obtain ⟨instL', instB', htw', hiff⟩ := hF3 M.L M.δ C hconv
    have hAdm' : @IsAdmissible (DoubCarrier M.L C) instL' instB' (doubAssign M.δ) :=
      (hiff ih).mpr hcond
    let eId : @OrderIso (DoubCarrier M.L C) (DoubCarrier M.L C) instL'.toLE instL.toLE :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {u v} => by
          change instL.le u v ↔ instL'.le u v
          rw [htw.1, htw'.1] }
    have hAdmMC : @IsAdmissible (DoubCarrier M.L C) instL instB (doubAssign M.δ) :=
      @isAdmissible_of_iso (DoubCarrier M.L C) (DoubCarrier M.L C) instL' instB' instL instB
        (doubAssign M.δ) (doubAssign M.δ) eId (fun _ _ _ => rfl) hAdm'
    rcases hiso with ⟨eIso, heδ⟩
    exact @isAdmissible_of_iso (DoubCarrier M.L C) A.L instL instB _ _
      (doubAssign M.δ) A.δ eIso heδ hAdmMC

lemma thm_doubling_part2 (hF3 : stmt_thm_F3) :
    ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L],
      (∀ (Q : Type) [Lattice Q] [BoundedOrder Q] [Fintype Q] (φ : LatticeHom L Q),
        Function.Surjective φ → ∀ δQ, IsAdmissible Q δQ → BadPairFree Q δQ) →
      ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩ := by
  suffices h : ∀ n : ℕ, ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L],
      Fintype.card L = n →
      (∀ (Q : Type) [Lattice Q] [BoundedOrder Q] [Fintype Q] (φ : LatticeHom L Q),
        Function.Surjective φ → ∀ δQ, IsAdmissible Q δQ → BadPairFree Q δQ) →
      ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩ from
    fun L _ _ _ hQ δ hAdm => h (Fintype.card L) L rfl hQ δ hAdm
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L _ _ _ hcard hQ δ hAdm
    by_cases hone : ∃ a b : L, IsOneCov δ a b
    · rcases hone with ⟨a, b, hab⟩
      let e : L × L := (a, b)
      have he : IsOneCov δ e.1 e.2 := hab
      have hBP : BadPairFree L δ := hQ L (LatticeHom.id L) Function.surjective_id δ hAdm
      let _ : Lattice (QuotLat δ e) := quotLattice hAdm e
      let _ : BoundedOrder (QuotLat δ e) := quotBoundedOrder hAdm e
      let _ : Fintype (QuotLat δ e) := quotFintype δ e
      let C : Set (QuotLat δ e) := twoElemClasses δ e
      let δM : QuotLat δ e → QuotLat δ e → Bool := quotAssign δ e
      have hconv : IsConvex C := twoElemClasses_convex hAdm hBP e
      have hAdmM : IsAdmissible (QuotLat δ e) δM := isAdmissible_quotAssign hAdm hBP e
      have hlt : Fintype.card (QuotLat δ e) < n := hcard ▸ quotCard_lt he
      have hQM : ∀ (Q : Type) [Lattice Q] [BoundedOrder Q] [Fintype Q]
          (ψ : LatticeHom (QuotLat δ e) Q), Function.Surjective ψ →
          ∀ δQ, IsAdmissible Q δQ → BadPairFree Q δQ := by
        intro Q _ _ _ ψ hψ δQ hAdmQ
        exact hQ Q (ψ.comp (quotHom hAdm e)) (hψ.comp (quotHom_surjective hAdm e)) δQ hAdmQ
      have hGenM : IsDoubGen ⟨QuotLat δ e, δM⟩ :=
        ih (Fintype.card (QuotLat δ e)) hlt (QuotLat δ e) rfl hQM δM hAdmM
      obtain ⟨instL, instB, htw, hiff⟩ := hF3 (QuotLat δ e) δM C hconv
      let iso : @OrderIso L (DoubCarrier (QuotLat δ e) C) _ instL.toLE :=
        quotDoubIso hAdm hBP e instL instB htw
      let instF : Fintype (DoubCarrier (QuotLat δ e) C) := Fintype.ofEquiv L iso.toEquiv
      have hδ_fwd : ∀ u v : L, u ⋖ v → δ u v = doubAssign δM (iso u) (iso v) := fun u v huv =>
        (doubAssign_quotAssign_eq hAdm hBP huv).symm
      have hAdmMC : @IsAdmissible (DoubCarrier (QuotLat δ e) C) instL instB (doubAssign δM) :=
        @isAdmissible_of_iso L (DoubCarrier (QuotLat δ e) C) _ _ instL instB δ (doubAssign δM)
          iso hδ_fwd hAdm
      have hDoubCond : DoubCond δM C := (hiff hAdmM).mp hAdmMC
      have hAdmIso : AdmLatIso
          (@AdmLat.mk (DoubCarrier (QuotLat δ e) C) instL instB instF (doubAssign δM)) ⟨L, δ⟩ := by
        let _ : Lattice (DoubCarrier (QuotLat δ e) C) := instL
        refine ⟨iso.symm, fun x y hxy => ?_⟩
        have hcov : iso.symm x ⋖ iso.symm y := orderIso_covBy iso.symm hxy
        have h := hδ_fwd (iso.symm x) (iso.symm y) hcov
        rw [iso.apply_symm_apply, iso.apply_symm_apply] at h
        exact h.symm
      exact IsDoubGen.step ⟨QuotLat δ e, δM⟩ ⟨L, δ⟩ C instL instB instF hGenM hconv hDoubCond htw
        hAdmIso
    · refine IsDoubGen.base ⟨L, δ⟩ (two_le_card_of_isAdmissible hAdm) fun a b hab => ?_
      cases hδ : δ a b with
      | false => exact hδ
      | true => exact (hone ⟨a, b, hab, hδ⟩).elim

end DoubThm

/-- **Theorem 9.4** (version 3): characterization of doubling-generated admissible assignments,
parameterized by Theorem 9.1 (`hF3`), Lemma 9.2 (`hBP`), and Example 9.6 (`hH2`). -/
theorem thm_doubling_of (hF3 : stmt_thm_F3) (hBP : stmt_lem_badpairinv) (hH2 : stmt_ex_H2) :
    stmt_thm_doubling := by
  have h1 := DoubThm.thm_doubling_part1 hF3 hBP
  have h2 := DoubThm.thm_doubling_part2 hF3
  have h3 : ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L],
      (IsUpperSemimod L ∨ IsLowerSemimod L) → ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩ := by
    intro L _ _ _ hSM δ hAdm
    refine h2 L (fun Q _ _ _ φ hφ δQ hAdmQ => ?_) δ hAdm
    rcases hSM with hUSM | hLSM
    · exact (prop_S1semimod Q δQ hAdmQ (Or.inl (DoubThm.isUpperSemimod_of_surj φ hφ hUSM))).1
    · exact (prop_S1semimod Q δQ hAdmQ (Or.inr (DoubThm.isLowerSemimod_of_surj φ hφ hLSM))).1
  have h4 : ∀ (L : Type) [Lattice L] [BoundedOrder L] [Fintype L] [IsModularLattice L],
      ∀ δ, IsAdmissible L δ → IsDoubGen ⟨L, δ⟩ := by
    intro L _ _ _ _ δ hAdm
    exact h3 L (Or.inl (DoubThm.isUpperSemimod_of_modular L)) δ hAdm
  have h5 : ∃ A : AdmLat, Fintype.card A.L = 14 ∧ IsAdmissible A.L A.δ ∧ ¬ IsDoubGen A := by
    rcases hH2.2 with ⟨instL, instB, instF, _, hcard, hAdm, hnot⟩
    exact ⟨@AdmLat.mk (DoubCarrier (Fin 3 → Bool) h2C) instL instB instF twistedAssign,
      hcard, hAdm, hnot⟩
  exact ⟨h1, h2, h3, h4, h5⟩

end ISP
