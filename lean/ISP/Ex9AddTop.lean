import ISP.SpecEx9
import ISP.DoubF3

/-!
# `𝒪(1 ⊕ Q)` and `𝒪(Q ⊕ 1)` as doublings of the bottom and the top of `𝒪(Q)`

* `liftB S = {⊥} ∪ S` and `liftT S = S` embed `𝒪(Q)` into `𝒪(1 ⊕ Q)` (`1 ⊕ Q = WithBot Q`) and `𝒪(Q ⊕ 1)`
  (`Q ⊕ 1 = WithTop Q`).
* `eB : 𝒪(Q)[{⊥}] → 𝒪(1 ⊕ Q)` sends `(∅, 0)` to `∅` and every other `u` to `liftB (π u)`; `eT : 𝒪(Q)[{Q}] → 𝒪(Q ⊕ 1)`
  sends `(Q, 1)` to `Q ⊕ 1` and every other `u` to `liftT (π u)`. Both are order isomorphisms
  (`OrderEmbedding.ofMapLEIff` and surjectivity), the new cover goes to the cover adding the new point (label `1`),
  and a lifted cover `S ⋖ T` goes to a cover with the same new point of `Q`.
* `ex9_addtop`: the statement of `ISP/SpecEx9.lean`; `{⊥}` and `{⊤}` are convex and satisfy `(D1)`–`(D3)` for every
  assignment.
-/

namespace ISP
namespace Ex9

open DoubCore

variable {Q : Type} [PartialOrder Q]

/-! ### Embeddings `𝒪(Q) → 𝒪(1 ⊕ Q)`, `𝒪(Q) → 𝒪(Q ⊕ 1)` -/

/-- `S ↦ {⊥} ∪ S` in `𝒪(1 ⊕ Q)`. -/
def liftB (S : LowerSet Q) : LowerSet (WithBot Q) where
  carrier := {x | ∀ q : Q, x = (q : WithBot Q) → q ∈ S}
  lower' := by
    intro a b hba ha q hq
    subst hq
    cases a with
    | bot => exact absurd hba (WithBot.not_coe_le_bot q)
    | coe p => exact S.lower (WithBot.coe_le_coe.mp hba) (ha p rfl)

/-- `S ↦ S` in `𝒪(Q ⊕ 1)`. -/
def liftT (S : LowerSet Q) : LowerSet (WithTop Q) where
  carrier := {x | ∃ q : Q, x = (q : WithTop Q) ∧ q ∈ S}
  lower' := by
    rintro a b hba ⟨q, rfl, hq⟩
    cases b with
    | top => exact absurd hba (WithTop.not_top_le_coe q)
    | coe p => exact ⟨p, rfl, S.lower (WithTop.coe_le_coe.mp hba) hq⟩

/-- `T ↦ T ∩ Q` for `T ∈ 𝒪(1 ⊕ Q)`. -/
def preB (T : LowerSet (WithBot Q)) : LowerSet Q where
  carrier := {q | (q : WithBot Q) ∈ T}
  lower' := fun _ _ hba ha => T.lower (WithBot.coe_le_coe.mpr hba) ha

/-- `T ↦ T ∩ Q` for `T ∈ 𝒪(Q ⊕ 1)`. -/
def preT (T : LowerSet (WithTop Q)) : LowerSet Q where
  carrier := {q | (q : WithTop Q) ∈ T}
  lower' := fun _ _ hba ha => T.lower (WithTop.coe_le_coe.mpr hba) ha

lemma bot_mem_liftB (S : LowerSet Q) : (⊥ : WithBot Q) ∈ liftB S := fun _ h => absurd h WithBot.bot_ne_coe

lemma top_not_mem_liftT (S : LowerSet Q) : (⊤ : WithTop Q) ∉ liftT S := fun ⟨_, h, _⟩ =>
  WithTop.top_ne_coe h

lemma coe_mem_liftB {S : LowerSet Q} {q : Q} : (q : WithBot Q) ∈ liftB S ↔ q ∈ S :=
  ⟨fun h => h q rfl, fun h q' hq' => by obtain rfl := WithBot.coe_injective hq'; exact h⟩

lemma coe_mem_liftT {S : LowerSet Q} {q : Q} : (q : WithTop Q) ∈ liftT S ↔ q ∈ S :=
  ⟨fun ⟨q', hq', h⟩ => by obtain rfl := WithTop.coe_injective hq'; exact h, fun h => ⟨q, rfl, h⟩⟩

lemma liftB_le_iff {S T : LowerSet Q} : liftB S ≤ liftB T ↔ S ≤ T := by
  show (∀ ⦃x⦄, x ∈ liftB S → x ∈ liftB T) ↔ (∀ ⦃q⦄, q ∈ S → q ∈ T)
  refine ⟨fun h q hq => coe_mem_liftB.mp (h (coe_mem_liftB.mpr hq)), fun h x hx => ?_⟩
  cases x with
  | bot => exact bot_mem_liftB T
  | coe p => exact coe_mem_liftB.mpr (h (coe_mem_liftB.mp hx))

lemma liftT_le_iff {S T : LowerSet Q} : liftT S ≤ liftT T ↔ S ≤ T := by
  show (∀ ⦃x⦄, x ∈ liftT S → x ∈ liftT T) ↔ (∀ ⦃q⦄, q ∈ S → q ∈ T)
  refine ⟨fun h q hq => coe_mem_liftT.mp (h (coe_mem_liftT.mpr hq)), fun h x hx => ?_⟩
  obtain ⟨q, rfl, hq⟩ := hx
  exact coe_mem_liftT.mpr (h hq)

lemma liftB_not_le_bot (S : LowerSet Q) : ¬ liftB S ≤ ⊥ := fun h => by
  have := h (bot_mem_liftB S)
  simp at this

lemma top_not_le_liftT (S : LowerSet Q) : ¬ (⊤ : LowerSet (WithTop Q)) ≤ liftT S := fun h =>
  top_not_mem_liftT S (h (by simp))

lemma liftB_preB {T : LowerSet (WithBot Q)} (hbot : (⊥ : WithBot Q) ∈ T) : liftB (preB T) = T := by
  refine SetLike.ext fun x => ?_
  cases x with
  | bot => exact ⟨fun _ => hbot, fun _ => bot_mem_liftB _⟩
  | coe p => exact coe_mem_liftB

lemma liftT_preT {T : LowerSet (WithTop Q)} (htop : (⊤ : WithTop Q) ∉ T) : liftT (preT T) = T := by
  refine SetLike.ext fun x => ?_
  cases x with
  | top => exact ⟨fun h => absurd h (top_not_mem_liftT _), fun h => absurd h htop⟩
  | coe p => exact coe_mem_liftT

lemma labelAssign_liftB (κ : Q → Bool) (S T : LowerSet Q) :
    labelAssign (botLabel κ) (liftB S) (liftB T) = labelAssign κ S T := by
  unfold labelAssign
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨p, hpT, hpS, hκ⟩
    cases p with
    | bot => exact absurd (bot_mem_liftB S) hpS
    | coe q => exact ⟨q, coe_mem_liftB.mp hpT, fun hq => hpS (coe_mem_liftB.mpr hq), hκ⟩
  · rintro ⟨q, hqT, hqS, hκ⟩
    exact ⟨(q : WithBot Q), coe_mem_liftB.mpr hqT, fun h => hqS (coe_mem_liftB.mp h), hκ⟩

lemma labelAssign_liftT (κ : Q → Bool) (S T : LowerSet Q) :
    labelAssign (topLabel κ) (liftT S) (liftT T) = labelAssign κ S T := by
  unfold labelAssign
  refine decide_eq_decide.mpr ⟨?_, ?_⟩
  · rintro ⟨p, hpT, hpS, hκ⟩
    obtain ⟨q, rfl, hq⟩ := hpT
    exact ⟨q, hq, fun hq' => hpS (coe_mem_liftT.mpr hq'), hκ⟩
  · rintro ⟨q, hqT, hqS, hκ⟩
    exact ⟨(q : WithTop Q), coe_mem_liftT.mpr hqT, fun h => hqS (coe_mem_liftT.mp h), hκ⟩

/-- The element `(m, 0)` of a doubling. -/
def dcLow {M : Type*} {C : Set M} (m : M) : DoubCarrier M C := ⟨(m, false), Or.inr rfl⟩

lemma labelAssign_bot_liftB (κ : Q → Bool) : labelAssign (botLabel κ) ⊥ (liftB ⊥) = true := by
  unfold labelAssign
  simp only [decide_eq_true_eq]
  exact ⟨⊥, bot_mem_liftB _, fun h => by simp at h, rfl⟩

lemma labelAssign_liftT_top (κ : Q → Bool) : labelAssign (topLabel κ) (liftT ⊤) ⊤ = true := by
  unfold labelAssign
  simp only [decide_eq_true_eq]
  exact ⟨⊤, by simp, top_not_mem_liftT _, rfl⟩

/-! ### Doubling the bottom -/

/-- `𝒪(Q)[{⊥}] → 𝒪(1 ⊕ Q)`. -/
noncomputable def eB (u : DoubCarrier (LowerSet Q) {⊥}) : LowerSet (WithBot Q) := by
  classical exact if u.val.1 = ⊥ ∧ u.val.2 = false then ⊥ else liftB u.val.1

lemma eB_bot {u : DoubCarrier (LowerSet Q) {⊥}} (h : u.val.1 = ⊥ ∧ u.val.2 = false) : eB u = ⊥ := by
  unfold eB
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

lemma eB_lift {u : DoubCarrier (LowerSet Q) {⊥}} (h : ¬ (u.val.1 = ⊥ ∧ u.val.2 = false)) :
    eB u = liftB u.val.1 := by
  unfold eB
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

lemma eB_surj : Function.Surjective (eB (Q := Q)) := by
  intro T
  by_cases hT0 : T = ⊥
  · exact ⟨dcLow ⊥, by rw [eB_bot (u := dcLow ⊥) ⟨rfl, rfl⟩, hT0]⟩
  · have hne : ∃ x, x ∈ T := by
      by_contra hcon
      refine hT0 (SetLike.ext fun x => ⟨fun hx => absurd ⟨x, hx⟩ hcon, fun hx => ?_⟩)
      simp at hx
    obtain ⟨x, hx⟩ := hne
    have hTe := liftB_preB (T.lower bot_le hx)
    by_cases hS : preB T = ⊥
    · refine ⟨doubTop ⊥ (Set.mem_singleton _), ?_⟩
      rw [eB_lift (u := doubTop ⊥ (Set.mem_singleton _)) (fun h => Bool.noConfusion h.2)]
      show liftB ⊥ = T
      rw [← hS, hTe]
    · refine ⟨dcLow (preB T), ?_⟩
      rw [eB_lift (u := dcLow (preB T)) (fun h => hS h.1)]
      exact hTe

variable [instL : Lattice (DoubCarrier (LowerSet Q) {⊥})] [instB : BoundedOrder (DoubCarrier (LowerSet Q) {⊥})]

lemma eB_le_iff (hT : IsTwistedLat (fun _ _ => False) instL instB) (u v : DoubCarrier (LowerSet Q) {⊥}) :
    eB u ≤ eB v ↔ u ≤ v := by
  rw [le_iff_twistLE hT]
  by_cases hu : u.val.1 = ⊥ ∧ u.val.2 = false
  · rw [eB_bot hu]
    refine ⟨fun _ => ⟨hu.1.trans_le bot_le, fun h => ?_⟩, fun _ => bot_le⟩
    rw [hu.2] at h
    exact absurd h Bool.false_ne_true
  · rw [eB_lift hu]
    by_cases hv : v.val.1 = ⊥ ∧ v.val.2 = false
    · rw [eB_bot hv]
      refine ⟨fun h => absurd h (liftB_not_le_bot _), fun ⟨h1, h2⟩ => ?_⟩
      exfalso
      have hu1 : u.val.1 = ⊥ := le_bot_iff.mp (h1.trans_eq hv.1)
      have hu2 : u.val.2 = true := by
        cases h : u.val.2
        · exact absurd ⟨hu1, h⟩ hu
        · rfl
      exact h2 hu2 (by rw [hv.1]; exact Set.mem_singleton _) hv.2
    · rw [eB_lift hv, liftB_le_iff]
      exact ⟨fun h => ⟨h, fun _ hvC hv2 => hv ⟨hvC, hv2⟩⟩, fun h => h.1⟩

lemma eB_assign (κ : Q → Bool) (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (u v : DoubCarrier (LowerSet Q) {⊥}) (huv : u ⋖ v) :
    doubAssign (labelAssign κ) u v = labelAssign (botLabel κ) (eB u) (eB v) := by
  have hC : IsConvex ({⊥} : Set (LowerSet Q)) := fun _ _ c _ hc _ hbc =>
    le_bot_iff.mp (hbc.trans_eq (hc : c = ⊥))
  by_cases heq : doubProj u = doubProj v
  · rw [doubAssign_eq_true_of_proj_eq heq]
    obtain ⟨hc, hu, hv⟩ := eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT huv heq
    have hu1 : u.val.1 = ⊥ := hc
    have hu2 : u.val.2 = false := by rw [hu]; rfl
    have hv1 : v.val.1 = ⊥ := heq.symm.trans hc
    have hv2 : v.val.2 = true := by rw [hv]; rfl
    rw [eB_bot ⟨hu1, hu2⟩, eB_lift (u := v) (fun h => by rw [hv2] at h; exact Bool.noConfusion h.2), hv1]
    exact (labelAssign_bot_liftB κ).symm
  · rw [doubAssign_eq_of_proj_ne heq]
    have hle := (le_iff_twistLE hT u v).mp huv.le
    have hu : ¬ (u.val.1 = ⊥ ∧ u.val.2 = false) := by
      rintro ⟨hu1, hu2⟩
      let w : DoubCarrier (LowerSet Q) {⊥} := ⟨(⊥, true), Or.inl (Set.mem_singleton _)⟩
      have hvne : v.val.1 ≠ ⊥ := fun h => heq (hu1.trans h.symm)
      have h1 : u < w := lt_of_le_of_ne ((le_iff_twistLE hT u w).mpr ⟨hu1.trans_le bot_le, fun h => by
        rw [hu2] at h; exact absurd h Bool.false_ne_true⟩)
        (fun h => Bool.noConfusion
          ((congrArg (fun x : DoubCarrier (LowerSet Q) {⊥} => x.val.2) h).symm.trans hu2 : true = false))
      have h2 : w < v := lt_of_le_of_ne ((le_iff_twistLE hT w v).mpr ⟨bot_le, fun _ hvC _ => hvne hvC⟩)
        (fun h => hvne (by rw [← h]))
      exact huv.2 h1 h2
    have hv : ¬ (v.val.1 = ⊥ ∧ v.val.2 = false) := by
      rintro ⟨hv1, _⟩
      exact heq ((le_bot_iff.mp (hle.1.trans_eq hv1)).trans hv1.symm)
    rw [eB_lift hu, eB_lift hv]
    exact (labelAssign_liftB κ _ _).symm

end Ex9

/-! ### Doubling the top -/

namespace Ex9

open DoubCore

variable {Q : Type} [PartialOrder Q]

/-- `𝒪(Q)[{Q}] → 𝒪(Q ⊕ 1)`. -/
noncomputable def eT (u : DoubCarrier (LowerSet Q) {⊤}) : LowerSet (WithTop Q) := by
  classical exact if u.val.1 = ⊤ ∧ u.val.2 = true then ⊤ else liftT u.val.1

lemma eT_top {u : DoubCarrier (LowerSet Q) {⊤}} (h : u.val.1 = ⊤ ∧ u.val.2 = true) : eT u = ⊤ := by
  unfold eT
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

lemma eT_lift {u : DoubCarrier (LowerSet Q) {⊤}} (h : ¬ (u.val.1 = ⊤ ∧ u.val.2 = true)) :
    eT u = liftT u.val.1 := by
  unfold eT
  exact ite_eq_right_of_eq_false _ _ (eq_false h)

lemma eT_surj : Function.Surjective (eT (Q := Q)) := by
  intro T
  by_cases hTt : (⊤ : WithTop Q) ∈ T
  · refine ⟨doubTop ⊤ (Set.mem_singleton _), ?_⟩
    rw [eT_top (u := doubTop ⊤ (Set.mem_singleton _)) ⟨rfl, rfl⟩]
    exact (SetLike.ext fun x => ⟨fun _ => T.lower le_top hTt, fun _ => by simp⟩)
  · have hTe := liftT_preT hTt
    by_cases hS : preT T = ⊤
    · refine ⟨dcLow ⊤, ?_⟩
      rw [eT_lift (u := dcLow ⊤) (fun h => Bool.noConfusion h.2)]
      show liftT ⊤ = T
      rw [← hS, hTe]
    · refine ⟨dcLow (preT T), ?_⟩
      rw [eT_lift (u := dcLow (preT T)) (fun h => hS h.1)]
      exact hTe

variable [instL : Lattice (DoubCarrier (LowerSet Q) {⊤})] [instB : BoundedOrder (DoubCarrier (LowerSet Q) {⊤})]

lemma eT_le_iff (hT : IsTwistedLat (fun _ _ => False) instL instB) (u v : DoubCarrier (LowerSet Q) {⊤}) :
    eT u ≤ eT v ↔ u ≤ v := by
  rw [le_iff_twistLE hT]
  by_cases hv : v.val.1 = ⊤ ∧ v.val.2 = true
  · rw [eT_top hv]
    refine ⟨fun _ => ⟨le_top.trans_eq hv.1.symm, fun _ _ h => ?_⟩, fun _ => le_top⟩
    rw [hv.2] at h
    exact absurd h.symm Bool.false_ne_true
  · rw [eT_lift hv]
    by_cases hu : u.val.1 = ⊤ ∧ u.val.2 = true
    · rw [eT_top hu]
      refine ⟨fun h => absurd h (top_not_le_liftT _), fun ⟨h1, h2⟩ => ?_⟩
      exfalso
      have hv1 : v.val.1 = ⊤ := top_le_iff.mp (hu.1.symm.trans_le h1)
      have hv2 : v.val.2 = false := by
        cases h : v.val.2
        · rfl
        · exact absurd ⟨hv1, h⟩ hv
      exact h2 hu.2 (by rw [hv1]; exact Set.mem_singleton _) hv2
    · rw [eT_lift hu, liftT_le_iff]
      exact ⟨fun h => ⟨h, fun hu2 _ _ => hu ⟨doubCarrier_mem_of_snd_true hu2, hu2⟩⟩, fun h => h.1⟩

lemma eT_assign (κ : Q → Bool) (hT : IsTwistedLat (fun _ _ => False) instL instB)
    (u v : DoubCarrier (LowerSet Q) {⊤}) (huv : u ⋖ v) :
    doubAssign (labelAssign κ) u v = labelAssign (topLabel κ) (eT u) (eT v) := by
  have hC : IsConvex ({⊤} : Set (LowerSet Q)) := fun a _ _ ha _ hab _ =>
    top_le_iff.mp ((ha : a = ⊤).symm.trans_le hab)
  by_cases heq : doubProj u = doubProj v
  · rw [doubAssign_eq_true_of_proj_eq heq]
    obtain ⟨hc, hu, hv⟩ := eq_doubBot_doubTop_of_covBy_proj_eq (twistCond_of_isConvex hC) hT huv heq
    have hu1 : u.val.1 = ⊤ := hc
    have hu2 : u.val.2 = false := by rw [hu]; rfl
    have hv1 : v.val.1 = ⊤ := heq.symm.trans hc
    have hv2 : v.val.2 = true := by rw [hv]; rfl
    rw [eT_lift (u := u) (fun h => by rw [hu2] at h; exact Bool.noConfusion h.2), eT_top ⟨hv1, hv2⟩, hu1]
    exact (labelAssign_liftT_top κ).symm
  · rw [doubAssign_eq_of_proj_ne heq]
    have hle := (le_iff_twistLE hT u v).mp huv.le
    have hv : ¬ (v.val.1 = ⊤ ∧ v.val.2 = true) := by
      rintro ⟨hv1, hv2⟩
      let w : DoubCarrier (LowerSet Q) {⊤} := ⟨(⊤, false), Or.inr rfl⟩
      have hune : u.val.1 ≠ ⊤ := fun h => heq (h.trans hv1.symm)
      have h1 : u < w := lt_of_le_of_ne ((le_iff_twistLE hT u w).mpr ⟨le_top, fun hu2 _ _ =>
        hune (doubCarrier_mem_of_snd_true hu2)⟩) (fun h => hune (by rw [h]))
      have h2 : w < v := lt_of_le_of_ne ((le_iff_twistLE hT w v).mpr ⟨hv1.symm.le,
        fun h => Bool.noConfusion h⟩)
        (fun h => Bool.noConfusion
          ((congrArg (fun x : DoubCarrier (LowerSet Q) {⊤} => x.val.2) h).trans hv2 : false = true))
      exact huv.2 h1 h2
    have hu : ¬ (u.val.1 = ⊤ ∧ u.val.2 = true) := by
      rintro ⟨hu1, _⟩
      exact heq (hu1.trans (top_le_iff.mp (hu1.symm.trans_le hle.1)).symm)
    rw [eT_lift hu, eT_lift hv]
    exact (labelAssign_liftT κ _ _).symm

end Ex9

/-! ### The statement -/

open Ex9 DoubCore

lemma doubCond_bot {Q : Type} [PartialOrder Q] (δ : LowerSet Q → LowerSet Q → Bool) :
    DoubCond δ ({⊥} : Set (LowerSet Q)) := fun p q h =>
  ⟨fun ⟨hp, hq⟩ => h.1.lt.ne ((hp : p = ⊥).trans (hq : q = ⊥).symm),
    fun ⟨c, hc, hpc, _⟩ => le_bot_iff.mp (hpc.trans_eq (hc : c = ⊥)),
    fun ⟨c, hc, _, hcp⟩ => absurd ((hc : c = ⊥).trans_le bot_le) hcp⟩

lemma doubCond_top {Q : Type} [PartialOrder Q] (δ : LowerSet Q → LowerSet Q → Bool) :
    DoubCond δ ({⊤} : Set (LowerSet Q)) := fun p q h =>
  ⟨fun ⟨hp, hq⟩ => h.1.lt.ne ((hp : p = ⊤).trans (hq : q = ⊤).symm),
    fun ⟨c, hc, _, hqc⟩ => absurd (le_top.trans_eq (hc : c = ⊤).symm) hqc,
    fun ⟨c, hc, hcq, _⟩ => top_le_iff.mp ((hc : c = ⊤).symm.trans_le hcq)⟩

/-- **`𝒪(1 ⊕ Q)` and `𝒪(Q ⊕ 1)`**: with the gap assignments of the operators of Proposition 5.2 they are the
doublings of the bottom and the top of `𝒪(Q)`, hence doubling-generated if the assignment on `𝒪(Q)` is. -/
theorem ex9_addtop : stmt_ex9_addtop := by
  intro Q _ _ κ
  have isoB : ∀ (instL : Lattice (DoubCarrier (LowerSet Q) {⊥}))
      (instB : BoundedOrder (DoubCarrier (LowerSet Q) {⊥})) (instF : Fintype (DoubCarrier (LowerSet Q) {⊥})),
      IsTwistedLat (fun _ _ => False) instL instB →
      AdmLatIso (@AdmLat.mk (DoubCarrier (LowerSet Q) {⊥}) instL instB instF (doubAssign (labelAssign κ)))
        ⟨LowerSet (WithBot Q), labelAssign (botLabel κ)⟩ := fun instL instB instF hT =>
    ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff eB (eB_le_iff hT)) eB_surj,
      fun u v huv => eB_assign κ hT u v huv⟩
  have isoT : ∀ (instL : Lattice (DoubCarrier (LowerSet Q) {⊤}))
      (instB : BoundedOrder (DoubCarrier (LowerSet Q) {⊤})) (instF : Fintype (DoubCarrier (LowerSet Q) {⊤})),
      IsTwistedLat (fun _ _ => False) instL instB →
      AdmLatIso (@AdmLat.mk (DoubCarrier (LowerSet Q) {⊤}) instL instB instF (doubAssign (labelAssign κ)))
        ⟨LowerSet (WithTop Q), labelAssign (topLabel κ)⟩ := fun instL instB instF hT =>
    ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff eT (eT_le_iff hT)) eT_surj,
      fun u v huv => eT_assign κ hT u v huv⟩
  refine ⟨isoB, isoT, fun hgen => ⟨?_, ?_⟩⟩
  · have hC : IsConvex ({⊥} : Set (LowerSet Q)) := fun _ _ c _ hc _ hbc =>
      le_bot_iff.mp (hbc.trans_eq (hc : c = ⊥))
    have hR := twistCond_of_isConvex hC
    have : Finite (DoubCarrier (LowerSet Q) {⊥}) :=
      inferInstanceAs (Finite {p : LowerSet Q × Bool // p.1 ∈ ({⊥} : Set (LowerSet Q)) ∨ p.2 = false})
    exact IsDoubGen.step ⟨LowerSet Q, labelAssign κ⟩ _ {⊥} (twistedLattice hR) (twistedBoundedOrder hR)
      (Fintype.ofFinite _) hgen hC (doubCond_bot _) (isTwistedLat_twisted hR)
      (isoB _ _ _ (isTwistedLat_twisted hR))
  · have hC : IsConvex ({⊤} : Set (LowerSet Q)) := fun a _ _ ha _ hab _ =>
      top_le_iff.mp ((ha : a = ⊤).symm.trans_le hab)
    have hR := twistCond_of_isConvex hC
    have : Finite (DoubCarrier (LowerSet Q) {⊤}) :=
      inferInstanceAs (Finite {p : LowerSet Q × Bool // p.1 ∈ ({⊤} : Set (LowerSet Q)) ∨ p.2 = false})
    exact IsDoubGen.step ⟨LowerSet Q, labelAssign κ⟩ _ {⊤} (twistedLattice hR) (twistedBoundedOrder hR)
      (Fintype.ofFinite _) hgen hC (doubCond_top _) (isTwistedLat_twisted hR)
      (isoT _ _ _ (isTwistedLat_twisted hR))

end ISP
