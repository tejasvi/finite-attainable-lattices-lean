import ISP.DoubDual

/-!
# Proposition 9.3: semimodular admissible assignments are bad-pair-free

If `(L, δ)` is an admissible assignment on a finite upper or lower semimodular lattice `L`, then
`(L, δ)` is bad-pair-free, and every maximal chain of `L` contains a unique cover from each
translation class `Π(e)` of `1`-covers.
-/

namespace ISP

namespace DoubThm

/-! ### Counting covers along maximal chains -/

/-- Indicator `{0, 1}` of a proposition. -/
noncomputable def stepInd (p : Prop) : ℕ := by
  classical exact if p then 1 else 0

lemma stepInd_congr {p q : Prop} (h : p ↔ q) : stepInd p = stepInd q := by
  classical
  unfold stepInd
  by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

lemma stepInd_pos {p : Prop} (h : p) : stepInd p = 1 := by
  classical simp [stepInd, h]

lemma stepInd_neg {p : Prop} (h : ¬ p) : stepInd p = 0 := by
  classical simp [stepInd, h]

/-- Number of steps in a chain `c` of length `n` satisfying predicate `P`. -/
noncomputable def chainCount {L : Type*} (P : L × L → Prop) (n : ℕ) (c : ℕ → L) : ℕ :=
  ∑ i ∈ Finset.range n, stepInd (P (c i, c (i + 1)))

lemma chainCount_succ {L : Type*} (P : L × L → Prop) (n : ℕ) (c : ℕ → L) :
    chainCount P (n + 1) c =
      stepInd (P (c 0, c 1)) + chainCount P n (fun i => c (i + 1)) := by
  unfold chainCount
  rw [Finset.sum_range_succ', add_comm]

lemma chainCount_cons {L : Type*} (P : L × L → Prop) (a : L) (n : ℕ) (c : ℕ → L) :
    chainCount P (n + 1) (chainCons a c) =
      stepInd (P (a, c 0)) + chainCount P n c := by
  rw [chainCount_succ]
  rfl

lemma chainCount_concat {L : Type*} [PartialOrder L] (P : L × L → Prop)
    {a b d : L} {n₁ n₂ : ℕ} {c₁ c₂ : ℕ → L}
    (h₁ : IsMaxChain a b n₁ c₁) (h₂ : IsMaxChain b d n₂ c₂) :
    chainCount P (n₁ + n₂) (chainConcat n₁ c₁ c₂) = chainCount P n₁ c₁ + chainCount P n₂ c₂ := by
  unfold chainCount
  rw [Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n₁ := Finset.mem_range.mp hi
    have hle1 : i ≤ n₁ := le_of_lt hi'
    have hle2 : i + 1 ≤ n₁ := hi'
    simp [chainConcat, hle1, hle2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    unfold chainConcat
    by_cases hj : j = 0
    · subst hj
      have hnot : ¬ n₁ + 1 ≤ n₁ := by omega
      simp [hnot, h₁.2.1, h₂.1]
    · have hnot1 : ¬ n₁ + j ≤ n₁ := by omega
      have hnot2 : ¬ n₁ + j + 1 ≤ n₁ := by omega
      have hsub : n₁ + j + 1 - n₁ = j + 1 := by omega
      simp [hnot1, hnot2, hsub]

lemma chainCount_eq_zero_of_forall_not {L : Type*} (P : L × L → Prop) {n : ℕ} {c : ℕ → L}
    (h : ∀ i < n, ¬ P (c i, c (i + 1))) : chainCount P n c = 0 := by
  unfold chainCount
  refine Finset.sum_eq_zero fun i hi => stepInd_neg (h i (Finset.mem_range.mp hi))

lemma exists_of_chainCount_pos {L : Type*} {P : L × L → Prop} {n : ℕ} {c : ℕ → L}
    (h : 0 < chainCount P n c) : ∃ i < n, P (c i, c (i + 1)) := by
  by_contra hnone
  have hnone' : ∀ i < n, ¬ P (c i, c (i + 1)) := fun i hi hp => hnone ⟨i, hi, hp⟩
  have hz := chainCount_eq_zero_of_forall_not P hnone'
  omega

/-! ### Upper semimodular case of Proposition 9.3 -/

/-- Across an upper-semimodular diamond `u ⋖ a, u ⋖ b, a ≠ b, b ⋖ a ⊔ b`,
membership in a `1`-cover translation class `Π(e)` is preserved along opposite sides. -/
lemma diamond_sameClass_iff {L : Type*} [Lattice L] [BoundedOrder L] {δ : L → L → Bool}
    (hAdm : IsAdmissible L δ) {e : L × L} (he : IsOneCov δ e.1 e.2)
    {u a b : L} (hua : u ⋖ a) (hub : u ⋖ b) (hab : a ≠ b) (hbab : b ⋖ a ⊔ b) :
    SameClass L δ e (u, a) ↔ SameClass L δ e (b, a ⊔ b) := by
  have hnab : ¬ a ≤ b := by
    intro hle
    rcases hub.eq_or_eq hua.le hle with h | h
    · exact hua.lt.ne h.symm
    · exact hab h
  have hinf : a ⊓ b = u := by
    rcases hua.eq_or_eq (le_inf hua.le hub.le) inf_le_left with h | h
    · exact h
    · exact (hnab (h ▸ inf_le_right)).elim
  constructor
  · intro h
    have hua1 : IsOneCov δ u a := (SameClass.isOneCov_iff h).mp he
    have hA3 := hAdm.2.2.1 u a b hua1 hub.le hnab
    have hbab1 : IsOneCov δ b (a ⊔ b) := by
      simpa [sup_comm] using hA3.2.2 b hub.le le_rfl
    have hup : IsUpTrans (u, a) (b, a ⊔ b) :=
      ⟨hua, hbab, hub.le, hnab, sup_comm a b⟩
    exact Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.rel _ _ ⟨hua1, hbab1, Or.inl hup⟩)
  · intro h
    have hbab1 : IsOneCov δ b (a ⊔ b) := (SameClass.isOneCov_iff h).mp he
    have hA4 := hAdm.2.2.2 b (a ⊔ b) a hbab1 le_sup_left hnab
    have hua1 : IsOneCov δ u a := by
      simpa [hinf] using hA4.2.2 a le_rfl le_sup_left
    have hdown : IsDownTrans (b, a ⊔ b) (u, a) :=
      ⟨hbab, hua, le_sup_left, hnab, hinf.symm⟩
    exact Relation.EqvGen.trans _ _ _ h
      (Relation.EqvGen.rel _ _ ⟨hbab1, hua1, Or.inr hdown⟩)

/-- In an upper semimodular admissible lattice, any two maximal chains of `[u, v]` contain the same
number of covers from `Π(e)`. -/
lemma chainCount_eq_of_upperSemimod {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e : L × L} (he : IsOneCov δ e.1 e.2) :
    ∀ {u v : L} {n₁ n₂ : ℕ} {c₁ c₂ : ℕ → L},
      IsMaxChain u v n₁ c₁ → IsMaxChain u v n₂ c₂ →
      chainCount (SameClass L δ e) n₁ c₁ = chainCount (SameClass L δ e) n₂ c₂ := by
  classical
  set P : L × L → Prop := SameClass L δ e
  suffices h : ∀ k : ℕ, ∀ u v : L, intervalCard u v = k →
      ∀ n₁ n₂ c₁ c₂, IsMaxChain u v n₁ c₁ → IsMaxChain u v n₂ c₂ →
        chainCount P n₁ c₁ = chainCount P n₂ c₂ from
    fun {u v n₁ n₂ c₁ c₂} h₁ h₂ => h (intervalCard u v) u v rfl n₁ n₂ c₁ c₂ h₁ h₂
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u v hk n₁ n₂ c₁ c₂ hc₁ hc₂
    by_cases huv : u = v
    · subst huv
      rw [isMaxChain_length_zero_of_eq hc₁, isMaxChain_length_zero_of_eq hc₂]
      simp [chainCount]
    · have hn₁ : n₁ ≠ 0 := by
        intro h0; subst h0; exact huv (hc₁.1.symm.trans hc₁.2.1)
      have hn₂ : n₂ ≠ 0 := by
        intro h0; subst h0; exact huv (hc₂.1.symm.trans hc₂.2.1)
      obtain ⟨m₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₁
      obtain ⟨m₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₂
      set a := c₁ 1
      set b := c₂ 1
      have hua : u ⋖ a := hc₁.1 ▸ hc₁.2.2 0 (Nat.zero_lt_succ m₁)
      have hub : u ⋖ b := hc₂.1 ▸ hc₂.2.2 0 (Nat.zero_lt_succ m₂)
      have hav : a ≤ v := hc₁.2.1 ▸ isMaxChain_mono hc₁ (Nat.succ_le_succ (Nat.zero_le m₁)) le_rfl
      have hbv : b ≤ v := hc₂.2.1 ▸ isMaxChain_mono hc₂ (Nat.succ_le_succ (Nat.zero_le m₂)) le_rfl
      have ht₁ := isMaxChain_tail hc₁
      have ht₂ := isMaxChain_tail hc₂
      have hka : intervalCard a v < k := hk ▸ intervalCard_lt_left hua.lt hav
      have hkb : intervalCard b v < k := hk ▸ intervalCard_lt_left hub.lt hbv
      by_cases hab : a = b
      · rw [chainCount_succ, chainCount_succ, hc₁.1, hc₂.1]
        have ht₂' : IsMaxChain a v m₂ (fun i => c₂ (i + 1)) := hab ▸ ht₂
        have htail : chainCount P m₁ (fun i => c₁ (i + 1)) =
            chainCount P m₂ (fun i => c₂ (i + 1)) :=
          ih (intervalCard a v) hka a v rfl m₁ m₂ _ _ ht₁ ht₂'
        have hc12 : c₁ 1 = c₂ 1 := hab
        rw [hc12, htail]
      · have haab : a ⋖ a ⊔ b := hUSM u a b hua hub hab
        have hbab : b ⋖ a ⊔ b := by
          simpa [sup_comm] using hUSM u b a hub hua (Ne.symm hab)
        have habv : a ⊔ b ≤ v := sup_le hav hbv
        obtain ⟨n₃, c₃, hc₃⟩ := exists_maxChain habv
        have hd₁ : IsMaxChain a v (n₃ + 1) (chainCons a c₃) := isMaxChain_cons haab hc₃
        have hd₂ : IsMaxChain b v (n₃ + 1) (chainCons b c₃) := isMaxChain_cons hbab hc₃
        have heq₁ : chainCount P m₁ (fun i => c₁ (i + 1)) =
            chainCount P (n₃ + 1) (chainCons a c₃) :=
          ih (intervalCard a v) hka a v rfl m₁ (n₃ + 1) _ _ ht₁ hd₁
        have heq₂ : chainCount P m₂ (fun i => c₂ (i + 1)) =
            chainCount P (n₃ + 1) (chainCons b c₃) :=
          ih (intervalCard b v) hkb b v rfl m₂ (n₃ + 1) _ _ ht₂ hd₂
        rw [chainCount_succ, chainCount_succ, hc₁.1, hc₂.1, heq₁, heq₂,
          chainCount_cons, chainCount_cons, hc₃.1]
        have hiff₁ : P (u, a) ↔ P (b, a ⊔ b) :=
          diamond_sameClass_iff hAdm he hua hub hab hbab
        have hiff₂ : P (u, b) ↔ P (a, a ⊔ b) := by
          simpa [sup_comm] using
            diamond_sameClass_iff hAdm he hub hua (Ne.symm hab)
              (by simpa [sup_comm] using haab)
        have h1 : stepInd (P (u, c₁ 1)) = stepInd (P (b, a ⊔ b)) := stepInd_congr hiff₁
        have h2 : stepInd (P (u, c₂ 1)) = stepInd (P (a, a ⊔ b)) := stepInd_congr hiff₂
        omega

/-- Height function `λ(u)` = number of `Π(e)`-covers on any maximal chain of `[⊥, u]`. -/
noncomputable def classRank {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    (δ : L → L → Bool) (e : L × L) (u : L) : ℕ :=
  let h := exists_maxChain (bot_le : (⊥ : L) ≤ u)
  chainCount (SameClass L δ e) h.choose h.choose_spec.choose

lemma classRank_eq {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e : L × L} (he : IsOneCov δ e.1 e.2) {u : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain (⊥ : L) u n c) :
    classRank δ e u = chainCount (SameClass L δ e) n c := by
  unfold classRank
  exact chainCount_eq_of_upperSemimod hAdm hUSM he
    (exists_maxChain (bot_le : (⊥ : L) ≤ u)).choose_spec.choose_spec hc

lemma classRank_add {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e : L × L} (he : IsOneCov δ e.1 e.2) {u v : L} {n : ℕ} {c : ℕ → L}
    (hc : IsMaxChain u v n c) :
    classRank δ e v = classRank δ e u + chainCount (SameClass L δ e) n c := by
  obtain ⟨n₀, c₀, hc₀⟩ := exists_maxChain (bot_le : (⊥ : L) ≤ u)
  have hcat := isMaxChain_concat hc₀ hc
  rw [classRank_eq hAdm hUSM he hcat, classRank_eq hAdm hUSM he hc₀,
    chainCount_concat _ hc₀ hc]

lemma classRank_mono {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e : L × L} (he : IsOneCov δ e.1 e.2) {u v : L} (huv : u ≤ v) :
    classRank δ e u ≤ classRank δ e v := by
  obtain ⟨n, c, hc⟩ := exists_maxChain huv
  rw [classRank_add hAdm hUSM he hc]
  exact Nat.le_add_right _ _

lemma classRank_covBy_of_mem {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e : L × L} (he : IsOneCov δ e.1 e.2) {u v : L} (hmem : SameClass L δ e (u, v)) :
    classRank δ e v = classRank δ e u + 1 := by
  have huv : u ⋖ v := ((SameClass.isOneCov_iff hmem).mp he).1
  let c : ℕ → L := fun i => if i = 0 then u else v
  have hc : IsMaxChain u v 1 c := by
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0; exact huv
  rw [classRank_add hAdm hUSM he hc]
  have hcnt : chainCount (SameClass L δ e) 1 c = 1 := by
    unfold chainCount
    rw [Finset.sum_range_one]
    exact stepInd_pos hmem
  rw [hcnt]

lemma classRank_eq_of_all_inf {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e : L × L} (he : IsOneCov δ e.1 e.2) {u v : L} (huv : u ≤ v)
    (hinf : ∀ a b : L, u ≤ a → b ≤ v → a ⋖ b → δ a b = false) :
    classRank δ e v = classRank δ e u := by
  obtain ⟨n, c, hc⟩ := exists_maxChain huv
  rw [classRank_add hAdm hUSM he hc]
  have hz : chainCount (SameClass L δ e) n c = 0 := by
    refine chainCount_eq_zero_of_forall_not _ fun i hi hmem => ?_
    have h1 : IsOneCov δ (c i) (c (i + 1)) := (SameClass.isOneCov_iff hmem).mp he
    have ha : u ≤ c i := hc.1 ▸ isMaxChain_mono hc (Nat.zero_le i) (le_of_lt hi)
    have hb : c (i + 1) ≤ v := hc.2.1 ▸ isMaxChain_mono hc hi le_rfl
    have hf := hinf (c i) (c (i + 1)) ha hb h1.1
    rw [h1.2] at hf
    exact Bool.noConfusion hf
  omega

/-- Every cover in `Π(e)` has the same `classRank` at its bottom endpoint. -/
lemma classRank_const_on_class {L : Type*} [Lattice L] [BoundedOrder L] [Fintype L]
    {δ : L → L → Bool} (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L)
    {e f : L × L} (he : IsOneCov δ e.1 e.2) (hf : SameClass L δ e f) :
    classRank δ e f.1 = classRank δ e e.1 := by
  suffices h : ∀ g₁ g₂ : L × L, SameClass L δ g₁ g₂ →
      SameClass L δ e g₁ → classRank δ e g₁.1 = classRank δ e g₂.1 from
    (h e f hf (Relation.EqvGen.refl e)).symm
  intro g₁ g₂ hrel
  induction hrel with
  | rel x y hstep =>
    intro hx
    have hy : SameClass L δ e y := Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ hstep)
    rcases hstep.2.2 with hup | hdown
    · have hA3 := hAdm.2.2.1 x.1 x.2 y.1 hstep.1 hup.2.2.1 hup.2.2.2.1
      exact (classRank_eq_of_all_inf hAdm hUSM he hup.2.2.1 hA3.1).symm
    · have hA4 := hAdm.2.2.2 x.1 x.2 y.2 hstep.1 hdown.2.2.1 hdown.2.2.2.1
      have htop : classRank δ e x.2 = classRank δ e y.2 :=
        classRank_eq_of_all_inf hAdm hUSM he hdown.2.2.1 hA4.1
      rw [classRank_covBy_of_mem hAdm hUSM he hx,
          classRank_covBy_of_mem hAdm hUSM he hy] at htop
      omega
  | refl _ => intro _; rfl
  | symm x y hxy ih =>
    intro hy
    exact (ih (Relation.EqvGen.trans _ _ _ hy (Relation.EqvGen.symm _ _ hxy))).symm
  | trans x y z hxy _ ih₁ ih₂ =>
    intro hx
    exact (ih₁ hx).trans (ih₂ (Relation.EqvGen.trans _ _ _ hx hxy))

/-- Upper semimodular case of Proposition 9.3. -/
lemma prop_S1semimod_upper {L : Type} [Lattice L] [BoundedOrder L] [Fintype L]
    (δ : L → L → Bool) (hAdm : IsAdmissible L δ) (hUSM : IsUpperSemimod L) :
    BadPairFree L δ ∧
    ∀ (e : L × L), IsOneCov δ e.1 e.2 →
      ∀ n c, IsMaxChain (⊥ : L) ⊤ n c →
        ∃! i : Fin n, SameClass L δ e (c i.val, c (i.val + 1)) := by
  have hBP : BadPairFree L δ := by
    rintro ⟨f, g, hf, hg, hfg, hle⟩
    have h1 : classRank δ f f.2 = classRank δ f f.1 + 1 :=
      classRank_covBy_of_mem hAdm hUSM hf (Relation.EqvGen.refl f)
    have h2 : classRank δ f g.1 = classRank δ f f.1 :=
      classRank_const_on_class hAdm hUSM hf hfg
    have h3 : classRank δ f f.2 ≤ classRank δ f g.1 :=
      classRank_mono hAdm hUSM hf hle
    omega
  refine ⟨hBP, fun e he n c hc => ?_⟩
  have hge : 1 ≤ classRank δ e (⊤ : L) := by
    have h1 : classRank δ e e.2 = classRank δ e e.1 + 1 :=
      classRank_covBy_of_mem hAdm hUSM he (Relation.EqvGen.refl e)
    have h2 : classRank δ e e.2 ≤ classRank δ e (⊤ : L) :=
      classRank_mono hAdm hUSM he le_top
    omega
  have hpos : 0 < chainCount (SameClass L δ e) n c := by
    rw [← classRank_eq hAdm hUSM he hc]
    omega
  obtain ⟨i, hin, hi⟩ := exists_of_chainCount_pos hpos
  refine ⟨⟨i, hin⟩, hi, fun j hj => ?_⟩
  apply Fin.ext
  by_contra hne
  have hbp : ∀ a b : ℕ, a < b → b < n →
      SameClass L δ e (c a, c (a + 1)) → SameClass L δ e (c b, c (b + 1)) → False := by
    intro a b hab hbn ha hb
    have hfa : IsOneCov δ (c a) (c (a + 1)) := (SameClass.isOneCov_iff ha).mp he
    have hfb : IsOneCov δ (c b) (c (b + 1)) := (SameClass.isOneCov_iff hb).mp he
    have hsc : SameClass L δ (c a, c (a + 1)) (c b, c (b + 1)) :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha) hb
    have hle : c (a + 1) ≤ c b := isMaxChain_mono hc hab (le_of_lt hbn)
    exact hBP ⟨(c a, c (a + 1)), (c b, c (b + 1)), hfa, hfb, hsc, hle⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hbp j.val i hlt hin hj hi
  · exact hbp i j.val hgt j.isLt hi hj

end DoubThm

/-- **Proposition 9.3** (version 3): every admissible assignment on a finite upper or lower
semimodular lattice is bad-pair-free, and every maximal chain contains a unique cover from each
translation class `Π(e)`. -/
theorem prop_S1semimod : stmt_prop_S1semimod := by
  intro L _ _ _ δ hAdm hSM
  rcases hSM with hUSM | hLSM
  · exact DoubThm.prop_S1semimod_upper δ hAdm hUSM
  · have hdual := DoubThm.prop_S1semimod_upper (L := Lᵒᵈ) (DoubThm.dualAssign δ)
      (DoubThm.isAdmissible_dual hAdm) (DoubThm.isUpperSemimod_dual_iff.mpr hLSM)
    refine ⟨DoubThm.badPairFree_of_dual hdual.1, fun e he n c hc => ?_⟩
    have hrev : IsMaxChain (⊥ : Lᵒᵈ) ⊤ n (DoubThm.revChainToDual n c) :=
      DoubThm.isMaxChain_revToDual hc
    have he' : IsOneCov (DoubThm.dualAssign δ) (OrderDual.toDual e.2) (OrderDual.toDual e.1) :=
      DoubThm.isOneCov_dual_iff.mpr he
    obtain ⟨j, hj, huniq⟩ := hdual.2 (OrderDual.toDual e.2, OrderDual.toDual e.1) he' n _ hrev
    have hcvt : ∀ k : Fin n,
        SameClass Lᵒᵈ (DoubThm.dualAssign δ) (OrderDual.toDual e.2, OrderDual.toDual e.1)
          (DoubThm.revChainToDual n c k.val, DoubThm.revChainToDual n c (k.val + 1)) ↔
        SameClass L δ e (c (n - 1 - k.val), c (n - 1 - k.val + 1)) := by
      intro k
      have h1 : n - k.val = (n - 1 - k.val) + 1 := by omega
      have h2 : n - (k.val + 1) = n - 1 - k.val := by omega
      simp only [DoubThm.revChainToDual, h1, h2]
      exact DoubThm.sameClass_dual_iff (L := L) (δ := δ)
        (e₁ := e) (e₂ := (c (n - 1 - k.val), c (n - 1 - k.val + 1)))
    refine ⟨⟨n - 1 - j.val, by omega⟩, (hcvt j).mp hj, fun i hi => ?_⟩
    let i' : Fin n := ⟨n - 1 - i.val, by omega⟩
    have hi' : SameClass Lᵒᵈ (DoubThm.dualAssign δ) (OrderDual.toDual e.2, OrderDual.toDual e.1)
        (DoubThm.revChainToDual n c i'.val, DoubThm.revChainToDual n c (i'.val + 1)) := by
      rw [hcvt i']
      have heq : n - 1 - (n - 1 - i.val) = i.val := by omega
      simpa [i', heq] using hi
    have hjeq : i' = j := huniq i' hi'
    apply Fin.ext
    have hval : n - 1 - i.val = j.val := congrArg Fin.val hjeq
    change i.val = n - 1 - j.val
    omega

end ISP
