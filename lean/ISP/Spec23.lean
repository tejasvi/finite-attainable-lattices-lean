import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import ISP.Spec22

/-!
# Lean statements: Lemma 11.8 (compact quasinilpotent run block from canonical-system unicellularity)
# of version 3 of the paper (no proofs)

Paper: "Attainable lattices after a counterexample to the invariant subspace problem", version 3 (Zenodo
10.5281/zenodo.25404283), §11.1 (`main.tex` l.2185–2243): Lemma 11.8 (`lem:runblock`), reducing `stmt_runblock`
(`ISP/Spec22.lean`) to the unicellularity of the Volterra integral operator `𝒱` on the singular-interval space
`𝒦 ⊆ L²(0, L + 1)` derived in the paper from Aleman–Bergman (reference `[1]` in version 3).

Encoding choices (in addition to `ISP/Spec.lean`, …, `ISP/Spec22.lean`).
* For a nonempty countable well-ordered `(α, <)` and positive summable masses `m : α → ℝ` with total mass
  `L = ∑' γ, m γ`, the cumulative mass before `γ` is `cumMass m γ = ∑' a : {a : α // a < γ}, m a`, and the
  singular interval is `singInterval m γ = Set.Ioo (cumMass m γ) (cumMass m γ + m γ)`.
* The angle function on `(0, L + 1)` is `runTheta m t = runH m t / (4 * (L + 1))`, where `runH m t` is the
  midpoint of `singInterval m γ` for `t ∈ singInterval m γ` and `t` otherwise; its constant value on
  `singInterval m γ` is `runThetaVal m γ = (cumMass m γ + m γ / 2) / (4 * (L + 1))`.
* The ambient Hilbert space `L²(0, L + 1)` is `MeasureTheory.Lp ℂ 2 (runMeas L)`, where
  `runMeas L = MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (L + 1))`. The subspace `𝒦` of functions constant
  a.e. on each singular interval is `runKSpace m` (using `(runMeas L).restrict (singInterval m γ)`, which equals
  `volume.restrict (singInterval m γ)` whenever `m` is positive and summable).
* `IsVolterraOp m V` characterizes the Volterra operator `(𝒱 u)(t) = -∫_0^t sin(θ(t) - θ(r)) u(r) dr` on
  `runKSpace m`. The cited external unicellularity input is `stmt_AB25_unicellular`: `Lat 𝒱` is a chain.
-/

namespace ISP

open scoped InnerProductSpace MeasureTheory

/-! ### Singular intervals, angle function, space `𝒦`, and Volterra operator `𝒱` -/

/-- The cumulative mass `c(γ) = ∑_{a < γ} m_a` before `γ : α`. -/
noncomputable def cumMass {α : Type} [LinearOrder α] (m : α → ℝ) (γ : α) : ℝ :=
  ∑' a : {a : α // a < γ}, m a.1

/-- The singular interval `I_γ = (c(γ), c(γ) + m_γ)`. -/
noncomputable def singInterval {α : Type} [LinearOrder α] (m : α → ℝ) (γ : α) : Set ℝ :=
  Set.Ioo (cumMass m γ) (cumMass m γ + m γ)

/-- The piecewise-constant/identity function `h(t)` equal to the midpoint of `I_γ` on `I_γ` and `t` otherwise. -/
noncomputable def runH {α : Type} [LinearOrder α] (m : α → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ γ : α, t ∈ singInterval m γ then cumMass m h.choose + m h.choose / 2 else t

/-- The angle function `θ(t) = h(t) / (4 (L + 1))` where `L = ∑' γ, m γ`. -/
noncomputable def runTheta {α : Type} [LinearOrder α] (m : α → ℝ) (t : ℝ) : ℝ :=
  runH m t / (4 * ((∑' γ, m γ) + 1))

/-- The constant value `θ_γ = (c(γ) + m_γ / 2) / (4 (L + 1))` of `runTheta m` on `singInterval m γ`. -/
noncomputable def runThetaVal {α : Type} [LinearOrder α] (m : α → ℝ) (γ : α) : ℝ :=
  (cumMass m γ + m γ / 2) / (4 * ((∑' a, m a) + 1))

/-- Lebesgue measure restricted to `(0, L + 1)`. -/
noncomputable def runMeas (L : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) (L + 1))

/-- The subspace `𝒦` of `L²(0, L + 1)` consisting of functions constant a.e. on each singular interval `I_γ`. -/
noncomputable def runKSpace {α : Type} [LinearOrder α] (m : α → ℝ) :
    Submodule ℂ (MeasureTheory.Lp ℂ 2 (runMeas (∑' γ, m γ))) where
  carrier := {u | ∀ γ : α, ∃ c : ℂ,
    ∀ᵐ t ∂((runMeas (∑' a, m a)).restrict (singInterval m γ)), u t = c}
  add_mem' {u v} hu hv γ := by
    obtain ⟨cu, hcu⟩ := hu γ
    obtain ⟨cv, hcv⟩ := hv γ
    refine ⟨cu + cv, ?_⟩
    have hadd := MeasureTheory.ae_restrict_of_ae (s := singInterval m γ)
      (MeasureTheory.Lp.coeFn_add u v)
    filter_upwards [hadd, hcu, hcv] with t ht htu htv
    rw [ht, Pi.add_apply, htu, htv]
  zero_mem' γ := by
    refine ⟨0, ?_⟩
    have hz := MeasureTheory.ae_restrict_of_ae (s := singInterval m γ)
      (MeasureTheory.Lp.coeFn_zero ℂ 2 (runMeas (∑' a, m a)))
    filter_upwards [hz] with t ht
    exact ht
  smul_mem' r {u} hu γ := by
    obtain ⟨cu, hcu⟩ := hu γ
    refine ⟨r * cu, ?_⟩
    have hsm := MeasureTheory.ae_restrict_of_ae (s := singInterval m γ)
      (MeasureTheory.Lp.coeFn_smul r u)
    filter_upwards [hsm, hcu] with t ht htu
    rw [ht, Pi.smul_apply, smul_eq_mul, htu]

/-- Characterization of the Volterra integral operator `(𝒱 u)(t) = -∫_0^t sin(θ(t) - θ(r)) u(r) dr` on
`runKSpace m` (`main.tex` l.2217). -/
def IsVolterraOp {α : Type} [LinearOrder α] (m : α → ℝ)
    (V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m)) : Prop :=
  ∀ u : ↥(runKSpace m),
    ∀ᵐ t ∂(runMeas (∑' γ, m γ)),
      ((V u : MeasureTheory.Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) t =
        -∫ r in Set.Ioo (0 : ℝ) t,
          ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
            ((u : MeasureTheory.Lp ℂ 2 (runMeas (∑' γ, m γ))) : ℝ → ℂ) r

/-- **External input from Aleman–Bergman** (`main.tex` l.2207–2217): the Volterra integral operator `𝒱` of the
rank-one canonical system with singular intervals `I_γ` and angles `θ` on `𝒦 = runKSpace m` is unicellular
(`Lat 𝒱` is a chain). -/
def stmt_AB25_unicellular : Prop :=
  ∀ (α : Type) [LinearOrder α] [Countable α] [Nonempty α],
    WellFounded ((· < ·) : α → α → Prop) →
    ∀ (m : α → ℝ), (∀ γ, 0 < m γ) → Summable m →
    ∀ V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m), IsVolterraOp m V →
      ∀ M N, M ∈ Lat V → N ∈ Lat V → M ≤ N ∨ N ≤ M

/-! ### Modular interfaces for Lemma 11.8 -/

/-- Part A (no use of Aleman–Bergman): construction of positive summable masses `0 < m_γ ≤ κ_γ` and a compact
quasinilpotent Hilbert–Schmidt operator `𝔚` on `ℓ²(α)` satisfying `(W1)` with `θ_γ = runThetaVal m γ` and the
power-norm decay `(W3)` (`main.tex` l.2224–2243). -/
def stmt_runblock_op_decay : Prop :=
  ∀ (α : Type) [LinearOrder α] [Countable α] [Nonempty α],
    WellFounded ((· < ·) : α → α → Prop) →
    ∀ (κ : α → ℝ) (ρ : ℕ → ℝ), (∀ γ, 0 < κ γ) → (∀ n, 1 ≤ n → 0 < ρ n) →
    ∃ (m : α → ℝ) (W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2),
      (∀ γ, 0 < m γ ∧ m γ ≤ κ γ) ∧ Summable m ∧
      IsCompactOperator W ∧ spectralRadius ℂ W = 0 ∧
      (∀ γ' γ, γ' < γ →
        0 < runThetaVal m γ - runThetaVal m γ' ∧ runThetaVal m γ - runThetaVal m γ' < (4 : ℝ)⁻¹) ∧
      (∀ γ γ', W (lp.single 2 γ (1 : ℂ)) γ' =
        if γ' < γ then
          ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
        else 0) ∧
      ∀ (Y : Set α), (∀ a b c, a ∈ Y → c ∈ Y → a ≤ b → b ≤ c → b ∈ Y) →
        ∀ n, 1 ≤ n →
          ‖(ell2ProjOn Y ∘L W ∘L ell2ProjOn Y) ^ n‖ ≤ ‖W ^ n‖ ∧ ‖W ^ n‖ ≤ ρ n

/-- Part B1 (measure theory and Volterra operator, no use of Aleman–Bergman): singular-interval decomposition of
`(0, L)`, closedness of `runKSpace m`, existence of `V` satisfying `IsVolterraOp m V`, and the explicit integral
formula for `adjoint V` (`main.tex` l.2199–2218). -/
def stmt_runblock_volterra : Prop :=
  ∀ (α : Type) [LinearOrder α] [Countable α] [Nonempty α],
    WellFounded ((· < ·) : α → α → Prop) →
    ∀ (m : α → ℝ), (∀ γ, 0 < m γ) → Summable m →
    let L : ℝ := ∑' γ, m γ
    Pairwise (fun γ₁ γ₂ => Disjoint (singInterval m γ₁) (singInterval m γ₂)) ∧
    (∀ γ, singInterval m γ ⊆ Set.Ioo (0 : ℝ) L) ∧
    MeasureTheory.volume (Set.Ioo (0 : ℝ) L \ ⋃ γ, singInterval m γ) = 0 ∧
    ∃ hcl : IsClosed (runKSpace m : Set (MeasureTheory.Lp ℂ 2 (runMeas L))),
      have : CompleteSpace ↥(runKSpace m) := hcl.completeSpace_coe
      ∃ V : ↥(runKSpace m) →L[ℂ] ↥(runKSpace m),
        IsVolterraOp m V ∧
        ∀ u : ↥(runKSpace m),
          ∀ᵐ r ∂(runMeas L),
            ((ContinuousLinearMap.adjoint V u : MeasureTheory.Lp ℂ 2 (runMeas L)) : ℝ → ℂ) r =
              -∫ t in Set.Ioo r (L + 1),
                ((Real.sin (runTheta m t - runTheta m r) : ℝ) : ℂ) *
                  ((u : MeasureTheory.Lp ℂ 2 (runMeas L)) : ℝ → ℂ) t

/-- Part B2 (maximal nest and unitary identification): from `stmt_AB25_unicellular` and `stmt_runblock_volterra`,
every operator `W` on `ℓ²(α)` with the matrix entries `(W1)` satisfies `(W2)` (`main.tex` l.2218–2228). -/
def stmt_runblock_lat : Prop :=
  stmt_AB25_unicellular → stmt_runblock_volterra →
  ∀ (α : Type) [LinearOrder α] [Countable α] [Nonempty α],
    WellFounded ((· < ·) : α → α → Prop) →
    ∀ (m : α → ℝ), (∀ γ, 0 < m γ) → Summable m →
    ∀ W : lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2,
      (∀ γ γ', W (lp.single 2 γ (1 : ℂ)) γ' =
        if γ' < γ then
          ((Real.sqrt (m γ' * m γ) * Real.sin (runThetaVal m γ - runThetaVal m γ') : ℝ) : ℂ)
        else 0) →
      Lat W = {M | ∃ I : Set α, (∀ a b, b ∈ I → a < b → a ∈ I) ∧
        M = (⨆ γ ∈ I, Submodule.span ℂ {lp.single 2 γ (1 : ℂ)}).topologicalClosure}

end ISP
