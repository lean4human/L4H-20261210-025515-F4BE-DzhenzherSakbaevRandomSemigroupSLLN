import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Ordered product for the generators indexed by 1 through n. -/
noncomputable def dzhenzherSakbaevSemigroupProduct {𝕜 E Ω : Type} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (a : ℕ → Ω → E →L[𝕜] E) (n : ℕ) (t : ℝ) (ω : Ω) : E →L[𝕜] E :=
  (List.ofFn fun i : Fin n => NormedSpace.exp (((t / n : ℝ) : 𝕜) • a (i.val + 1) ω)).prod

/-- Dzhenzher and Sakbaev, Conjecture 2.6. The reference generator has index zero. -/
def wishpool_target_prop : Prop :=
  ∀ (𝕜 E Ω : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [μ.IsComplete],
    letI := NormedAlgebra.restrictScalars ℝ 𝕜 (E →L[𝕜] E)
    letI : MeasurableSpace (E →L[𝕜] E) := borel (E →L[𝕜] E)
    ∀ (a : ℕ → Ω → E →L[𝕜] E),
      (∀ i, AEStronglyMeasurable (a i) μ) →
      iIndepFun a μ →
      (∀ i, IdentDistrib (a i) (a 0) μ μ) →
      ∀ (m : ℝ), (∀ i, ∀ᵐ ω ∂μ, ‖a i ω‖ ≤ m) →
      ∀ (x : E) (T : ℝ), 0 < T → ∀ᵐ ω ∂μ,
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
          ‖(dzhenzherSakbaevSemigroupProduct a n t ω -
            NormedSpace.exp (((t : ℝ) : 𝕜) • ∫ z, a 0 z ∂μ)) x‖ < ε
