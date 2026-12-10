-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Analytic.Probability.RandomExponentialProductSLLN

open Filter MeasureTheory ProbabilityTheory

theorem wishpool_solution : wishpool_target_prop := by
  intro 𝕜 E Ω _ _ _ _ _ μ _ _
  let := NormedAlgebra.restrictScalars ℝ 𝕜 (E →L[𝕜] E)
  let : MeasurableSpace (E →L[𝕜] E) := borel (E →L[𝕜] E)
  let : BorelSpace (E →L[𝕜] E) := ⟨rfl⟩
  intro a hMeas hIndep hIdent m hBound x T hT
  have hTailIndep :
      Pairwise (fun i j : ℕ => IndepFun (a (i + 1)) (a (j + 1)) μ) := by
    intro i j hij
    exact hIndep.indepFun (i := i + 1) (j := j + 1) (fun h => hij (Nat.succ.inj h))
  have hTailIdent : ∀ i : ℕ, IdentDistrib (a (i + 1)) (a 1) μ μ :=
    fun i => (hIdent (i + 1)).trans (hIdent 1).symm
  have hMean : (∫ z, a (0 + 1) z ∂μ) = ∫ z, a 0 z ∂μ :=
    (hIdent 1).integral_eq
  have hResult := D5.S3.Analytic.Probability.RandomExponentialProductSLLN.result
  unfold D5.S3.Analytic.Probability.RandomExponentialProductSLLN.claim at hResult
  have hLimit := hResult 𝕜 E Ω μ (fun i => a (i + 1))
    (fun i => hMeas (i + 1)) hTailIndep hTailIdent m
    (fun i => hBound (i + 1)) x T hT.le
  simpa only [dzhenzherSakbaevSemigroupProduct,
    D5.S3.Analytic.Probability.RandomExponentialProductSLLN.randomProduct, hMean] using hLimit
