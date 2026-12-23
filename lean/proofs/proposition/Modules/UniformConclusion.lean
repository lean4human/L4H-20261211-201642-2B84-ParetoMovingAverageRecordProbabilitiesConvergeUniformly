import CycleProbability
import ParetoLaw

open MeasureTheory Set
open scoped ENNReal

namespace UniformConclusion

/-- The exact record identity converts the Pareto dominance estimate into a gap bound
independent of the number of vertices. -/
theorem gap_bound {n : ℕ} (hn : 3 ≤ n) {θ : ℝ} (hθ : 0 < θ)
    (hdom : ENNReal.ofReal ((2 : ℝ)^(-θ)) ≤
      (Measure.pi fun _ : Fin n => ParetoLaw.law θ)
        {x | ∃ i : Fin n, ∀ j : Fin n, j ≠ i → 2 * x j < x i}) :
    let q := ((Measure.pi fun _ : Fin n => ParetoLaw.law θ)
      {x | ∀ i : Fin n, 1 ≤ i.val → i.val + 2 ≤ n →
        x ⟨i.val - 1, by have hi := i.isLt; omega⟩ + x i <
          x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩}).toReal
    0 ≤ 3 / 2 - (n : ℝ) * q ∧
      3 / 2 - (n : ℝ) * q ≤ (1 - (2 : ℝ)^(-θ)) / 2 := by
  have : IsProbabilityMeasure (ParetoLaw.law θ) := ParetoLaw.probability hθ
  have : NullSingletonClass (ParetoLaw.law θ) := ParetoLaw.no_atoms θ
  have hpos : ∀ᵐ x ∂ParetoLaw.law θ, 0 < x := by
    have hp : ∀ᵐ x ∂ParetoLaw.law θ, x ∈ Ioi (1 : ℝ) := by
      rw [ae_iff]
      change ParetoLaw.law θ (Ioi (1 : ℝ))ᶜ = 0
      rw [compl_Ioi]
      exact ParetoLaw.support
    filter_upwards [hp] with x hx
    exact zero_lt_one.trans hx
  have hadj := hdom.trans (CycleProbability.measure_dominance_le_adjacent hn _ hpos)
  have hpa := ENNReal.toReal_mono (measure_ne_top _ _) hadj
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at hpa
  have hle : ((Measure.pi fun _ : Fin n => ParetoLaw.law θ)
      (CycleProbability.adjacent (n := n))).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤)
      (prob_le_one (μ := Measure.pi fun _ : Fin n => ParetoLaw.law θ)
        (s := CycleProbability.adjacent (n := n)))
  have he := CycleProbability.exact_frozen_identity hn (ParetoLaw.law θ)
  dsimp
  constructor <;> linarith

theorem gap_tends_to_zero :
    ContinuousAt (fun θ : ℝ => (1 - (2 : ℝ)^(-θ)) / 2) 0 := by
  have h : Continuous (fun θ : ℝ => (2 : ℝ)^(-θ)) :=
    (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuous_neg
  exact ((continuous_const.sub h).div_const 2).continuousAt

end UniformConclusion
