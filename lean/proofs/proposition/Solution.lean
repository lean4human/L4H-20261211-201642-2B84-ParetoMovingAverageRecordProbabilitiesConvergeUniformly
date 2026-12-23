import Target
import ParetoDominance
import UniformConclusion

open MeasureTheory
open scoped ENNReal

theorem wishpool_solution : wishpool_target_prop := by
  have hdom (θ : ℝ) (hθ : 0 < θ) (n : ℕ) (hn : 3 ≤ n) :
      ENNReal.ofReal ((2 : ℝ)^(-θ)) ≤
        (Measure.pi fun _ : Fin n => ParetoLaw.law θ)
          {x | ∃ i : Fin n, ∀ j : Fin n, j ≠ i → 2 * x j < x i} := by
    cases n with
    | zero => omega
    | succ n => exact (ParetoDominance.dominance_measure hθ (by omega : 0 < n)).ge
  intro ε hε
  let f : ℝ → ℝ := fun θ => (1 - (2 : ℝ)^(-θ)) / 2
  have hf : ContinuousAt f 0 := UniformConclusion.gap_tends_to_zero
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine ⟨δ, hδ, ?_⟩
  intro θ hθ hθδ
  dsimp only
  intro n hn
  have hd : dist θ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ]
    exact hθδ
  have hz := hnear hd
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0, Real.dist_eq, sub_zero] at hz
  have hfε : f θ < ε := (le_abs_self _).trans_lt hz
  obtain ⟨hlo, hhi⟩ := UniformConclusion.gap_bound hn hθ (hdom θ hθ n hn)
  have hlaw : ParetoLaw.law θ = volume.withDensity (fun x : ℝ =>
      if 1 < x then ENNReal.ofReal (θ * Real.rpow x (-1 - θ)) else 0) := by
    unfold ParetoLaw.law
    congr 1
    funext x
    by_cases hx : 1 < x <;> simp [ParetoLaw.density, hx]
  rw [← hlaw]
  exact ⟨hlo, hhi.trans_lt hfε⟩
