import Mathlib

def wishpool_target_prop : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon →
    ∃ delta : ℝ, 0 < delta ∧
      ∀ theta : ℝ, 0 < theta → theta < delta →
        let law : MeasureTheory.Measure ℝ :=
          MeasureTheory.volume.withDensity (fun x : ℝ =>
            if 1 < x then ENNReal.ofReal (theta * Real.rpow x (-1 - theta)) else 0)
        ∀ (n : ℕ) (hn : 3 ≤ n),
          let q : ℝ :=
            (MeasureTheory.Measure.pi (fun _ : Fin n => law)
              {x : Fin n → ℝ | ∀ i : Fin n, 1 ≤ i.val → i.val + 2 ≤ n →
                x ⟨i.val - 1, by
                  have hi := i.isLt
                  omega⟩ + x i <
                x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩}).toReal
          let gap : ℝ := (3 : ℝ) / 2 - (n : ℝ) * q
          0 ≤ gap ∧ gap < epsilon
