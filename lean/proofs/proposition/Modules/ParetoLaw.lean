import Mathlib

open MeasureTheory Set
open scoped ENNReal

namespace ParetoLaw

noncomputable def density (θ x : ℝ) : ℝ :=
  if 1 < x then θ * x ^ (-1 - θ) else 0

noncomputable def law (θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density θ x))

theorem integral_tail {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    (∫ x in Ioi a, θ * x ^ (-1 - θ)) = a ^ (-θ) := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -1 - θ < -1) ha]
  have he : (-1 - θ + 1 : ℝ) = -θ := by ring
  rw [he]
  field_simp

theorem density_measurable (θ : ℝ) : Measurable (density θ) := by
  have h : density θ = fun x : ℝ =>
      if 1 < x then θ * Real.exp (Real.log x * (-1 - θ)) else 0 := by
    funext x
    unfold density
    split
    · rw [Real.rpow_def_of_pos (by linarith)]
    · rfl
  rw [h]
  exact Measurable.ite measurableSet_Ioi
    (measurable_const.mul (Real.measurable_exp.comp (Real.measurable_log.mul measurable_const)))
    measurable_const

theorem density_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ density θ x := by
  unfold density
  split
  · exact mul_nonneg hθ.le (Real.rpow_nonneg (by linarith) _)
  · rfl

theorem integrable_on_tail {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => θ * x ^ (-1 - θ)) (Ioi a) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - θ < -1) ha).const_mul θ

theorem law_tail {θ a : ℝ} (hθ : 0 < θ) (ha : 1 ≤ a) :
    law θ (Ioi a) = ENNReal.ofReal (a ^ (-θ)) := by
  rw [law, withDensity_apply _ measurableSet_Ioi, ← integral_tail hθ (by linarith : 0 < a)]
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_on_tail hθ (by linarith : 0 < a))]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hax : 1 < x := ha.trans_lt hx
    simp [density, hax]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg hθ.le (Real.rpow_nonneg (by have : a < x := hx; linarith) _)

theorem support {θ : ℝ} : law θ (Iic 1) = 0 := by
  rw [law, withDensity_apply _ measurableSet_Iic]
  rw [setLIntegral_congr_fun measurableSet_Iic (g := fun _ => 0)]
  · simp
  · intro x hx
    simp [density, not_lt.mpr (show x ≤ 1 from hx)]

theorem probability {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (law θ) := by
  constructor
  have hone : law θ (Ioi 1) = 1 := by rw [law_tail hθ le_rfl, Real.one_rpow, ENNReal.ofReal_one]
  calc
    law θ univ = law θ (Ioi 1 ∪ Iic 1) := by rw [Ioi_union_Iic]
    _ = 1 := by rw [measure_union (Ioi_disjoint_Iic le_rfl) measurableSet_Iic, hone, support, add_zero]

theorem no_atoms (θ : ℝ) : NullSingletonClass (law θ) := by
  unfold law
  infer_instance

theorem scaling_tail (θ : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (hpos : s ⊆ Ioi 1) :
    law θ ((fun x : ℝ => 2*x) '' s) =
      ENNReal.ofReal ((2:ℝ)^(-θ)) * law θ s := by
  have himg : MeasurableSet ((fun x : ℝ => 2*x) '' s) :=
    (Homeomorph.mulLeft₀ (2:ℝ) (by norm_num)).toMeasurableEquiv.measurableSet_image.mpr hs
  unfold law
  rw [withDensity_apply _ himg, withDensity_apply _ hs]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs
    (f' := fun _ => 2) (fun x _ => by simpa using (hasDerivAt_id x |>.const_mul 2).hasDerivWithinAt (s := s))
    (fun x _ y _ he => by linarith)]
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  apply setLIntegral_congr_fun hs
  intro x hx
  have hx1 : 1 < x := hpos hx
  have hx2 : 1 < 2*x := by linarith
  simp only [density, ite_eq_left hx1, ite_eq_left hx2]
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ x)]
  have he : (-θ : ℝ) = 1+(-1-θ) := by ring
  rw [he, Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  ring

end ParetoLaw
