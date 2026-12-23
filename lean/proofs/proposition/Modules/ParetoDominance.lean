import ParetoLaw

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace ParetoDominance

noncomputable def maximumAt {n : ℕ} (i : Fin n) : Set (Fin n → ℝ) :=
  {x | ∀ j, j ≠ i → x j < x i}

noncomputable def dominantAt {n : ℕ} (i : Fin n) : Set (Fin n → ℝ) :=
  {x | ∀ j, j ≠ i → 2 * x j < x i}

theorem measurable_maximum {n : ℕ} (i : Fin n) :
    MeasurableSet (maximumAt i) := by
  simp only [maximumAt, ofPred_forall]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter
    (fun _ => measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)))

theorem measurable_dominant {n : ℕ} (i : Fin n) :
    MeasurableSet (dominantAt i) := by
  simp only [dominantAt, ofPred_forall]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter
    (fun _ => measurableSet_lt (measurable_const.mul (measurable_pi_apply j))
      (measurable_pi_apply i)))

theorem ae_support (θ : ℝ) {n : ℕ} (hθ : 0 < θ) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n => ParetoLaw.law θ)), ∀ j, 1 < x j := by
  let := ParetoLaw.probability hθ
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  have he : {x : Fin n → ℝ | ¬1 < x j} = (fun x => x j) ⁻¹' Iic 1 := by
    ext x
    simp
  rw [he, (measurePreserving_eval (fun _ : Fin n => ParetoLaw.law θ) j).measure_preimage
    (s := Iic 1) measurableSet_Iic.nullMeasurableSet]
  exact ParetoLaw.support

private def halfspace {n : ℕ} (c : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {z | ∀ j, c * z.2 j < z.1}

private theorem measurable_halfspace {n : ℕ} (c : ℝ) :
    MeasurableSet (halfspace (n := n) c) := by
  simp only [halfspace, ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) measurable_fst

private theorem preimage_halfspace {n : ℕ} (i : Fin (n+1)) (c : ℝ) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) : (Fin (n+1) → ℝ) → _) ⁻¹'
      halfspace c = {x | ∀ j, j ≠ i → c * x j < x i} := by
  ext x
  change (∀ j : Fin n, c * x (i.succAbove j) < x i) ↔ _
  constructor
  · intro h j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj
    simpa [hk] using h k
  · intro h j
    exact h _ (Fin.succAbove_ne i j)

theorem dominant_at_measure {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 0 < n)
    (i : Fin (n+1)) :
    (Measure.pi (fun _ : Fin (n+1) => ParetoLaw.law θ)) (dominantAt i) =
      ENNReal.ofReal ((2:ℝ)^(-θ)) *
        (Measure.pi (fun _ : Fin (n+1) => ParetoLaw.law θ)) (maximumAt i) := by
  let μ := ParetoLaw.law θ
  let : IsProbabilityMeasure μ := ParetoLaw.probability hθ
  let ν := Measure.pi (fun _ : Fin n => μ)
  let c := ENNReal.ofReal ((2:ℝ)^(-θ))
  have hp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i
  have hD : (Measure.pi (fun _ : Fin (n+1) => μ)) (dominantAt i) =
      (μ.prod ν) (halfspace 2) := by
    rw [← hp.measure_preimage (measurable_halfspace 2).nullMeasurableSet, preimage_halfspace]
    rfl
  have hM : (Measure.pi (fun _ : Fin (n+1) => μ)) (maximumAt i) =
      (μ.prod ν) (halfspace 1) := by
    rw [← hp.measure_preimage (measurable_halfspace 1).nullMeasurableSet, preimage_halfspace]
    simp [maximumAt]
  change _ = c * _
  rw [hD, hM, Measure.prod_apply_symm (measurable_halfspace 2),
    Measure.prod_apply_symm (measurable_halfspace 1), ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr_ae
  filter_upwards [ae_support θ (n := n) hθ] with y hy
  let S : Set ℝ := (fun x => (x,y)) ⁻¹' halfspace 1
  have hs : MeasurableSet S := (measurable_halfspace 1).preimage (by fun_prop)
  have hspos : S ⊆ Ioi 1 := by
    intro x hx
    have hf : ∀ j : Fin n, 1 * y j < x := hx
    exact (hy ⟨0, hn⟩).trans (by simpa using hf ⟨0, hn⟩)
  have he : (fun x => (x,y)) ⁻¹' halfspace 2 = (fun x : ℝ => 2*x) '' S := by
    ext x
    change (∀ j : Fin n, 2 * y j < x) ↔ _
    constructor
    · intro hx
      refine ⟨x/2, show ∀ j : Fin n, 1 * y j < x/2 from fun j => ?_, by ring⟩
      linarith [hx j]
    · rintro ⟨z, hz, rfl⟩ j
      have hf : ∀ k : Fin n, 1 * y k < z := hz
      linarith [hf j]
  rw [he]
  exact ParetoLaw.scaling_tail θ S hs hspos

private theorem coord_pair_null {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {i j : Fin (n+1)} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin (n+1) => μ)) {x | x i = x j} = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
  let S : Set (ℝ × (Fin n → ℝ)) := {z | z.1 = z.2 k}
  have hs : MeasurableSet S :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply k).comp measurable_snd)
  have he :
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹' S =
        {x : Fin (n+1) → ℝ | x i = x j} := by
    ext x
    change (x i = x (i.succAbove k)) ↔ x i = x j
    rw [hk]
  rw [← he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).measure_preimage
    hs.nullMeasurableSet, Measure.prod_apply_symm hs]
  have hf (y : Fin n → ℝ) : (fun x => (x,y)) ⁻¹' S = {y k} := by
    ext x
    rfl
  simp [hf]

private theorem ae_coordinate_injective {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin (n+1) => μ)), Function.Injective x := by
  change ∀ᵐ (x : Fin (n+1) → ℝ) ∂(Measure.pi (fun _ : Fin (n+1) => μ)),
    ∀ i j, x i = x j → i = j
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · filter_upwards with _ _
    exact hij
  · rw [ae_iff]
    simp only [hij, imp_false, not_not]
    exact coord_pair_null μ hij

private theorem maximum_union_measure {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (Measure.pi (fun _ : Fin (n+1) => μ)) (⋃ i, maximumAt i) = 1 := by
  rw [← measure_univ (μ := Measure.pi (fun _ : Fin (n+1) => μ))]
  apply measure_congr
  filter_upwards [ae_coordinate_injective (n := n) μ] with x hx
  change (x ∈ ⋃ i, maximumAt i) = (x ∈ Set.univ)
  have huniv : (Finset.univ : Finset (Fin (n+1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ x huniv
  apply propext
  simp only [mem_univ, iff_true, mem_iUnion]
  exact ⟨i, fun j hj => lt_of_le_of_ne (hi j (Finset.mem_univ j)) (fun he => hj (hx he))⟩

theorem dominance_measure {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin (n+1) => ParetoLaw.law θ))
        {x | ∃ i, ∀ j, j ≠ i → 2 * x j < x i} = ENNReal.ofReal ((2:ℝ)^(-θ)) := by
  let μ := ParetoLaw.law θ
  let : IsProbabilityMeasure μ := ParetoLaw.probability hθ
  let : NullSingletonClass μ := ParetoLaw.no_atoms θ
  let M := Measure.pi (fun _ : Fin (n+1) => μ)
  let c := ENNReal.ofReal ((2:ℝ)^(-θ))
  let D := fun i : Fin (n+1) => dominantAt i ∩ {x : Fin (n+1) → ℝ | ∀ j, 1 < x j}
  have hDm (i : Fin (n+1)) : MeasurableSet (D i) := by
    apply (measurable_dominant i).inter
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
  have hDpair : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    have hix := hi.1 j hij.symm
    have hjx := hj.1 i hij
    linarith [hi.2 i, hi.2 j]
  have hMpair : Pairwise (Function.onFun Disjoint (maximumAt (n := n+1))) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact (lt_asymm (hi j hij.symm) (hj i hij))
  have hDae (i : Fin (n+1)) : M (D i) = M (dominantAt i) := by
    apply measure_congr
    filter_upwards [ae_support θ (n := n+1) hθ] with x hx
    change (x ∈ dominantAt i ∧ _) = (x ∈ dominantAt i)
    simp [hx]
  have hUnion : M {x | ∃ i, ∀ j, j ≠ i → 2 * x j < x i} = M (⋃ i, D i) := by
    apply measure_congr
    filter_upwards [ae_support θ (n := n+1) hθ] with x hx
    change (∃ i, ∀ j, j ≠ i → 2 * x j < x i) = (x ∈ ⋃ i, D i)
    rw [mem_iUnion]
    simp [D, hx, dominantAt]
  change M _ = c
  rw [hUnion, measure_iUnion hDpair hDm, tsum_fintype]
  calc
    _ = ∑ i : Fin (n+1), c * M (maximumAt i) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hDae i).trans (dominant_at_measure hθ hn i)
    _ = _ := by
      rw [← Finset.mul_sum]
      have hs : (∑ i : Fin (n+1), M (maximumAt i)) = 1 := calc
        _ = ∑' i : Fin (n+1), M (maximumAt i) := (tsum_fintype (f := fun i : Fin (n+1) => M (maximumAt i))).symm
        _ = M (⋃ i, maximumAt i) := (measure_iUnion hMpair measurable_maximum).symm
        _ = 1 := maximum_union_measure μ
      rw [hs, mul_one]

end ParetoDominance
