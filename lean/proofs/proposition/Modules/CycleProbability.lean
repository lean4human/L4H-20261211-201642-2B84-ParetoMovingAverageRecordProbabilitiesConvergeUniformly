/-
Parts adapted from MovingAverageRecordBound by Loning (ElonSG).
Copyright 2026 The Omega Institute.
Licensed under the Apache License, Version 2.0, reproduced in the repository LICENSE.
https://github.com/the-omega-institute/trureturing/blob/5529badad6e3d832099e228b824b3e9f517ae448/D5/S3/StatisticalMechanics/Records/MovingAverageRecordBound.lean
We adapted the cycle-order and atomless-tie arguments, used a one-coordinate product split, and proved the probability identity.
-/
import CycleDeletion

open MeasureTheory Set CycleDeletion
open scoped ENNReal

namespace CycleProbability

/-- The forward or reverse deletion event, indexed by the deleted edge. -/
def winSet {n : ℕ} (next : Equiv.Perm (Fin n)) (d : Fin n) : Set (Fin n → ℝ) :=
  {x | TerminalWins next (cyclicScore x) d}

/-- The two largest edges are adjacent, with strict rankings. -/
def adjacent {n : ℕ} : Set (Fin n → ℝ) :=
  {x | ∃ a b : Fin n, a ≠ b ∧ (finRotate n b = a ∨ finRotate n a = b) ∧
    (∀ j, j ≠ a → cyclicScore x j < cyclicScore x a) ∧
    (∀ j, j ≠ a → j ≠ b → cyclicScore x j < cyclicScore x b)}

private theorem meas_score {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → ℝ => cyclicScore x i) := by
  unfold cyclicScore
  fun_prop

theorem measurable_winSet {n : ℕ} (next : Equiv.Perm (Fin n)) (d : Fin n) :
    MeasurableSet (winSet next d) := by
  have he : winSet next d = ⋂ j : Fin n, ⋂ (_ : j ≠ d), ⋂ (_ : j ≠ next.symm d),
      {x | cyclicScore x j < cyclicScore x (next.symm d)} := by
    ext x
    simp [winSet, TerminalWins]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (meas_score j) (meas_score (next.symm d))

theorem measurable_adjacent {n : ℕ} : MeasurableSet (adjacent (n := n)) := by
  have he : adjacent (n := n) = ⋃ (a : Fin n) (b : Fin n) (_ : a ≠ b)
      (_ : finRotate n b = a ∨ finRotate n a = b),
        (⋂ (j : Fin n) (_ : j ≠ a), {x | cyclicScore x j < cyclicScore x a}) ∩
        (⋂ (j : Fin n) (_ : j ≠ a) (_ : j ≠ b), {x | cyclicScore x j < cyclicScore x b}) := by
    ext x
    simp only [adjacent, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
  rw [he]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (meas_score j) (meas_score a)
  · exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun _ => measurableSet_lt (meas_score j) (meas_score b)

private theorem rotate_not_fixed {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  have hm : i ∈ (finRotate n).support := by
    rw [support_finRotate_of_le hn]
    exact Finset.mem_univ _
  exact Equiv.Perm.mem_support.mp hm

private theorem rotate_no_two_cycle {n : ℕ} (hn : 3 ≤ n) (i j : Fin n)
    (hij : finRotate n i = j) (hji : finRotate n j = i) : False := by
  have hc := isCycle_finRotate_of_le (n := n) (by omega)
  have hi : ((finRotate n)^2) i = i := by
    change finRotate n (finRotate n i) = i
    rw [hij, hji]
  have hp := (hc.pow_eq_one_iff' (rotate_not_fixed (by omega) i)).2 hi
  have hd := orderOf_dvd_of_pow_eq_one hp
  rw [hc.orderOf, support_finRotate_of_le (by omega), Finset.card_univ, Fintype.card_fin] at hd
  have := Nat.le_of_dvd (by omega : 0 < 2) hd
  omega

private theorem adjacent_iff {n : ℕ} {x : Fin n → ℝ} {a b : Fin n}
    (hab : a ≠ b) (ha : ∀ j, j ≠ a → cyclicScore x j < cyclicScore x a)
    (hb : ∀ j, j ≠ a → j ≠ b → cyclicScore x j < cyclicScore x b) :
    x ∈ adjacent ↔ finRotate n b = a ∨ finRotate n a = b := by
  constructor
  · rintro ⟨a', b', hab', hadj, ha', hb'⟩
    have hma : a' = a := by
      by_contra h
      exact (lt_asymm (ha _ h) (ha' _ (Ne.symm h))).elim
    subst a'
    have hmb : b' = b := by
      by_contra h
      exact (lt_asymm (hb _ hab'.symm h) (hb' _ hab.symm (Ne.symm h))).elim
    rwa [hmb] at hadj
  · intro he
    exact ⟨a, b, hab, he, ha, hb⟩

/-- A vertex more than twice every other positive vertex forces its incident edges to be
the top two, whenever the cyclic scores are distinct. -/
theorem dominant_implies_adjacent {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ j, 0 < x j) (htie : Function.Injective (cyclicScore x))
    (i : Fin n) (hi : ∀ j, j ≠ i → 2 * x j < x i) : x ∈ adjacent := by
  let r := finRotate n
  have hri : r i ≠ i := rotate_not_fixed (by omega) i
  have hleft : x i < cyclicScore x i := by
    unfold cyclicScore
    linarith [hx (r.symm i)]
  have hright : x i < cyclicScore x (r i) := by
    unfold cyclicScore
    rw [r.symm_apply_apply]
    linarith [hx (r i)]
  have hother (j : Fin n) (hji : j ≠ i) (hjr : j ≠ r i) : cyclicScore x j < x i := by
    have hjp : r.symm j ≠ i := fun h => hjr (r.symm_apply_eq.mp h)
    unfold cyclicScore
    linarith [hi j hji, hi (r.symm j) hjp]
  obtain ⟨a,b,hab,ha,hb⟩ := exists_top_two (by omega) (cyclicScore x) htie
  refine (adjacent_iff hab ha hb).2 ?_
  by_cases hai : a = i
  · subst a
    right
    by_contra h
    exact (not_lt_of_ge ((hother b hab.symm (Ne.symm h)).trans hright).le) (hb _ hri h)
  · have har : a = r i := by
      by_contra h
      exact (not_lt_of_ge ((hother a hai h).trans hleft).le) (ha _ (Ne.symm hai))
    subst a
    left
    have hbi : b = i := by
      by_contra h
      exact (not_lt_of_ge ((hother b h hab.symm).trans hleft).le) (hb _ hri.symm (Ne.symm h))
    rw [hbi]

-- The proof that the cyclic scores are almost surely distinct follows the
-- upstream MovingAverageRecordBound argument, using the single-coordinate
-- product decomposition piFinSuccAbove.
private lemma eval_eq_graph_null {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (i : Fin (n + 1)) (g : (Fin n → ℝ) → ℝ) (hg : Measurable g) :
    (Measure.pi fun _ : Fin (n + 1) => μ)
      {x | x i = g (x ∘ i.succAbove)} = 0 := by
  let S : Set (ℝ × (Fin n → ℝ)) := {z | z.1 = g z.2}
  have hs : MeasurableSet S :=
    measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have he :
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) ⁻¹' S =
        {x : Fin (n + 1) → ℝ | x i = g (x ∘ i.succAbove)} := rfl
  rw [← he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) i).measure_preimage
    hs.nullMeasurableSet, Measure.prod_apply_symm hs]
  have hf (y : Fin n → ℝ) : (fun x => (x, y)) ⁻¹' S = {g y} := rfl
  simp [hf]

private lemma edge_sum_eq_null {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    (Measure.pi fun _ : Fin n => μ) {x | x a + x b = x c + x d} = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos a).ne'
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hab.symm
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hac.symm
  obtain ⟨d', rfl⟩ := Fin.exists_succAbove_eq had.symm
  let g : (Fin m → ℝ) → ℝ := fun y => y c' + y d' - y b'
  have hg : Measurable g := by
    unfold g
    fun_prop
  convert eval_eq_graph_null μ a g hg using 1
  congr 1
  ext x
  exact (eq_sub_iff_add_eq).symm

private theorem cyclic_score_pair_null {n : ℕ} (hn : 3 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi fun _ : Fin n => μ) {x | cyclicScore x i = cyclicScore x j} = 0 := by
  let r := finRotate n
  have hne (k : Fin n) : r.symm k ≠ k :=
    fun h => rotate_not_fixed (by omega) k ((r.symm_apply_eq.mp h).symm)
  by_cases h : i = r.symm j
  · have hprevj : r.symm i ≠ j := fun he =>
      rotate_no_two_cycle hn i j (r.eq_symm_apply.mp h) ((r.symm_apply_eq.mp he).symm)
    exact edge_sum_eq_null μ (r.symm i) i (r.symm j) j
      (hne i) (fun he => hij (r.symm.injective he)) hprevj
  · convert edge_sum_eq_null μ i (r.symm i) (r.symm j) j (hne i).symm h hij using 1
    congr 1
    ext x
    simp only [mem_ofPred_eq, cyclicScore, r, add_comm (x i)]

/-- An atomless iid vertex law has almost surely distinct adjacent sums on cycles of length ≥3. -/
theorem ae_score_injective {n : ℕ} (hn : 3 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), Function.Injective (cyclicScore x) := by
  have h (i j : Fin n) : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ),
      cyclicScore x i = cyclicScore x j → i = j := by
    by_cases hij : i = j
    · exact ae_of_all _ (fun _ _ => hij)
    · simpa only [hij, imp_false, ae_iff, not_not] using cyclic_score_pair_null hn μ hij
  simpa only [Function.Injective, ae_all_iff] using h

/-- In the product law, the dominance probability is a lower bound on the adjacency
probability when vertices are almost surely positive. -/
theorem measure_dominance_le_adjacent {n : ℕ} (hn : 3 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hpos : ∀ᵐ x ∂μ, 0 < x) :
    (Measure.pi fun _ : Fin n => μ)
      {x | ∃ i : Fin n, ∀ j : Fin n, j ≠ i → 2 * x j < x i} ≤
    (Measure.pi fun _ : Fin n => μ) (adjacent (n := n)) := by
  have heval := fun i : Fin n => measurePreserving_eval (fun _ : Fin n => μ) i
  have hp : ∀ᵐ x : Fin n → ℝ ∂(Measure.pi fun _ : Fin n => μ), ∀ j, 0 < x j := by
    rw [ae_all_iff]
    intro i
    exact (heval i).quasiMeasurePreserving.ae hpos
  apply measure_mono_ae
  filter_upwards [hp, ae_score_injective hn μ] with x hx htie
  rintro ⟨i, hi⟩
  exact dominant_implies_adjacent hn hx htie i hi

private noncomputable def indicatorOne {n : ℕ} (s : Set (Fin n → ℝ)) : (Fin n → ℝ) → ℝ :=
  s.indicator fun _ => 1

private theorem sum_indicators {n : ℕ} (next : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    letI : DecidablePred (fun d => TerminalWins next (cyclicScore x) d) := Classical.decPred _
    ∑ d : Fin n, indicatorOne (winSet next d) x =
      ((Finset.univ.filter fun d => TerminalWins next (cyclicScore x) d).card : ℝ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  simp [indicatorOne, Set.indicator_apply, winSet]

private theorem reflected_count {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ)
    (hx : Function.Injective (cyclicScore x)) :
    (∑ d : Fin n, indicatorOne (winSet (finRotate n) d) x) +
      (∑ d : Fin n, indicatorOne (winSet (finRotate n).symm d) x) =
      2 + indicatorOne adjacent x := by
  classical
  obtain ⟨a,b,hab,ha,hb⟩ := exists_top_two (by omega) (cyclicScore x) hx
  rw [sum_indicators, sum_indicators, fin_terminal_count hn x hab ha hb,
    reversed_terminal_count _ (rotate_not_fixed (by omega)) _ hab ha hb]
  have hadj := adjacent_iff hab ha hb
  simp only [indicatorOne, Set.indicator_apply, hadj]
  by_cases h1 : finRotate n b = a <;> by_cases h2 : finRotate n a = b
  · exact (rotate_no_two_cycle hn a b h2 h1).elim
  all_goals simp only [h1, h2, true_or, or_true, false_or, ite_true, ite_false,
    Nat.cast_add, Nat.cast_one, Nat.cast_zero]; norm_num

private theorem perm_preimage_measure {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (e : Equiv.Perm (Fin n)) {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (Measure.pi fun _ : Fin n => μ) ((fun x : Fin n → ℝ => x ∘ e) ⁻¹' s) =
      (Measure.pi fun _ : Fin n => μ) s := by
  have hm := measurePreserving_piCongrLeft (μ := fun _ : Fin n => μ) (f := e.symm)
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e.symm :
      (Fin n → ℝ) → Fin n → ℝ) = fun x => x ∘ e := by
    funext x i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) e.symm x (e i)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hh
  rw [← he]
  exact hm.measure_preimage hs.nullMeasurableSet

private theorem forward_equal {n : ℕ} [NeZero n] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : Fin n) :
    (Measure.pi fun _ : Fin n => μ) (winSet (finRotate n) d) =
      (Measure.pi fun _ : Fin n => μ) (winSet (finRotate n) 0) := by
  have he : (fun x : Fin n → ℝ => x ∘ finCycle d) ⁻¹' winSet (finRotate n) 0 =
      winSet (finRotate n) d := by
    ext x
    have hh := terminalWins_rotate x d 0
    simpa only [winSet, mem_preimage, mem_ofPred_eq, finCycle_apply, zero_add] using hh
  rw [← he]
  exact perm_preimage_measure μ _ (measurable_winSet _ _)

private theorem reverse_equal {n : ℕ} [NeZero n] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : Fin n) :
    (Measure.pi fun _ : Fin n => μ) (winSet (finRotate n).symm d) =
      (Measure.pi fun _ : Fin n => μ) (winSet (finRotate n) 0) := by
  let k := (reflectedEdge n).symm d
  have he : (fun x : Fin n → ℝ => x ∘ Fin.revPerm) ⁻¹' winSet (finRotate n) k =
      winSet (finRotate n).symm d := by
    ext x
    have hh := terminalWins_reverse x k
    simpa only [winSet, mem_preimage, mem_ofPred_eq, k, Equiv.apply_symm_apply] using hh
  rw [← he, perm_preimage_measure μ _ (measurable_winSet _ _), forward_equal μ]

private theorem integrable_indicatorOne {n : ℕ} (M : Measure (Fin n → ℝ))
    [IsFiniteMeasure M] {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    Integrable (indicatorOne s) M := (integrable_const 1).indicator hs

private theorem integral_indicatorOne {n : ℕ} (M : Measure (Fin n → ℝ))
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) :
    (∫ x, indicatorOne s x ∂M) = (M s).toReal := by
  simpa [indicatorOne, measureReal_def] using
    (integral_indicator_const (μ := M) (1 : ℝ) hs)

/-- In an iid atomless model the expected forward and reverse cut counts give the exact
record identity. The hypothesis records the absence of ties in the cyclic scores. -/
theorem exact_record_identity {n : ℕ} (hn : 3 ≤ n) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (htie : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), Function.Injective (cyclicScore x)) :
    letI : NeZero n := ⟨by omega⟩
    (n : ℝ) * ((Measure.pi fun _ : Fin n => μ) (winSet (finRotate n) 0)).toReal =
      1 + ((Measure.pi fun _ : Fin n => μ) (adjacent (n := n))).toReal / 2 := by
  let : NeZero n := ⟨by omega⟩
  let M := Measure.pi fun _ : Fin n => μ
  have hsum (next : Equiv.Perm (Fin n)) :
      Integrable (fun x => ∑ d : Fin n, indicatorOne (winSet next d) x) M :=
    integrable_finsetSum _ (fun d _ => integrable_indicatorOne M (measurable_winSet next d))
  have hintegral (next : Equiv.Perm (Fin n)) :
      (∫ x, ∑ d : Fin n, indicatorOne (winSet next d) x ∂M) =
        ∑ d : Fin n, (M (winSet next d)).toReal := by
    rw [integral_finsetSum _ (fun d _ => integrable_indicatorOne M (measurable_winSet next d))]
    exact Finset.sum_congr rfl (fun d _ => integral_indicatorOne M (measurable_winSet next d))
  have he :
      (fun x => (∑ d : Fin n, indicatorOne (winSet (finRotate n) d) x) +
        (∑ d : Fin n, indicatorOne (winSet (finRotate n).symm d) x)) =ᵐ[M]
      (fun x => 2 + indicatorOne adjacent x) := by
    filter_upwards [htie] with x hx using reflected_count hn x hx
  have h := integral_congr_ae he
  rw [integral_add (hsum _) (hsum _), integral_add (integrable_const 2)
    (integrable_indicatorOne M measurable_adjacent), hintegral, hintegral,
    integral_indicatorOne M measurable_adjacent, integral_const] at h
  simp only [M, forward_equal μ, reverse_equal μ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_smul] at h
  linarith

theorem exact_frozen_identity {n : ℕ} (hn : 3 ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (n : ℝ) * ((Measure.pi fun _ : Fin n => μ)
      {x | ∀ i : Fin n, 1 ≤ i.val → i.val + 2 ≤ n →
        x ⟨i.val - 1, by have hi := i.isLt; omega⟩ + x i <
          x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩}).toReal =
    1 + ((Measure.pi fun _ : Fin n => μ) (adjacent (n := n))).toReal / 2 := by
  let : NeZero n := ⟨by omega⟩
  have he : {x : Fin n → ℝ | ∀ i : Fin n, 1 ≤ i.val → i.val + 2 ≤ n →
      x ⟨i.val - 1, by have hi := i.isLt; omega⟩ + x i <
        x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩} = winSet (finRotate n) 0 := by
    ext x
    exact frozen_event_iff hn x
  rw [he]
  exact exact_record_identity hn μ (ae_score_injective hn μ)

end CycleProbability
