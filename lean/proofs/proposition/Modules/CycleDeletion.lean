/-
Parts adapted from MovingAverageRecordBound by Loning (ElonSG).
Copyright 2026 The Omega Institute.
Licensed under the Apache License, Version 2.0, reproduced in the repository LICENSE.
https://github.com/the-omega-institute/trureturing/blob/5529badad6e3d832099e228b824b3e9f517ae448/D5/S3/StatisticalMechanics/Records/MovingAverageRecordBound.lean
We adapted the edge reflection formulas to the cyclic deletion count.
-/
import Target

namespace CycleDeletion

/-- Deleting `d` designates its predecessor as the terminal surviving edge. -/
def TerminalWins {ι R : Type*} [LT R] (next : Equiv.Perm ι) (w : ι → R) (d : ι) : Prop :=
  ∀ j, j ≠ d → j ≠ next.symm d → w j < w (next.symm d)

/-- Given strict first and second places, the successful deletions are precisely the one
following the largest edge and, if it follows the second largest, the largest edge itself. -/
theorem terminalWins_iff {ι R : Type*} [LinearOrder R]
    (next : Equiv.Perm ι) (hn : ∀ i, next i ≠ i) (w : ι → R) {a b : ι}
    (hab : a ≠ b) (hmax : ∀ j, j ≠ a → w j < w a)
    (hsecond : ∀ j, j ≠ a → j ≠ b → w j < w b) (d : ι) :
    TerminalWins next w d ↔ d = next a ∨ d = a ∧ next b = a := by
  have hprev (i : ι) : next.symm i ≠ i := fun h => hn i ((next.symm_apply_eq).mp h).symm
  constructor
  · intro hw
    by_cases hda : d = a
    · subst d
      have hpa := hprev a
      have he : next.symm a = b := by
        by_contra hpb
        exact (not_lt_of_ge (hsecond _ hpa hpb).le) (hw b hab.symm (Ne.symm hpb))
      exact Or.inr ⟨rfl, (next.symm_apply_eq.mp he).symm⟩
    · left
      have he : next.symm d = a := by
        by_contra hpa
        exact (not_lt_of_ge (hmax _ hpa).le) (hw a (Ne.symm hda) (Ne.symm hpa))
      exact (next.symm_apply_eq.mp he)
  · rintro (hd | ⟨hd,h⟩)
    · subst d
      intro j _ hj
      rw [Equiv.symm_apply_apply] at hj ⊢
      exact hmax j hj
    · subst d
      have he : next.symm a = b := next.symm_apply_eq.mpr h.symm
      intro j hj hprev
      rw [he] at hprev ⊢
      exact hsecond j hj hprev

/-- The number of successful cuts is one plus the indicator of the oriented adjacency. -/
theorem terminal_count {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder R]
    (next : Equiv.Perm ι) (hn : ∀ i, next i ≠ i) (w : ι → R) {a b : ι}
    (hab : a ≠ b) (hmax : ∀ j, j ≠ a → w j < w a)
    (hsecond : ∀ j, j ≠ a → j ≠ b → w j < w b) :
    letI : DecidablePred (TerminalWins next w) := Classical.decPred _
    (Finset.univ.filter (TerminalWins next w)).card = 1 + if next b = a then 1 else 0 := by
  classical
  let W := Finset.univ.filter (TerminalWins next w)
  have h (d : ι) : d ∈ W ↔ d = next a ∨ d = a ∧ next b = a := by
    exact (by simp only [W, Finset.mem_filter, Finset.mem_univ, true_and,
      terminalWins_iff next hn w hab hmax hsecond])
  by_cases he : next b = a
  · have hW : W = {next a,a} := by ext d; simp [h d, he]
    change W.card = _
    rw [hW]
    simp [hn a,he]
  · have hW : W = {next a} := by ext d; simp [h d, he]
    change W.card = _
    rw [hW]
    simp [he]

/-- Reversing the cyclic traversal exchanges preceding and following the maximum. -/
theorem reversed_terminal_count {ι R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder R]
    (next : Equiv.Perm ι) (hn : ∀ i, next i ≠ i) (w : ι → R) {a b : ι}
    (hab : a ≠ b) (hmax : ∀ j, j ≠ a → w j < w a)
    (hsecond : ∀ j, j ≠ a → j ≠ b → w j < w b) :
    letI : DecidablePred (TerminalWins next.symm w) := Classical.decPred _
    (Finset.univ.filter (TerminalWins next.symm w)).card = 1 + if next a = b then 1 else 0 := by
  have hprev (i : ι) : next.symm i ≠ i := fun h => hn i ((next.symm_apply_eq).mp h).symm
  simpa only [Equiv.symm_apply_eq, eq_comm (a := b)] using
    (terminal_count next.symm hprev w hab hmax hsecond)

/-- Reindexing the scores and the cyclic successor relabels which cuts win. -/
theorem reindex_terminal {ι κ R : Type*} [LT R]
    (e : ι ≃ κ) (next : Equiv.Perm κ) (w : κ → R) (d : ι) :
    TerminalWins ((e.trans next).trans e.symm) (w ∘ e) d ↔ TerminalWins next w (e d) := by
  have hprev : e (((e.trans next).trans e.symm).symm d) = next.symm (e d) := by simp
  constructor
  · intro h i hi hterm
    have hed : e.symm i ≠ d := fun he => hi ((e.apply_symm_apply i).symm.trans (congrArg e he))
    have hep : e.symm i ≠ ((e.trans next).trans e.symm).symm d := by
      intro he
      exact hterm ((e.apply_symm_apply i).symm.trans ((congrArg e he).trans hprev))
    simpa only [Function.comp_apply, hprev, Equiv.apply_symm_apply] using h (e.symm i) hed hep
  · intro h i hi hterm
    simpa only [Function.comp_apply, hprev] using
      h (e i) (fun he => hi (e.injective he)) (fun he => hterm (e.injective (he.trans hprev.symm)))

private theorem rotate_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hi := i.isLt
  have hval := congrArg Fin.val h
  rw [finRotate_apply, Fin.val_add] at hval
  change (i.val + (1 : Fin n).val) % n = i.val at hval
  have hone : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n)]
  rw [hone] at hval
  by_cases hlt : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval
    omega
  · have he : i.val + 1 = n := by omega
    rw [he, Nat.mod_self] at hval
    omega

/-- Scores of cyclically adjacent edges, indexed by the final vertex of each edge. -/
def cyclicScore {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x ((finRotate n).symm i) + x i

/-- Distinct scores on a finite cycle with at least two edges give strict first and
second places. -/
theorem exists_top_two {n : ℕ} (hn : 2 ≤ n) {R : Type*} [LinearOrder R]
    (w : Fin n → R) (hinj : Function.Injective w) :
    ∃ a b, a ≠ b ∧ (∀ j, j ≠ a → w j < w a) ∧
      (∀ j, j ≠ a → j ≠ b → w j < w b) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hd : i₀ ≠ i₁ := by
    intro h
    have he := congrArg Fin.val h
    change 0 = 1 at he
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ w ⟨i₀, Finset.mem_univ _⟩
  have he : (Finset.univ.erase a).Nonempty := by
    by_cases ht : i₀ = a
    · exact ⟨i₁, Finset.mem_erase.mpr ⟨ht ▸ hd.symm, Finset.mem_univ _⟩⟩
    · exact ⟨i₀, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩⟩
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (Finset.univ.erase a) w he
  refine ⟨a, b, (Finset.mem_erase.mp hb).1.symm, ?_, ?_⟩
  · intro j hj
    exact lt_of_le_of_ne (ha j (Finset.mem_univ _)) (fun h => hj (hinj h))
  · intro j hj hjb
    exact lt_of_le_of_ne (hmax j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
      (fun h => hjb (hinj h))

private theorem rotate_rev_rotate {n : ℕ} (i : Fin n) :
    finRotate n (finRotate n i).rev = i.rev := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  by_cases hi : i = Fin.last m
  · subst i
    simp
  · have hval := coe_finRotate_of_ne_last hi
    have hi' : (finRotate (m + 1) i).rev ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      rw [Fin.val_rev, hval] at hv
      change m + 1 - (i.val + 1 + 1) = m at hv
      omega
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hi', Fin.val_rev, hval, Fin.val_rev]
    have hb := i.isLt
    omega

/-- Reversing the vertices sends each edge to the reflected predecessor of its last vertex. -/
def reflectedEdge (n : ℕ) : Equiv.Perm (Fin n) := Fin.revPerm.trans (finRotate n)

/-- The score after reversing vertices is the original score on the reflected edge. -/
theorem cyclicScore_reverse {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    cyclicScore (x ∘ Fin.revPerm) i = cyclicScore x (reflectedEdge n i) := by
  have he := rotate_rev_rotate ((finRotate n).symm i)
  simp only [Equiv.apply_symm_apply] at he
  simp only [cyclicScore, reflectedEdge, Equiv.trans_apply, Function.comp_apply,
    Fin.revPerm_apply, Equiv.symm_apply_apply, ← he, add_comm]

/-- Reversing vertices reverses the traversal of the corresponding cycle of edges. -/
theorem reflectedEdge_conj (n : ℕ) :
    ((reflectedEdge n).trans (finRotate n).symm).trans (reflectedEdge n).symm =
      finRotate n := by
  apply Equiv.ext
  intro i
  apply (reflectedEdge n).injective
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, reflectedEdge,
    Fin.revPerm_apply, Equiv.symm_apply_apply] using (rotate_rev_rotate i).symm

private theorem rotate_comm {n : ℕ} (k i : Fin n) :
    finRotate n (finCycle k i) = finCycle k (finRotate n i) := by
  have := NeZero.of_pos i.pos
  rw [finCycle_apply, finRotate_apply, finRotate_apply, finCycle_apply]
  ac_rfl

private theorem rotate_symm_comm {n : ℕ} (k i : Fin n) :
    (finRotate n).symm (finCycle k i) = finCycle k ((finRotate n).symm i) := by
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply, rotate_comm, Equiv.apply_symm_apply]

/-- Rotating vertices rotates their edge scores by the same amount. -/
theorem cyclicScore_rotate {n : ℕ} (x : Fin n → ℝ) (k i : Fin n) :
    cyclicScore (x ∘ finCycle k) i = cyclicScore x (finCycle k i) := by
  simp only [cyclicScore, Function.comp_apply, rotate_symm_comm]

/-- The event after a vertex rotation is the event for the correspondingly rotated cut. -/
theorem terminalWins_rotate {n : ℕ} (x : Fin n → ℝ) (k d : Fin n) :
    TerminalWins (finRotate n) (cyclicScore (x ∘ finCycle k)) d ↔
      TerminalWins (finRotate n) (cyclicScore x) (finCycle k d) := by
  have he : ((finCycle k).trans (finRotate n)).trans (finCycle k).symm = finRotate n := by
    apply Equiv.ext
    intro i
    simp only [Equiv.trans_apply, rotate_comm, Equiv.symm_apply_apply]
  rw [show cyclicScore (x ∘ finCycle k) = cyclicScore x ∘ finCycle k from
    funext (cyclicScore_rotate x k), ← reindex_terminal, he]

/-- The reflected cut event is equivalent to following the original cycle backwards. -/
theorem terminalWins_reverse {n : ℕ} (x : Fin n → ℝ) (d : Fin n) :
    TerminalWins (finRotate n) (cyclicScore (x ∘ Fin.revPerm)) d ↔
      TerminalWins (finRotate n).symm (cyclicScore x) (reflectedEdge n d) := by
  rw [show cyclicScore (x ∘ Fin.revPerm) = cyclicScore x ∘ reflectedEdge n from
    funext (cyclicScore_reverse x), ← reindex_terminal, reflectedEdge_conj]

/-- The exact open-line event in the frozen probability equals deleting the wrap-around edge. -/
theorem frozen_event_iff {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    letI : NeZero n := ⟨by omega⟩
    (∀ i : Fin n, 1 ≤ i.val → i.val + 2 ≤ n →
      x ⟨i.val - 1, by have hi := i.isLt; omega⟩ + x i <
        x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩) ↔
    TerminalWins (finRotate n) (cyclicScore x) 0 := by
  let : NeZero n := ⟨by omega⟩
  have hprev (i : Fin n) (hi : i ≠ 0) :
      (finRotate n).symm i = ⟨i.val - 1, by have := i.isLt; omega⟩ := by
    apply Fin.ext
    exact coe_finRotate_symm_of_ne_zero hi
  have hlast : (finRotate n).symm 0 = ⟨n-1,by omega⟩ := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    apply (finRotate (m+1)).symm_apply_eq.mpr
    exact (finRotate_last (n := m)).symm
  have hlastnz : (⟨n-1,by omega⟩ : Fin n) ≠ 0 := by
    intro h
    have ht := congrArg Fin.val h
    simp at ht
    omega
  have hterm : cyclicScore x ((finRotate n).symm 0) = x ⟨n-2,by omega⟩ + x ⟨n-1,by omega⟩ := by
    rw [hlast, cyclicScore, hprev _ hlastnz]
    congr 2
  constructor
  · intro h i hi ht
    rw [cyclicScore, hprev i hi, hterm]
    have hv := i.isLt
    have hnz : i.val ≠ 0 := by exact Fin.val_ne_zero_iff.mpr hi
    have hnl : i.val ≠ n-1 := by
      intro hval
      exact ht (Fin.ext (hval.trans (congrArg Fin.val hlast).symm))
    exact h i (by omega) (by omega)
  · intro h i h0 hi
    have h0' : i ≠ 0 := by intro he; simp [he] at h0
    have hlast' : i ≠ (finRotate n).symm 0 := by
      intro he
      rw [hlast] at he
      have hval := congrArg Fin.val he
      change i.val = n-1 at hval
      omega
    have hh := h i h0' hlast'
    rwa [cyclicScore, hprev i h0', hterm] at hh

/-- `Fin n` cyclic version, used with the actual adjacent sums. -/
theorem fin_terminal_count {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ)
    {a b : Fin n} (hab : a ≠ b) (hmax : ∀ j, j ≠ a → cyclicScore x j < cyclicScore x a)
    (hsecond : ∀ j, j ≠ a → j ≠ b → cyclicScore x j < cyclicScore x b) :
    letI : DecidablePred (TerminalWins (finRotate n) (cyclicScore x)) := Classical.decPred _
    (Finset.univ.filter (TerminalWins (finRotate n) (cyclicScore x))).card =
      1 + if finRotate n b = a then 1 else 0 :=
  terminal_count (finRotate n) (rotate_ne_self (by omega)) (cyclicScore x) hab hmax hsecond

end CycleDeletion
