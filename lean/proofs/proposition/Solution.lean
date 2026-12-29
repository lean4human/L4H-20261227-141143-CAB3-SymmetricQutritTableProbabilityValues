import Target

private lemma routTable7_prob (p u : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : routTable7IsProbability p u := by
  have hl0 : 0 ≤ p * u := mul_nonneg hp0 hu0
  have hl1 : p * u ≤ 1 := by nlinarith
  have hq0 : 0 ≤ p * u ^ 2 := by positivity
  have hql : p * u ^ 2 ≤ p * u := by nlinarith
  have hq1 : p * u ^ 2 ≤ 1 := le_trans hql hl1
  refine ⟨?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [routTable7, routTable7Numerator] <;> linarith
  · simp [Fin.sum_univ_five, routTable7, routTable7Numerator]
    ring

private lemma routGridVisibility_bounds (i : Fin 100) :
    0 < routGridVisibility i ∧ routGridVisibility i ≤ 1 := by
  refine ⟨?_, ?_⟩
  · unfold routGridVisibility
    positivity
  · unfold routGridVisibility
    have hi : (i.val : ℝ) + 1 ≤ 100 := by
      exact_mod_cast i.isLt
    linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, routTable7_prob, routGridVisibility_bounds, ?_, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;>
      simp [routEquation38, routEquation38Numerator, routTable7, routTable7Numerator] <;>
      norm_num
  · norm_num [routGridVisibility]
  · norm_num [routGridVisibility]
  · norm_num [routGridVisibility]
  · intro i j
    have hi := routGridVisibility_bounds i
    have hj := routGridVisibility_bounds j
    exact routTable7_prob _ _ (le_of_lt hi.1) hi.2 (le_of_lt hj.1) hj.2
