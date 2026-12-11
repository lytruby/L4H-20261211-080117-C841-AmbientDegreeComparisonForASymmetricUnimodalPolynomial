import Target

/-!
Ambient-degree comparison. Write `d` for the degree of `f`.
If `D - r > d`, the left coefficient is zero and the right one is nonnegative.
Otherwise symmetry turns `[q^(D-r)] f` into `[q^(d-(D-r))] f`, and unimodality
applies with `i = d - (D - r) ≤ r = j` and `i + j = d - D + 2r ≤ d`.
-/

theorem wishpool_solution : wishpool_target_prop := by
  intro f D hnn hsym hmono hD r hr
  by_cases h : f.natDegree < D - r
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]
    exact hnn r
  · have h' : D - r ≤ f.natDegree := not_lt.mp h
    rw [hsym (D - r) h']
    exact hmono _ _ (by omega) (by omega)
