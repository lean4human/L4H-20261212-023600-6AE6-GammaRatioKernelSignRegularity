import Target

private noncomputable def gammaRatio (s : ℝ) : ℝ :=
  Real.Gamma (1 / 2 + s) / Real.Gamma s

private theorem gammaRatio_step {s : ℝ} (hs : 0 < s) :
    gammaRatio (s + 1) = ((1 / 2 + s) / s) * gammaRatio s := by
  have hnum : 1 / 2 + s ≠ 0 := by positivity
  have hden : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  unfold gammaRatio
  rw [← add_assoc, Real.Gamma_add_one hnum, Real.Gamma_add_one hs.ne']
  field_simp

private theorem gammaRatio_values :
    gammaRatio 3 = 5 / 4 * gammaRatio 2 ∧
    gammaRatio 4 = 35 / 24 * gammaRatio 2 ∧
    gammaRatio 5 = 105 / 64 * gammaRatio 2 ∧
    gammaRatio 6 = 231 / 128 * gammaRatio 2 := by
  have h3 : gammaRatio 3 = 5 / 4 * gammaRatio 2 := by
    convert gammaRatio_step (s := 2) (by norm_num) using 1 <;> norm_num
  have h4 : gammaRatio 4 = (7 / 6) * gammaRatio 3 := by
    convert gammaRatio_step (s := 3) (by norm_num) using 1 <;> norm_num
  have h5 : gammaRatio 5 = (9 / 8) * gammaRatio 4 := by
    convert gammaRatio_step (s := 4) (by norm_num) using 1 <;> norm_num
  have h6 : gammaRatio 6 = (11 / 10) * gammaRatio 5 := by
    convert gammaRatio_step (s := 5) (by norm_num) using 1 <;> norm_num
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [h4, h3]
    ring
  · rw [h5, h4, h3]
    ring
  · rw [h6, h5, h4, h3]
    ring

private def inputs : Fin 3 → ℝ := ![1, 2, 3]

private theorem inputs_mono : StrictMono inputs := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [inputs] at *

private theorem inputs_pos (i : Fin 3) : 0 < inputs i := by
  fin_cases i <;> norm_num [inputs]

private theorem gammaRatio_det_pos :
    0 < Matrix.det (fun i j : Fin 3 => gammaRatio (inputs i + inputs j)) := by
  obtain ⟨h3, h4, h5, h6⟩ := gammaRatio_values
  have hpos : 0 < gammaRatio 2 := by
    unfold gammaRatio
    exact div_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num))
  have hdet : Matrix.det (fun i j : Fin 3 => gammaRatio (inputs i + inputs j)) =
      (35 / 110592 : ℝ) * gammaRatio 2 ^ 3 := by
    change (Matrix.of (fun i j : Fin 3 => gammaRatio (inputs i + inputs j))).det = _
    rw [Matrix.det_fin_three]
    norm_num [inputs, h3, h4, h5, h6]
    ring
  rw [hdet]
  positivity

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro regular
  obtain ⟨sign, _, _, hsign, hminors⟩ := regular (1 / 2) 0 (by norm_num)
  have hdomain (i j : Fin 3) : 0 < (0 : ℝ) + inputs i + inputs j := by
    linarith [inputs_pos i, inputs_pos j]
  have h := (hminors 3 (by decide)).2 inputs inputs inputs_mono inputs_mono
    inputs_pos inputs_pos hdomain
  rw [hsign] at h
  have hkernel (i j : Fin 3) : (Real.Gamma (1 / 2 + inputs i + inputs j) /
      Real.Gamma (0 + inputs i + inputs j)) = gammaRatio (inputs i + inputs j) := by
    simp [gammaRatio, add_assoc]
  simp only [hkernel] at h
  linarith [gammaRatio_det_pos]
