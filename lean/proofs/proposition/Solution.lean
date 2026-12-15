import Target
import BlockProfiles.Bridge
import BlockProfiles.Lower.LowerBound
import BlockProfiles.Upper.Main

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨c, hc, lower⟩ := ErdosProblems.P732.erdos732_yes
  obtain ⟨lowerStart, lower⟩ := Filter.eventually_atTop.mp lower
  obtain ⟨C, hC, upperStart, upper⟩ := Erdos732Upper.erdos_732_upper
  refine ⟨c / 2, 2 * C, max 2 (max lowerStart upperStart), by positivity, by positivity, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hLower : lowerStart ≤ n := by omega
  have hUpper : upperStart ≤ n := by omega
  have hnReal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have sqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have logPos : 0 < Real.log (n : ℝ) := Real.log_pos hnReal
  obtain ⟨finite, upperBound⟩ := upper n hUpper
  constructor
  · calc
      _ < Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
        apply Real.exp_lt_exp.mpr
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right (by linarith) sqrtPos) logPos
      _ ≤ _ := (lower n hLower).trans (by exact_mod_cast BlockProfiles.lower_count_le n)
  · calc
      _ ≤ _ := (by exact_mod_cast BlockProfiles.upper_count_le n finite :
        ((Erdos732Target.profiles n).card : ℝ) ≤
          ({sizes : Multiset ℕ | Erdos732Upper.BlockCompatible n sizes}.ncard : ℝ))
      _ ≤ _ := upperBound
      _ < _ := by
        apply Real.exp_lt_exp.mpr
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right (by linarith) sqrtPos) logPos
