import Mathlib

def Erdos732Target.IsDesign {n : ℕ} (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ block ∈ blocks, 2 ≤ block.card) ∧
    ∀ x y : Fin n, x ≠ y →
      ∃! block : Finset (Fin n), block ∈ blocks ∧ x ∈ block ∧ y ∈ block

open scoped Classical in
noncomputable def Erdos732Target.profiles (n : ℕ) : Finset (List ℕ) :=
  (((Finset.univ : Finset (Fin n)).powerset.powerset).filter
    Erdos732Target.IsDesign).image
      (fun blocks => (blocks.val.map Finset.card).sort (· ≤ ·))

def wishpool_target_prop : Prop :=
  ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, N ≤ n →
      Real.exp (c * Real.sqrt (n : ℝ) * Real.log (n : ℝ)) <
        ((Erdos732Target.profiles n).card : ℝ) ∧
      ((Erdos732Target.profiles n).card : ℝ) <
        Real.exp (C * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
