/-
Lower bound for Erdős problem 732 by Noga Alon, formalized by Jingxuan Ding.
Pinned source: https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/tree/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos732
Adapted to the Lean4Human module layout. MIT notice in BlockProfiles.Lower.Basic.
-/

import BlockProfiles.Lower.ProjectivePlane.IndexedLines

noncomputable section

namespace ErdosProblems
namespace P732
namespace PlaneModel

open scoped LinearAlgebra.Projectivization

theorem indexedLine_unique_of_pair
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {a b : Point F} (hab : a ≠ b) :
    ∃! i : Fin (Fintype.card F ^ 2 + Fintype.card F + 1),
      a ∈ indexedLineFinset i ∧ b ∈ indexedLineFinset i := by
  rcases existsUnique_line (F := F) a b hab with ⟨l, hl, huniq⟩
  refine ⟨lineEquivFin l, ?_, ?_⟩
  · simpa [mem_indexedLineFinset, indexedLine]
      using hl
  · intro j hj
    have hline : (lineEquivFin (F := F)).symm j = l := huniq
      ((lineEquivFin (F := F)).symm j) (by
      simpa [mem_indexedLineFinset, indexedLine] using hj)
    apply (lineEquivFin (F := F)).symm.injective
    simp [hline]

end PlaneModel
end P732
end ErdosProblems
