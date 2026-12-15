/-
Lower bound for Erdős problem 732 by Noga Alon, formalized by Jingxuan Ding.
Pinned source: https://github.com/SpringSense-Innovation-Institute/ai-for-math-lean/tree/7222fb34e4763dc4609621f0e0e8c3aa5b51a9b6/erdos-problems/erdos732
Adapted to the Lean4Human module layout. MIT notice in BlockProfiles.Lower.Basic.
-/

import BlockProfiles.Lower.FiniteFieldCard
import BlockProfiles.Lower.ProjectivePlane.PairUnique

noncomputable section

namespace ErdosProblems
namespace P732

namespace PlaneModel

def projectivePlaneOfField (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ProjectivePlane (Fintype.card F) where
  Point := PlaneModel.Point F
  instFintypePoint := Fintype.ofFinite (PlaneModel.Point F)
  instDecidableEqPoint := Classical.decEq (PlaneModel.Point F)
  card_points := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_point (F := F)
  line := indexedLineFinset (F := F)
  line_card := indexedLineFinset_card (F := F)
  pair_unique_line := by
    intro a b hab
    exact indexedLine_unique_of_pair (F := F) hab

end PlaneModel

theorem projectivePlane_of_primePower {q : ℕ} :
    PrimePower q → Nonempty (ProjectivePlane q) := by
  intro hq
  rcases hq.exists_finite_field with ⟨F, instField, instFintype, instDecidable, hcard⟩
  letI : Field F := instField
  letI : Fintype F := instFintype
  letI : DecidableEq F := instDecidable
  exact ⟨hcard ▸ PlaneModel.projectivePlaneOfField F⟩

end P732
end ErdosProblems
