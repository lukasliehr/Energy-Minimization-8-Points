import AllS.Units.N_GI.N_matching_delete.All
import AllS.Units.N_FI.N_newton_hermite.All


/-!
# The ordered lists of the tags as literals

The statements `invariantTagList D = […]`, `parityTagList D = […]` of the existing proof
(`AllS/Units/N_FI/N_kernels/N_finite_layout_linkage.lean`, copied with their proofs). That module also proves the
identities of the raw catalogue of the old certificates (15 minutes of CPU time), which the direct check does not
use; the layout of the direct check (`LayoutLit.lean`) needs only these lists.
-/

noncomputable section
open scoped BigOperators
namespace Direct8.V2.Tags
open Blueprint.Thomson.Finite

local instance : DecidableRel tagLE := fun t u => inferInstanceAs (Decidable (tagKey t≤tagKey u))
local instance : IsTrans Tag tagLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
local instance : Std.Antisymm tagLE := ⟨fun _ _ h₁ h₂ => tagKey_injective (le_antisymm h₁ h₂)⟩
local instance : Std.Total tagLE := ⟨fun t u => le_total (tagKey t) (tagKey u)⟩
local instance : DecidableRel parityLE := fun t u => inferInstanceAs (Decidable (parityKey t≤parityKey u))
local instance : IsTrans Tag parityLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
local instance : Std.Antisymm parityLE := ⟨fun _ _ h₁ h₂ => by
  exact congrArg tagOfKey (le_antisymm h₁ h₂)⟩
local instance : Std.Total parityLE := ⟨fun t u => le_total (parityKey t) (parityKey u)⟩

theorem invariantTagList_literal (D : ℕ) (l : List Tag) (hn : l.Nodup)
    (he : l.toFinset=InvariantTags D) (hs : l.Pairwise tagLE) : invariantTagList D=l := by
  unfold invariantTagList
  rw [← he]
  exact (List.toFinset_sort (r:=tagLE) hn).2 hs

theorem parityTagList_literal (D : ℕ) (l : List Tag) (hn : l.Nodup)
    (he : l.toFinset=ParityTags D) (hs : l.Pairwise parityLE) : parityTagList D=l := by
  unfold parityTagList
  rw [← he]
  exact (List.toFinset_sort (r:=parityLE) hn).2 hs

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem invariantTagList_1 : invariantTagList 1 = [(0,0,0),(1,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_2 : invariantTagList 2 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_3 : invariantTagList 3 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_4 : invariantTagList 4 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0),(0,2,0),(1,0,1),(2,1,0),(4,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_5 : invariantTagList 5 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0),(0,2,0),(1,0,1),(2,1,0),(4,0,0),(0,1,1),(1,2,0),(2,0,1),(3,1,0),(5,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_6 : invariantTagList 6 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0),(0,2,0),(1,0,1),(2,1,0),(4,0,0),(0,1,1),(1,2,0),(2,0,1),(3,1,0),(5,0,0),(0,0,2),(0,3,0),(1,1,1),(2,2,0),(3,0,1),(4,1,0),(6,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_7 : invariantTagList 7 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0),(0,2,0),(1,0,1),(2,1,0),(4,0,0),(0,1,1),(1,2,0),(2,0,1),(3,1,0),(5,0,0),(0,0,2),(0,3,0),(1,1,1),(2,2,0),(3,0,1),(4,1,0),(6,0,0),(0,2,1),(1,0,2),(1,3,0),(2,1,1),(3,2,0),(4,0,1),(5,1,0),(7,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_8 : invariantTagList 8 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0),(0,2,0),(1,0,1),(2,1,0),(4,0,0),(0,1,1),(1,2,0),(2,0,1),(3,1,0),(5,0,0),(0,0,2),(0,3,0),(1,1,1),(2,2,0),(3,0,1),(4,1,0),(6,0,0),(0,2,1),(1,0,2),(1,3,0),(2,1,1),(3,2,0),(4,0,1),(5,1,0),(7,0,0),(0,1,2),(0,4,0),(1,2,1),(2,0,2),(2,3,0),(3,1,1),(4,2,0),(5,0,1),(6,1,0),(8,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem invariantTagList_9 : invariantTagList 9 = [(0,0,0),(1,0,0),(0,1,0),(2,0,0),(0,0,1),(1,1,0),(3,0,0),(0,2,0),(1,0,1),(2,1,0),(4,0,0),(0,1,1),(1,2,0),(2,0,1),(3,1,0),(5,0,0),(0,0,2),(0,3,0),(1,1,1),(2,2,0),(3,0,1),(4,1,0),(6,0,0),(0,2,1),(1,0,2),(1,3,0),(2,1,1),(3,2,0),(4,0,1),(5,1,0),(7,0,0),(0,1,2),(0,4,0),(1,2,1),(2,0,2),(2,3,0),(3,1,1),(4,2,0),(5,0,1),(6,1,0),(8,0,0),(0,0,3),(0,3,1),(1,1,2),(1,4,0),(2,2,1),(3,0,2),(3,3,0),(4,1,1),(5,2,0),(6,0,1),(7,1,0),(9,0,0)] := by
  apply invariantTagList_literal <;> decide

theorem parityTagList_3 : parityTagList 3 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)] := by
  apply parityTagList_literal <;> decide

theorem parityTagList_4 : parityTagList 4 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0),(0,0,2),(0,2,1),(0,4,0),(1,1,1),(1,3,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0)] := by
  apply parityTagList_literal <;> decide

theorem parityTagList_5 : parityTagList 5 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0),(0,0,2),(0,2,1),(0,4,0),(1,1,1),(1,3,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0),(0,1,2),(0,3,1),(0,5,0),(1,0,2),(1,2,1),(1,4,0),(2,1,1),(2,3,0),(3,0,1),(3,2,0),(4,1,0),(5,0,0)] := by
  apply parityTagList_literal <;> decide

theorem parityTagList_6 : parityTagList 6 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0),(0,0,2),(0,2,1),(0,4,0),(1,1,1),(1,3,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0),(0,1,2),(0,3,1),(0,5,0),(1,0,2),(1,2,1),(1,4,0),(2,1,1),(2,3,0),(3,0,1),(3,2,0),(4,1,0),(5,0,0),(0,0,3),(0,2,2),(0,4,1),(0,6,0),(1,1,2),(1,3,1),(1,5,0),(2,0,2),(2,2,1),(2,4,0),(3,1,1),(3,3,0),(4,0,1),(4,2,0),(5,1,0),(6,0,0)] := by
  apply parityTagList_literal <;> decide

theorem parityTagList_7 : parityTagList 7 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0),(0,0,2),(0,2,1),(0,4,0),(1,1,1),(1,3,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0),(0,1,2),(0,3,1),(0,5,0),(1,0,2),(1,2,1),(1,4,0),(2,1,1),(2,3,0),(3,0,1),(3,2,0),(4,1,0),(5,0,0),(0,0,3),(0,2,2),(0,4,1),(0,6,0),(1,1,2),(1,3,1),(1,5,0),(2,0,2),(2,2,1),(2,4,0),(3,1,1),(3,3,0),(4,0,1),(4,2,0),(5,1,0),(6,0,0),(0,1,3),(0,3,2),(0,5,1),(0,7,0),(1,0,3),(1,2,2),(1,4,1),(1,6,0),(2,1,2),(2,3,1),(2,5,0),(3,0,2),(3,2,1),(3,4,0),(4,1,1),(4,3,0),(5,0,1),(5,2,0),(6,1,0),(7,0,0)] := by
  apply parityTagList_literal <;> decide

theorem parityTagList_8 : parityTagList 8 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0),(0,0,2),(0,2,1),(0,4,0),(1,1,1),(1,3,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0),(0,1,2),(0,3,1),(0,5,0),(1,0,2),(1,2,1),(1,4,0),(2,1,1),(2,3,0),(3,0,1),(3,2,0),(4,1,0),(5,0,0),(0,0,3),(0,2,2),(0,4,1),(0,6,0),(1,1,2),(1,3,1),(1,5,0),(2,0,2),(2,2,1),(2,4,0),(3,1,1),(3,3,0),(4,0,1),(4,2,0),(5,1,0),(6,0,0),(0,1,3),(0,3,2),(0,5,1),(0,7,0),(1,0,3),(1,2,2),(1,4,1),(1,6,0),(2,1,2),(2,3,1),(2,5,0),(3,0,2),(3,2,1),(3,4,0),(4,1,1),(4,3,0),(5,0,1),(5,2,0),(6,1,0),(7,0,0),(0,0,4),(0,2,3),(0,4,2),(0,6,1),(0,8,0),(1,1,3),(1,3,2),(1,5,1),(1,7,0),(2,0,3),(2,2,2),(2,4,1),(2,6,0),(3,1,2),(3,3,1),(3,5,0),(4,0,2),(4,2,1),(4,4,0),(5,1,1),(5,3,0),(6,0,1),(6,2,0),(7,1,0),(8,0,0)] := by
  apply parityTagList_literal <;> decide

theorem parityTagList_9 : parityTagList 9 = [(0,0,0),(0,1,0),(1,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0),(0,1,1),(0,3,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0),(0,0,2),(0,2,1),(0,4,0),(1,1,1),(1,3,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0),(0,1,2),(0,3,1),(0,5,0),(1,0,2),(1,2,1),(1,4,0),(2,1,1),(2,3,0),(3,0,1),(3,2,0),(4,1,0),(5,0,0),(0,0,3),(0,2,2),(0,4,1),(0,6,0),(1,1,2),(1,3,1),(1,5,0),(2,0,2),(2,2,1),(2,4,0),(3,1,1),(3,3,0),(4,0,1),(4,2,0),(5,1,0),(6,0,0),(0,1,3),(0,3,2),(0,5,1),(0,7,0),(1,0,3),(1,2,2),(1,4,1),(1,6,0),(2,1,2),(2,3,1),(2,5,0),(3,0,2),(3,2,1),(3,4,0),(4,1,1),(4,3,0),(5,0,1),(5,2,0),(6,1,0),(7,0,0),(0,0,4),(0,2,3),(0,4,2),(0,6,1),(0,8,0),(1,1,3),(1,3,2),(1,5,1),(1,7,0),(2,0,3),(2,2,2),(2,4,1),(2,6,0),(3,1,2),(3,3,1),(3,5,0),(4,0,2),(4,2,1),(4,4,0),(5,1,1),(5,3,0),(6,0,1),(6,2,0),(7,1,0),(8,0,0),(0,1,4),(0,3,3),(0,5,2),(0,7,1),(0,9,0),(1,0,4),(1,2,3),(1,4,2),(1,6,1),(1,8,0),(2,1,3),(2,3,2),(2,5,1),(2,7,0),(3,0,3),(3,2,2),(3,4,1),(3,6,0),(4,1,2),(4,3,1),(4,5,0),(5,0,2),(5,2,1),(5,4,0),(6,1,1),(6,3,0),(7,0,1),(7,2,0),(8,1,0),(9,0,0)] := by
  apply parityTagList_literal <;> decide

end Direct8.V2.Tags
