import Doors.Construction.CantorHistory
import Doors.Results.Count

namespace Doors.Results
open Cantor

/-- The first room is still visited. Only the modified appraiser omits it. -/
theorem cantor (n : ℕ) :
    let encode := fun b : Fin n → Bool => walk (List.ofFn b)
    (Set.range encode).ncard = 2^n ∧
    (∀ b, (encode b).length = 4*n+22 ∧ Legal (encode b) (gate (List.ofFn b)) ∧
      decode (omitFirst (encode b)) = List.ofFn b) ∧
    (∀ b c, diskHistory (encode b) = diskHistory (encode c) ∧
      reverseDiskHistory (encode b) = reverseDiskHistory (encode c)) := by
  dsimp only
  refine ⟨message_count (walk_injective.comp List.ofFn_injective), ?_, ?_⟩
  · exact fun b => ⟨by rw [Cantor.length, List.length_ofFn], legal _, decode_omit _⟩
  · intro b c
    have len : (List.ofFn b).length = (List.ofFn c).length := by simp
    exact ⟨forward len, backward len⟩

/-- No postprocessing of the original pair of histories, including deleting
the first report, can distinguish same-length messages. -/
theorem postprocess {α : Type} (f : List Disk → List Disk → α)
    {bs cs : List Bool} (len : bs.length = cs.length) :
    f (diskHistory (walk bs)) (reverseDiskHistory (walk bs)) =
    f (diskHistory (walk cs)) (reverseDiskHistory (walk cs)) := by
  rw [forward len, backward len]

end Doors.Results
