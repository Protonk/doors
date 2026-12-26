import Doors.Geometry.Disk

namespace Doors
noncomputable section

/-- The usual record is one disk per nonempty prefix, in visit order. -/
def diskHistory (s : List Grid) : List Disk :=
  (List.range s.length).map (fun i => minimumDisk (s.take (i+1)))

def reverseDiskHistory (s : List Grid) : List Disk := diskHistory s.reverse

/-- Ignore the specified one-based *visits* before appraisal. The clock
still advances. An empty obligation reports none. -/
def omitHistory (s : List Grid) (skipVisit : ℕ → Bool) : List (Option Disk) :=
  (List.range s.length).map fun i =>
    let ps := ((s.take (i+1)).zipIdx 1).filterMap
      (fun (p,k) => if skipVisit k then none else some p)
    if ps = [] then none else some (minimumDisk ps)

theorem diskHistory_eq {s t : List Grid} (len : s.length = t.length)
    (h : ∀ i, 0 < i → i ≤ s.length → minimumDisk (s.take i) = minimumDisk (t.take i)) :
    diskHistory s = diskHistory t := by
  unfold diskHistory
  rw [← len]
  exact List.map_congr_left fun i hi => h _ (Nat.succ_pos i) (List.mem_range.mp hi)

end
end Doors
