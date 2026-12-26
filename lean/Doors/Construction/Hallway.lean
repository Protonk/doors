import Doors.Construction.HallwayDisk

/-!
Taxicab travel of the center of the Euclidean minimum disk. The reader
can compute these quantities from the history alone, without the walk.
-/
namespace Doors.Hallway
noncomputable section

def distance (d e : Disk) : ℝ := |d.x - e.x| + |d.y - e.y|

def steps (d : Disk) : List Disk → ℝ
  | [] => 0
  | e::ds => distance d e + steps e ds

def travel : List Disk → ℝ
  | [] => 0
  | d::ds => steps d ds

def displacement : List Disk → ℝ
  | [] => 0
  | d::ds => distance d ((d::ds).getLast (by simp))

def excess (ds : List Disk) : ℝ := travel ds - displacement ds

private theorem step_formula (h : ℤ) (bs : List Bool) :
    steps (box 1 h) (rest h bs) = (bs.length:ℝ) + bs.count false + 1/2 := by
  induction bs generalizing h with
  | nil => norm_num [rest, steps, distance, box]
  | cons b bs ih =>
    rw [rest, steps, steps, steps, steps, ih]
    cases b <;> norm_num [distance, box, width] <;> ring_nf <;> norm_num

theorem forward_travel (bs : List Bool) :
    travel (diskHistory (walk bs)) = (bs.length:ℝ) + 3/2 + bs.count false := by
  rw [forward_history, forward, travel, steps, steps, step_formula]
  norm_num [box,distance]
  ring

private theorem last_report (h : ℤ) (bs : List Bool) (d : Disk) :
    (d :: rest h bs).getLast (by simp) = box 2 (h + 2 * bs.length) := by
  induction bs generalizing h d with
  | nil => simp [rest]
  | cons b bs ih =>
    change (box 1 (h+2)::rest (h+2) bs).getLast (by simp) = _
    rw [ih]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    congr 1
    ring

theorem forward_last (bs : List Bool) :
    (forward bs).getLast (by simp [forward]) = box 2 (height bs) := by
  exact last_report 1 bs (box 1 1)

theorem forward_displacement (bs : List Bool) :
    displacement (diskHistory (walk bs)) = (bs.length:ℝ) + 3/2 := by
  rw [forward_history]
  change distance (box 0 0) ((forward bs).getLast (by simp [forward])) = _
  rw [forward_last]
  norm_num [distance, box, height]
  rw [abs_of_nonneg (by positivity)]
  ring

private theorem distance_turn (H : ℤ) (d e : Disk) :
    distance (turnDisk H d) (turnDisk H e) = distance d e := by
  simp only [distance,turnDisk]
  rw [show 2-d.x-(2-e.x) = -(d.x-e.x) by ring,
    show (H:ℝ)-d.y-(H-e.y) = -(d.y-e.y) by ring, abs_neg, abs_neg]

private theorem travel_turn (H : ℤ) (ds : List Disk) :
    travel (ds.map (turnDisk H)) = travel ds := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    change steps (turnDisk H d) (ds.map (turnDisk H)) = steps d ds
    induction ds generalizing d with
    | nil => rfl
    | cons e es ih => rw [List.map_cons, steps, steps, distance_turn, ih]

private theorem displacement_turn (H : ℤ) (ds : List Disk) :
    displacement (ds.map (turnDisk H)) = displacement ds := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    change distance (turnDisk H d) (((d::ds).map (turnDisk H)).getLast (by simp)) = _
    rw [List.getLast_map, distance_turn]
    rfl

/-- The whole family has one final disk at each length. -/
theorem final_disk (bs : List Bool) :
    minimumDisk (walk bs) = box 2 (height bs) := by
  have he := congrArg List.getLast? (forward_history bs)
  rw [List.getLast?_eq_some_getLast (l := forward bs) (by simp [forward]), forward_last,
    diskHistory, List.getLast?_map, List.getLast?_range, if_neg (by rw [walk_length]; omega),
    Option.map_some, Nat.sub_add_cancel (by rw [walk_length]; omega), List.take_length] at he
  exact Option.some.inj he

private theorem flipped_count (bs : List Bool) :
    (flipped bs).count false = bs.count true := by
  have h (s : List Bool) : (s.map (!·)).count false = s.count true := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simp [ih]
  rw [flipped, h, List.count_reverse]

theorem reverse_travel (bs : List Bool) :
    travel (reverseDiskHistory (walk bs)) = (bs.length:ℝ) + 3/2 + bs.count true := by
  rw [reverse_history, travel_turn, ← forward_history, forward_travel, flipped_count]
  simp [flipped]

theorem reverse_displacement (bs : List Bool) :
    displacement (reverseDiskHistory (walk bs)) = (bs.length:ℝ) + 3/2 := by
  rw [reverse_history, displacement_turn, ← forward_history, forward_displacement]
  simp [flipped]

theorem excess_forward (bs : List Bool) :
    excess (diskHistory (walk bs)) = (bs.count false : ℝ) := by
  rw [excess, forward_travel, forward_displacement]
  ring

theorem excess_reverse (bs : List Bool) :
    excess (reverseDiskHistory (walk bs)) = (bs.count true : ℝ) := by
  rw [excess, reverse_travel, reverse_displacement]
  ring

/-- B counts zero bits forward and one bits in reverse. Both quantities
measure the full taxicab excess, including both halves of each reversal. -/
theorem hallway (bs : List Bool) :
    excess (diskHistory (walk bs)) = (bs.length:ℝ) - bs.count true ∧
    excess (reverseDiskHistory (walk bs)) = (bs.count true : ℝ) ∧
    excess (diskHistory (walk bs)) + excess (reverseDiskHistory (walk bs)) =
      (bs.length:ℝ) ∧
    excess (diskHistory (walk bs)) - excess (reverseDiskHistory (walk bs)) =
      (bs.length:ℝ) - 2*bs.count true := by
  have h : bs.count false + bs.count true = bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases b <;> simp <;> omega
  have hc : (bs.count false:ℝ) + bs.count true = bs.length := by exact_mod_cast h
  rw [excess_forward, excess_reverse]
  exact ⟨by linarith,rfl,hc,by linarith⟩

end
end Doors.Hallway
