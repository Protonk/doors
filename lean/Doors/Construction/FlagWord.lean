import Doors.Walk.Basic

/-!
The flag walk in the original entrance frame. We retain the proof's
parameter `h = 14 + 8*j` but subtract one from each written x coordinate.
The block's bottom right variable square is therefore at x = h − 1.
-/

namespace Doors

def flagApproach : List Grid :=
  [(0,0),(-1,0),(-1,1),(0,1),(0,2),(1,2),(1,3),(2,3),(2,4),(3,4),
   (3,5),(4,5),(4,6),(5,6),(5,5),(6,5),(6,6),(7,6),(7,5),(8,5),
   (8,6),(9,6),(9,5),(10,5),(10,6),(11,6),(11,7),(12,7),(12,6)]

def flagBlock (h : ℤ) (b : Bool) : List Grid :=
  let a : ℤ := if b then 0 else 2
  [(h-1,6),(h-1,5),(h-2,5),(h-2,4),(h-3,4),(h-3,3),(h-4,3),
   (h-4,2),(h-3,2),(h-3,1),(h-2,1),(h-2,a),(h-1,a),(h-1,1)]

def flagBridge (h : ℤ) : List Grid :=
  [(h,1),(h,2),(h+1,2),(h+1,3),(h+2,3),(h+2,4),(h+3,4),
   (h+3,5),(h+4,5),(h+4,6),(h+5,6),(h+5,7),(h+6,7),(h+6,6)]

def flagBody (h : ℤ) : List Bool → List Grid
  | [] => []
  | [b] => flagBlock h b
  | b :: c :: bs => flagBlock h b ++ flagBridge h ++ flagBody (h+8) (c :: bs)

/-- The pairs of columns on the westbound leg. -/
def flagWest : ℕ → List Grid
  | 0 => [(2,-2),(1,-2)]
  | n+1 =>
      let x := 2*((n:ℤ)+1)
      [(x+2,-2),(x+1,-2),(x+1,-1),(x,-1)] ++ flagWest n

def flagReturn (n : ℕ) : List Grid :=
  let h := 6+8*(n:ℤ)
  [(h,1),(h,0),(h+1,0),(h+1,-1),(h,-1)] ++ flagWest (4*n+2)

def flagWalk (bs : List Bool) : List Grid :=
  flagApproach ++ flagBody 14 bs ++ flagReturn bs.length

/-- The former exit becomes the first extra room, when there is padding. -/
def padGate (k : ℕ) : Grid :=
  (1 + ((k+1)/2 : ℕ), if k % 4 < 2 then -3 else -4)

def flagPad (k : ℕ) : List Grid := (List.range k).map padGate

def flagPadded (bs : List Bool) (k : ℕ) : List Grid := flagWalk bs ++ flagPad k

theorem flagReturn_cons (n : ℕ) : ∃ tail, flagReturn n = (6+8*(n:ℤ),1) :: tail :=
  ⟨_, rfl⟩

private theorem flagWest_witness (n : ℕ) : (2,-1) ∈ flagWest (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => exact List.mem_append_right _ ih

theorem flagReturn_witnesses (n : ℕ) :
    (2,-1) ∈ flagReturn n ∧ (7+8*(n:ℤ),-1) ∈ flagReturn n := by
  constructor
  · exact List.mem_append_right _ (flagWest_witness _)
  · apply List.mem_append_left
    rw [show 7 + 8*(n:ℤ) = 6+8*(n:ℤ)+1 by omega]
    simp only [List.mem_cons, true_or, or_true]

theorem flagWest_mem_bounds {n : ℕ} {r : Grid} (hr : r ∈ flagWest n) :
    1 ≤ r.1 ∧ r.1 ≤ 2*(n:ℤ)+2 ∧ (r.2 = -2 ∨ r.2 = -1) ∧
      (r.1 = 2*(n:ℤ)+2 → r.2 = -2) := by
  induction n with
  | zero =>
    simp [flagWest] at hr
    rcases hr with rfl|rfl <;> decide
  | succ n ih =>
    rw [flagWest] at hr
    rcases List.mem_append.mp hr with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> dsimp <;> omega
    · have := ih h
      omega

theorem flagReturn_mem_bounds {n : ℕ} {r : Grid} (hr : r ∈ flagReturn n) :
    -2 ≤ r.2 ∧ r.2 ≤ 1 := by
  rcases List.mem_append.mp hr with h | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> decide
  · have := flagWest_mem_bounds h
    omega

theorem flagPad_mem_bounds {k : ℕ} {r : Grid} (hr : r ∈ flagPad k) :
    -4 ≤ r.2 ∧ r.2 ≤ -3 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp only [padGate]
  split <;> decide

@[simp] theorem flagApproach_length : flagApproach.length = 29 := rfl

@[simp] theorem flagBlock_length (h : ℤ) (b : Bool) : (flagBlock h b).length = 14 := rfl

@[simp] theorem flagBridge_length (h : ℤ) : (flagBridge h).length = 14 := rfl

theorem flagBody_length {bs : List Bool} (h : ℤ) (hne : bs ≠ []) :
    (flagBody h bs).length + 14 = 28*bs.length := by
  induction bs generalizing h with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs =>
      have := ih (h+8) (by simp)
      simp only [flagBody, List.length_append, flagBridge_length,
        flagBlock_length, List.length_cons] at *
      omega

@[simp] theorem flagWest_length (n : ℕ) : (flagWest n).length = 4*n+2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [flagWest, List.length_append, List.length_cons, List.length_nil, ih]
    omega

@[simp] theorem flagReturn_length (n : ℕ) : (flagReturn n).length = 16*n + 15 := by
  simp only [flagReturn, List.length_append, List.length_cons,
    List.length_nil, flagWest_length]
  omega

@[simp] theorem flagPad_length (k : ℕ) : (flagPad k).length = k := by
  simp [flagPad]

theorem flagWalk_length {bs : List Bool} (h : bs ≠ []) :
    (flagWalk bs).length = 44*bs.length+30 := by
  have := flagBody_length 14 h
  simp only [flagWalk, List.length_append, flagApproach_length, flagReturn_length]
  omega

theorem flagPadded_length {bs : List Bool} (h : bs ≠ []) (k : ℕ) :
    (flagPadded bs k).length = 44*bs.length + 30 + k := by
  simp [flagPadded, flagWalk_length h]

end Doors
