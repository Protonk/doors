import Doors.Construction.CantorGeometry
import Doors.Observation.History

namespace Doors.Cantor
noncomputable section

/-- Cells other than the origin just before a bit. The only permitted
extreme heights are 1 and 2 at the left edge and 1 at the right. -/
def Ready (t : ℤ) (s : List Grid) : Prop :=
  4 ≤ t ∧ (0,1) ∈ s ∧ (0,2) ∈ s ∧ ∀ p ∈ s, allowed t true p ∧ (p.1 = t → p.2 = 1)

def opening : List Grid := lead.tail ++ joinPair 4

theorem ready_opening : Ready 4 opening := by
  unfold Ready allowed opening lead joinPair
  decide

@[simp] theorem opening_length : opening.length = 11 := by rfl

theorem ready_append {t : ℤ} {s : List Grid} (hr : Ready t s) (b : Bool) :
    Ready (t+2) (s ++ block t b) := by
  obtain ⟨ht,h₁,h₂,hs⟩ := hr
  refine ⟨by omega, List.mem_append_left _ h₁, List.mem_append_left _ h₂, ?_⟩
  rintro ⟨x,y⟩ hp
  rcases List.mem_append.mp hp with hp | hp
  · have := hs _ hp
    simp only [allowed, if_true] at this ⊢
    omega
  · cases b <;> simp [allowed, block, height, joinPair] at hp ⊢ <;> omega

def remaining (t : ℤ) (bs : List Bool) : List Grid :=
  street t bs ++ finish (endCol t bs)

@[simp] theorem remaining_cons (t : ℤ) (b : Bool) (bs : List Bool) :
    remaining t (b :: bs) = block t b ++ remaining (t+2) bs := by
  simp [remaining, street]

theorem walk_eq (bs : List Bool) :
    walk bs = (0,0) :: (opening ++ remaining 4 bs) := by
  simp [walk, opening, remaining, lead]

def short (s : List Grid) := ∀ p ∈ s, 0 ≤ p.2 ∧ p.2 ≤ 3

theorem short_remaining (t : ℤ) (bs : List Bool) : short (remaining t bs) := by
  induction bs generalizing t with
  | nil =>
    rintro ⟨x,y⟩ hp
    simp [remaining, street, finish] at hp
    dsimp
    omega
  | cons b bs ih =>
    rw [remaining_cons]
    rintro ⟨x,y⟩ hp
    rcases List.mem_append.mp hp with h | h
    · cases b <;> simp [block, height, joinPair] at h ⊢ <;> omega
    · exact ih (t+2) _ h

/-- Before the next join there are three sample times, with widths t,
t + 1 and t + 1. The first is sufficient for decoding. -/
private theorem frontier_disk {t : ℤ} {s : List Grid} (hr : Ready t s)
    (b skipOne : Bool) (r : ℕ) (ir : r ≤ 2) :
    minimumDisk ((if skipOne then s else (0,0) :: s) ++ (block t b).take (r+1)) =
    rect (if r = 0 then t else t+1) (skipOne && b) := by
  obtain ⟨ht,h₁,h₂,hs⟩ := hr
  let h := if r = 0 then t else t+1
  have hh : 4 ≤ h := by unfold h; split <;> omega
  let left := if b then (if skipOne then 1 else 0) else (2:ℤ)
  have span : |(left:ℝ) - height b| + 1 = if skipOne && b then 2 else 3 := by
    cases b <;> cases skipOne <;> norm_num [height, left]
  apply minimumDisk_eq
  apply rect_min hh (l := left) (r := height b) _ _ span
  · apply rect_covers hh
    rintro ⟨x,y⟩ hp
    rcases List.mem_append.mp hp with prev | arrival
    · have hc : (x,y) ∈ s ∨ x = 0 ∧ y = 0 ∧ skipOne = false := by
        cases skipOne <;> simp at prev ⊢ <;> tauto
      rcases hc with hp | ⟨rfl,rfl,rfl⟩
      · have := hs _ hp
        cases b <;> cases skipOne <;> simp [allowed,h] at this ⊢ <;> split <;> omega
      · simp [allowed]; omega
    · have q : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases q with rfl|rfl|rfl <;> cases b <;> cases skipOne <;>
        simp [block, height, joinPair, h, allowed] at arrival ⊢ <;> omega
  · apply List.mem_append_left
    cases b <;> cases skipOne <;> simp [left,h₁,h₂]
  · apply List.mem_append_right
    have q : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases q with rfl|rfl|rfl <;> simp [block, h, joinPair]

/-- Any further rooms in the four-row strip may be appended.
Keep only the shared rooms of this block in the calculation. -/
private theorem after_join {t : ℤ} {s u : List Grid} (hr : Ready t s)
    (hu : short u) (b : Bool) :
    minimumDisk (((0,0) :: s) ++ (block t b ++ u)) =
    minimumDisk (((0,0) :: s) ++ (joinPair (t+2) ++ u)) := by
  let S : List Grid := ((0,0) :: s) ++ (joinPair (t+2) ++ u)
  have hs : S ≠ [] := by simp [S]
  have hd := minimumDisk_spec S hs
  have hn : short S := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_cons.mp h with rfl|h
      · decide
      · obtain ⟨_,_,hy,hz,_⟩ := (hr.2.2.2 _ h).1
        exact ⟨hy,hz⟩
    · rcases List.mem_append.mp h with h|h
      · simp [joinPair] at h
        rcases h with rfl|rfl <;> norm_num
      · exact hu _ h
  have hv : 0 ≤ (minimumDisk S).y ∧ (minimumDisk S).y ≤ 3 := by
    apply hd.bounds_y hs
    intro p hp
    exact_mod_cast hn p hp
  have left : (0,height b) ∈ S := by cases b <;> simp [S, height, hr.2.2.1]
  have right : (t+2,1) ∈ S := by simp [S,joinPair]
  have detour (z : ℤ) (hz : z = t ∨ z = t+1) :
      far (minimumDisk S).x (minimumDisk S).y (z,height b) ≤ (minimumDisk S).r2 := by
    have ht := hr.1
    apply bridge hd.1 hv (by omega) (by omega) (by omega) _ left right
    cases b <;> simp [height]
  apply minimumDisk_eq
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hd.1 _ (List.mem_append_left _ h)
    · simp only [block, List.cons_append, List.mem_cons] at h
      rcases h with rfl|rfl|h
      · exact detour _ (Or.inl rfl)
      · exact detour _ (Or.inr rfl)
      · exact hd.1 _ (List.mem_append_right _ h)
  · intro e he
    apply hd.2
    intro p hp
    apply he
    simp only [S, block, List.mem_append, List.mem_cons] at hp ⊢
    tauto

private theorem one_bit {t : ℤ} {s u : List Grid} (hr : Ready t s)
    (hu : short u) (b c : Bool) (n : ℕ) :
    minimumDisk ((((0,0) :: s) ++ (block t b ++ u)).take n) =
    minimumDisk ((((0,0) :: s) ++ (block t c ++ u)).take n) := by
  by_cases pre : n ≤ ((0,0) :: s).length
  · rw [List.take_append_of_le_length pre, List.take_append_of_le_length pre]
  let k := n - ((0,0) :: s).length
  have cut : n = ((0,0) :: s).length + k := by unfold k; omega
  rw [cut, List.take_length_add_append, List.take_length_add_append]
  have len (a) : (block t a).length = 4 := rfl
  by_cases hk : k ≤ 3
  · rw [List.take_append_of_le_length (by rw [len]; omega),
        List.take_append_of_le_length (by rw [len]; omega)]
    let r := k-1
    have hr' : r ≤ 2 := by dsimp [r]; omega
    rw [show k = r+1 by dsimp [r]; omega]
    exact (frontier_disk hr b false r hr').trans (frontier_disk hr c false r hr').symm
  · have cut' (a : Bool) : (block t a ++ u).take k = block t a ++ u.take (k-4) := by
      rw [List.take_append, List.take_of_length_le (by rw [len]; omega), len]
    have hu' : short (u.take (k-4)) := fun p hp => hu p (List.mem_of_mem_take hp)
    rw [cut', cut', after_join hr hu', after_join hr hu']

theorem same_prefix {t : ℤ} {s : List Grid} (hr : Ready t s)
    {bs cs : List Bool} (len : bs.length = cs.length) (n : ℕ) :
    minimumDisk ((((0,0) :: s) ++ remaining t bs).take n) =
    minimumDisk ((((0,0) :: s) ++ remaining t cs).take n) := by
  induction bs generalizing cs t s with
  | nil => cases cs <;> simp_all
  | cons b bs ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      rw [remaining_cons, remaining_cons]
      refine (one_bit hr (short_remaining _ _) b c n).trans ?_
      simpa only [List.cons_append, List.append_assoc] using ih (ready_append hr c) len

theorem forward_prefix {bs cs : List Bool} (len : bs.length = cs.length) (n : ℕ) :
    minimumDisk ((walk bs).take n) = minimumDisk ((walk cs).take n) := by
  rw [walk_eq, walk_eq]
  exact same_prefix ready_opening len n

theorem forward {bs cs : List Bool} (len : bs.length = cs.length) :
    diskHistory (walk bs) = diskHistory (walk cs) :=
  diskHistory_eq (by simp [length, len]) fun n _ _ => forward_prefix len n

theorem backward {bs cs : List Bool} (len : bs.length = cs.length) :
    reverseDiskHistory (walk bs) = reverseDiskHistory (walk cs) := by
  apply diskHistory_eq (by simp [length, len])
  intro n hn _
  let X := endCol 4 bs + 3
  have hX : X = endCol 4 cs + 3 := by simp [X,endCol,len]
  have pos (bs : List Bool) : ((walk bs).reverse.take n) ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp only [List.length_take, List.length_reverse, length, List.length_nil] at e
    omega
  rw [reflect_min X _ (pos bs), reflect_min X _ (pos cs),
      List.map_take, List.map_take, reverse_walk, hX, reverse_walk]
  rw [forward_prefix (bs:=bs.reverse) (cs:=cs.reverse) (by simpa using len)]

private theorem read_block {t : ℤ} {s : List Grid} (hr : Ready t s)
    {bs : List Bool} {j : ℕ} (hj : j < bs.length) (r : ℕ) (hr' : r ≤ 2) :
    2 * ((minimumDisk ((s ++ remaining t bs).take (s.length + 4*j + r + 1))).y - 1) =
    if bs[j] then 1 else 0 := by
  induction bs generalizing t s j with
  | nil => simp at hj
  | cons b bs ih =>
    rw [remaining_cons]
    cases j with
    | zero =>
      rw [show s.length + 4*0 + r + 1 = s.length + (r+1) by omega, List.take_length_add_append,
        List.take_append_of_le_length (by change r+1 ≤ 4; omega)]
      have hd : minimumDisk (s ++ (block t b).take (r+1)) =
          rect (if r = 0 then t else t+1) b := by simpa using frontier_disk hr b true r hr'
      rw [hd]
      cases b <;> norm_num [rect]
    | succ j =>
      rw [← List.append_assoc]
      have e : s.length + 4*(j+1) + r + 1 = (s ++ block t b).length + 4*j + r + 1 := by
        rw [List.length_append, show (block t b).length = 4 by rfl]
        omega
      rw [e, List.getElem_cons_succ]
      apply ih (ready_append hr b)

private theorem keep_all (s : List Grid) (k : ℕ) (hk : 2 ≤ k) :
    (s.zipIdx k).filterMap (fun x => if x.2 = 1 then none else some x.1) = s := by
  induction s generalizing k with
  | nil => simp
  | cons p s ih =>
    simp [List.zipIdx_cons, show k ≠ 1 by omega]
    exact ih _ (by omega)

/-- See only the center height at a zero-based report index. Empty
obligations and out-of-range lookups carry no height. -/
def reportY (reports : List (Option Disk)) (index : ℕ) : Option ℝ :=
  (reports[index]?).bind fun d => d.map Disk.y

def omitFirst (s : List Grid) : List (Option Disk) := omitHistory s (· == 1)

private theorem read_height {p : Grid} {s : List Grid} {i : ℕ}
    (lo : 0 < i) (hi : i ≤ s.length) :
    reportY (omitFirst (p :: s)) i = some (minimumDisk (s.take i)).y := by
  have hn : s.take i ≠ [] := by
    intro h
    have e := congrArg List.length h
    simp only [List.length_take, List.length_nil] at e
    omega
  simp only [reportY, omitFirst, omitHistory, List.getElem?_map, List.length_cons,
      List.getElem?_range (show i < s.length + 1 by omega), List.take_succ_cons,
      List.zipIdx_cons, List.filterMap_cons, beq_iff_eq]
  simp only [Option.map_some, Option.bind_some, ↓reduceIte, Nat.reduceAdd]
  rw [keep_all _ 2 (by decide), if_neg hn]
  rfl

/-- At visits 13+4j+r with zero-based bit j, r in {0,1,2}, only the
first room was omitted from the underlying appraisal (no clock shift). -/
theorem omission_identity (bs : List Bool) (j : ℕ) (hj : j < bs.length)
    (r : ℕ) (hr : r ≤ 2) :
    (reportY (omitFirst (walk bs)) (12 + 4*j + r)).map (fun y => 2 * (y - 1)) =
    some (if bs[j] then 1 else 0) := by
  have lim : 12 + 4*j + r ≤ (opening ++ remaining 4 bs).length := by
    simp only [List.length_append, opening_length, remaining, street_length]
    omega
  rw [walk_eq, read_height (by omega) lim, Option.map_some]
  have h := read_block ready_opening hj r hr
  rw [show opening.length + 4*j + r + 1 = 12 + 4*j + r by rw [opening_length]; omega] at h
  exact congrArg some h

/-- The decoder has no access to the walk or even the message length. -/
def decode (reports : List (Option Disk)) : List Bool :=
  (List.range ((reports.length - 22) / 4)).map fun j =>
    ((reportY reports (12 + 4*j)).map (fun y => decide (5/4 < y))).getD false

theorem decode_omit (bs : List Bool) : decode (omitFirst (walk bs)) = bs := by
  have len : ((omitFirst (walk bs)).length - 22) / 4 = bs.length := by
    simp [omitFirst, omitHistory, length]
  unfold decode
  rw [len]
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map, List.getElem_range]
  have h := omission_identity bs i hj 0 (by decide)
  rw [Nat.add_zero] at h
  cases hy : reportY (omitFirst (walk bs)) (12 + 4*i) with
  | none => simp [hy] at h
  | some y =>
    simp only [hy, Option.map_some, Option.some.injEq] at h
    cases he : bs[i] <;> simp [he] at h ⊢ <;> linarith

theorem omit_injective : Function.Injective (fun bs => omitFirst (walk bs)) :=
  Function.LeftInverse.injective (g := decode) decode_omit

theorem walk_injective : Function.Injective walk :=
  fun _ _ h => omit_injective (congrArg omitFirst h)

end
end Doors.Cantor
