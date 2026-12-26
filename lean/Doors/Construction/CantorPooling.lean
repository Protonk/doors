import Doors.Construction.CantorHistory
import Mathlib.Data.List.FinRange

/-! The reader receives just three groups of eight counters. Each index
names a detour, independently of the coordinates of any visited room. -/
namespace Doors.Cantor.Pooling

abbrev Cell := Fin 64
abbrev Bin := Fin 8
abbrev Counters := (Bin → ℕ) × (Bin → ℕ) × (Bin → ℕ)

def row (j : Cell) : Bin := ⟨j.val / 8, by omega⟩
def col (j : Cell) : Bin := ⟨j.val % 8, by omega⟩
def diag (j : Cell) : Bin := ⟨(j.val / 8 + j.val % 8) % 8, by omega⟩

theorem rc {a b : Cell} (hr : row a = row b) (hc : col a = col b) : a = b := by
  simp [row,col,Fin.ext_iff] at *
  omega

theorem rd {a b : Cell} (hr : row a = row b) (hd : diag a = diag b) : a = b := by
  simp [row,diag,Fin.ext_iff] at *
  omega

theorem cd {a b : Cell} (hc : col a = col b) (hd : diag a = diag b) : a = b := by
  simp [col,diag,Fin.ext_iff] at *
  omega

def counters (s : List Cell) : Counters :=
  (fun i => (s.map row).count i, fun i => (s.map col).count i, fun i => (s.map diag).count i)

def retained (t : Counters) (j : Cell) : Prop :=
  0 < t.1 (row j) ∧ 0 < t.2.1 (col j) ∧ 0 < t.2.2 (diag j)

instance (t : Counters) (j : Cell) : Decidable (retained t j) := by
  unfold retained
  infer_instance

def candidates (t : Counters) : List Cell :=
  (List.finRange 64).filter fun j => decide (retained t j)

theorem screen (s : List Cell) (h : s.length ≤ 2) (j : Cell) :
    j ∈ candidates (counters s) ↔ j ∈ s := by
  simp only [candidates, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    retained, counters, List.count_pos_iff]
  constructor
  · cases s with
    | nil => simp
    | cons a s =>
      cases s with
      | nil =>
        simp
        exact fun hr hc _ => rc hr hc
      | cons b s =>
        have hs : s = [] := by simpa using h
        subst s
        simp
        rintro (hr | hr) (hc | hc) (hd | hd)
        all_goals first | exact Or.inl (rc hr hc) | exact Or.inr (rc hr hc) |
          exact Or.inl (rd hr hd) | exact Or.inr (rd hr hd) |
          exact Or.inl (cd hc hd) | exact Or.inr (cd hc hd)
  · intro hj
    exact ⟨List.mem_map_of_mem hj,List.mem_map_of_mem hj,List.mem_map_of_mem hj⟩

theorem triple_collision :
    counters [1,10,16] = counters [2,8,17] := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  all_goals apply funext; decide

theorem triple_screen :
    candidates (counters [1,10,16]) = [1,2,8,9,10,16,17] := by decide

def active (bs : List Bool) : List Cell :=
  (List.finRange 64).filter fun j => bs[j.val]?.getD false

/-- This instrument accepts the omitted disk transcript, not the message. -/
noncomputable def measure (reports : List (Option Disk)) : Counters :=
  counters (active (decode reports))

theorem pooled_recovery (bs : List Bool) (len : bs.length = 64)
    (sparse : (active bs).length ≤ 2) (j : Cell) :
    j ∈ candidates (measure (omitFirst (walk bs))) ↔ bs[j.val]'(by omega) = true := by
  rw [measure, decode_omit, screen _ sparse]
  simp [active, List.getElem?_eq_getElem (show j.val < bs.length by omega)]

def signal (s : List Cell) : List Bool :=
  (List.finRange 64).map fun j => decide (j ∈ s)

theorem signal_length (s : List Cell) : (walk (signal s)).length = 278 := by
  simp [length, signal]

theorem pooled_collision :
    let a := walk (signal [1,10,16])
    let b := walk (signal [2,8,17])
    omitFirst a ≠ omitFirst b ∧ measure (omitFirst a) = measure (omitFirst b) := by
  simp only [measure, decode_omit]
  constructor
  · exact fun h => (by decide : signal [1,10,16] ≠ signal [2,8,17]) (omit_injective h)
  · rw [show active (signal [1,10,16]) = [1,10,16] by decide,
        show active (signal [2,8,17]) = [2,8,17] by decide]
    exact triple_collision

end Doors.Cantor.Pooling
