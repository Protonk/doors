import Doors.Walk.Basic

/-! The two caps, with two overlapping rooms treated as part of the street.
The coordinate t counts the rightmost column of the current join. -/
namespace Doors.Cantor

def lead : List Grid :=
  [(0,0),(1,0),(1,1),(0,1),(0,2),(1,2),(1,3),(2,3),(2,2),(3,2)]

def joinPair (t : ℤ) : List Grid := [(t - 1, 1), (t, 1)]

def height (b : Bool) : ℤ := if b then 2 else 0

def block (t : ℤ) (b : Bool) : List Grid :=
  (t, height b) :: (t + 1, height b) :: joinPair (t + 2)

def street (t : ℤ) : List Bool → List Grid
  | [] => []
  | b :: bs => block t b ++ street (t + 2) bs

def finish (m : ℤ) : List Grid :=
  [(m,2),(m+1,2),(m+1,3),(m+2,3),(m+2,2),(m+3,2),
   (m+3,1),(m+2,1),(m+2,0),(m+3,0)]

def endCol (t : ℤ) (bs : List Bool) : ℤ := t + 2 * bs.length

def walk (bs : List Bool) : List Grid :=
  lead ++ joinPair 4 ++ street 4 bs ++ finish (endCol 4 bs)

def gate (bs : List Bool) : Grid := (endCol 4 bs + 3, -1)

@[simp] theorem endCol_nil (t : ℤ) : endCol t [] = t := by simp [endCol]

@[simp] theorem endCol_cons (t : ℤ) (b : Bool) (bs : List Bool) :
    endCol t (b :: bs) = endCol (t + 2) bs := by
  simp [endCol]; omega

@[simp] theorem street_length (t : ℤ) (bs : List Bool) :
    (street t bs).length = 4 * bs.length := by
  induction bs generalizing t with
  | nil => simp [street]
  | cons b bs ih =>
    simp [street, ih, block, joinPair]
    omega

theorem length (bs : List Bool) : (walk bs).length = 4 * bs.length + 22 := by
  simp [walk, lead, joinPair, finish]

theorem street_append (t : ℤ) (as bs : List Bool) :
    street t (as ++ bs) = street t as ++ street (endCol t as) bs := by
  induction as generalizing t with
  | nil => simp [street]
  | cons a as ih => simp [street, ih]

def mirror (X : ℤ) (p : Grid) : Grid := (X - p.1, p.2)

theorem street_reverse (t u X : ℤ) (bs : List Bool) (h : X + 1 = endCol t bs + u) :
    ((joinPair t ++ street t bs).reverse.map (mirror X)) =
    joinPair u ++ street u bs.reverse := by
  induction bs generalizing t u with
  | nil =>
    simp [endCol] at h
    simp [joinPair, street, mirror]
    omega
  | cons b bs ih =>
    have h' : X + 1 = endCol (t + 2) bs + u := by simpa using h
    have cut : joinPair t ++ street t (b :: bs) =
        (joinPair t ++ [(t,height b),(t+1,height b)]) ++ (joinPair (t+2) ++ street (t+2) bs) := by
      simp [street, block]
    have hs : endCol u bs.reverse = X - t - 1 := by
      simp [endCol] at h' ⊢
      omega
    rw [cut, List.reverse_append, List.map_append, ih _ _ h', List.reverse_cons,
        street_append, hs, List.append_assoc]
    simp [street, block, joinPair, mirror]
    omega

/-- Reversing the entire drawing and reflecting it gives the reversed message. -/
theorem reverse_walk (bs : List Bool) :
    (walk bs).reverse.map (mirror (endCol 4 bs + 3)) = walk bs.reverse := by
  let X := endCol 4 bs + 3
  have first : (finish (endCol 4 bs)).reverse.map (mirror X) = lead := by
    simp [finish, X, lead, mirror]
    omega
  have last : lead.reverse.map (mirror X) = finish (endCol 4 bs.reverse) := by
    simp [lead, mirror, X, endCol, finish]
    omega
  unfold walk
  rw [List.append_assoc lead, List.reverse_append, List.map_append, first, List.reverse_append,
    List.map_append, last, street_reverse 4 4 _ _ (by omega)]
  simp [List.append_assoc]

/- The first two cells of each block leave the line y=1. This invariant
also includes the exit in the collision check. -/
def continuation (t : ℤ) (bs : List Bool) : List Grid :=
  street t bs ++ (finish (endCol t bs) ++ [(endCol t bs + 3, -1)])

theorem continuation_cons (t : ℤ) (b : Bool) (bs : List Bool) :
    continuation t (b :: bs) = block t b ++ continuation (t+2) bs := by
  simp [continuation, street]

private theorem frontier (t : ℤ) (bs : List Bool) :
    (continuation t bs).Nodup ∧
    ∀ p ∈ continuation t bs, t ≤ p.1 ∧ (p.1 = t → p.2 ≠ 1) := by
  induction bs generalizing t with
  | nil =>
    constructor
    · simp [continuation, street, finish]; omega
    · rintro ⟨x,y⟩ h
      simp [continuation, street, finish] at h
      dsimp
      omega
  | cons b bs ih =>
    obtain ⟨hd, hb⟩ := ih (t+2)
    rw [continuation_cons]
    constructor
    · have disj (p : Grid) (hp : p ∈ block t b) : p ∉ continuation (t+2) bs := by
        rcases p with ⟨x,y⟩
        intro hh
        have := hb _ hh
        simp [block, joinPair] at hp
        dsimp at this
        omega
      refine List.nodup_append.mpr ⟨?_, hd, ?_⟩
      · cases b <;> simp [block, joinPair, height] <;> omega
      · rintro p hp q hq rfl
        exact disj _ hp hq
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · rcases p with ⟨x,y⟩
        simp [block, joinPair, height] at h
        dsimp
        split at h <;> omega
      · have := hb p h
        omega

open Turn

def follow : List Bool → List Turn
  | [] => [L,R,L,R,R,L,R,R,L,L,R]
  | b :: bs => (if b then [L,R,R,L] else [R,L,L,R]) ++ follow bs

def word (bs : List Bool) : List Turn := [R,L,L,R,R,L,R,R,L,R,L] ++ follow bs

theorem trace_follow (t : ℤ) (bs : List Bool) :
    trace (t-1,1) (t,1) (follow bs) = (t,1) :: continuation t bs := by
  induction bs generalizing t with
  | nil =>
    simp [trace, follow, step, continuation, street, finish]
    omega
  | cons b bs ih =>
    rw [continuation_cons, block, joinPair]
    have h := ih (t+2)
    cases b <;> simp [follow, height, trace, step]
    all_goals
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [← h]
      congr 2 <;> omega

theorem trace_word (bs : List Bool) :
    trace (0,-1) (0,0) (word bs) = walk bs ++ [gate bs] := by
  change _ = lead ++ joinPair 4 ++ street 4 bs ++ finish (endCol 4 bs) ++ [gate bs]
  rw [List.append_assoc, List.append_assoc]
  change _ = lead ++ joinPair 4 ++ continuation 4 bs
  change lead ++ [(3,1)] ++ trace (4-1,1) (4,1) (follow bs) = _
  rw [trace_follow]
  rfl

theorem legal (bs : List Bool) : Legal (walk bs) (gate bs) := by
  refine ⟨?_, ?_, word bs, trace_word bs⟩
  · intro h
    have := length bs
    rw [h, List.length_nil] at this
    omega
  · obtain ⟨hd, hb⟩ := frontier 4 bs
    unfold walk
    rw [List.append_assoc, List.append_assoc, ← List.cons_append]
    change (((0,-1) :: (lead ++ joinPair 4)) ++ continuation 4 bs).Nodup
    refine List.nodup_append.mpr ⟨by decide, hd, ?_⟩
    rintro ⟨x,y⟩ hx q hq rfl
    have := hb _ hq
    simp [lead, joinPair] at hx
    dsimp at this
    omega

end Doors.Cantor
