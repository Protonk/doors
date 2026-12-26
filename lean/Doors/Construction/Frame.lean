import Doors.Walk.Pad
import Doors.Geometry.Slack
import Doors.Observation.History

/-! Cut just before and just after the two variable rooms of a chosen bit.
The pieces outside this cut are literally independent of that bit. -/
namespace Doors.Flag

def column (j : ℕ) : ℤ := 14 + 8*j
def endColumn (n : ℕ) : ℤ := 7 + 8*n
def low (k : ℕ) : ℤ := if k = 0 then -2 else -4
def Band (k : ℕ) (s : List Grid) := ∀ p ∈ s, low k ≤ p.2 ∧ p.2 ≤ 7
def height (b : Bool) : ℤ := if b then 0 else 2
def patch (h : ℤ) (b : Bool) : List Grid := [(h-2,height b),(h-1,height b)]

def inside (h : ℤ) (p : Grid) : Prop :=
  -1 ≤ p.1 ∧ p.1 ≤ h-1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 7 ∧
  (p.2 = 7 → 0 ≤ p.1 ∧ p.1 ≤ h-2) ∧ (p.1 = -1 → p.2 ≤ 1)

structure Frame (j n k : ℕ) (l r : List Grid) : Prop where
  index : j < n
  len : l.length = 40 + 28*j
  left : (-1,0) ∈ l
  leftUp : (-1,1) ∈ l
  top : (column j - 1,6) ∈ l
  box : ∀ p ∈ l, inside (column j) p
  join : ∃ t, r = (column j - 1,1) :: (column j,1) :: t
  west : (2,-1) ∈ r
  east : (endColumn n,-1) ∈ r
  band : Band k r

private def before (h : ℤ) : List Bool → List Grid
  | [] => []
  | b :: bs => flagBlock h b ++ flagBridge h ++ before (h+8) bs

private def afterBit (h : ℤ) (bs : List Bool) : List Grid :=
  if bs = [] then [] else flagBridge h ++ flagBody (h+8) bs

private theorem cut (h : ℤ) (a : List Bool) (b : Bool) (c : List Bool) :
    flagBody h (a ++ b :: c) =
      before h a ++ flagBlock (h+8*a.length) b ++ afterBit (h+8*a.length) c := by
  induction a generalizing h with
  | nil => cases c <;> simp [flagBody,before,afterBit]
  | cons x xs ih =>
    have e : flagBody h (x :: (xs ++ b :: c)) =
        flagBlock h x ++ flagBridge h ++ flagBody (h+8) (xs ++ b :: c) := by
      cases xs <;> rfl
    rw [List.cons_append,e,ih,before,List.length_cons]
    rw [show h+8*((xs.length+1:ℕ):ℤ)=h+8+8*xs.length by omega]; simp [List.append_assoc]

private theorem before_bounds (a : List Bool) (u : ℤ) (hu : 14 ≤ u) :
    (before u a).length = 28*a.length ∧
    ∀ p ∈ before u a, inside (u+8*a.length) p := by
  induction a generalizing u with
  | nil => simp [before]
  | cons b bs ih =>
    obtain ⟨el,eb⟩ := ih (u+8) (by omega)
    rw [before]
    constructor
    · simp [el]; omega
    · intro p hp
      simp only [inside,List.length_cons]
      rcases List.mem_append.mp hp with hx|hx
      · rcases List.mem_append.mp hx with hh|hh
        · have := flagBlock_mem_bounds hh
          omega
        · have := flagBridge_mem_bounds hh
          omega
      · have := eb p hx
        unfold inside at this
        omega

private def lead (h : ℤ) := (flagBlock h false).take 11

private lemma split_block (h : ℤ) (b : Bool) :
    flagBlock h b = lead h ++ patch h b ++ [(h-1,1)] := by cases b <;> rfl

private lemma lead_box (h : ℤ) (hh : 14 ≤ h) :
    ∀ p ∈ lead h, inside h p := by
  intro p hp
  have := flagBlock_mem_bounds (List.mem_of_mem_take hp)
  unfold inside
  omega


theorem isolate (a c : List Bool) (k : ℕ) :
    ∃ l r, Frame a.length (a.length + c.length + 1) k l r ∧
      ∀ b, flagPadded (a ++ b :: c) k = l ++ patch (column a.length) b ++ r := by
  let h := column a.length
  let n := a.length + c.length + 1
  let l := flagApproach ++ before 14 a ++ lead h
  let r := (h-1,1) :: (afterBit h c ++ flagReturn n ++ flagPad k)
  have hh : 14 ≤ h := by unfold h column; omega
  have hl : (lead h).length = 11 := rfl
  have ⟨bl,bb⟩ := before_bounds a 14 le_rfl
  have cut' (b) : flagPadded (a ++ b :: c) k = l ++ patch h b ++ r := by
    unfold flagPadded flagWalk
    rw [cut, show (a ++ b :: c).length = n by simp [n,Nat.add_assoc], split_block]
    simp only [l,r,h,column,List.append_assoc,List.cons_append,List.nil_append]
  obtain ⟨west,east⟩ := flagReturn_witnesses n
  refine ⟨l,r,⟨by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,cut'⟩
  · simp [l,bl,hl]; omega
  · exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · exact List.mem_append_left _ (List.mem_append_left _ (by decide))
  · exact List.mem_append_right _ (List.Mem.head _)
  · intro p hp
    rcases List.mem_append.mp hp with hx|hx
    · rcases List.mem_append.mp hx with he|he
      · have := flagApproach_mem_bounds he
        have base : ∀ q ∈ flagApproach, q.1 = -1 → q.2 ≤ 1 := by decide
        have := base p he
        change inside h p
        unfold inside
        omega
      · exact bb p he
    · exact lead_box h hh p hx
  · change ∃ t, r = (h-1,1) :: (h,1) :: t
    dsimp only [r]
    cases c with
    | nil =>
      simp only [afterBit, if_true, List.nil_append]
      change ∃ t, (h-1,1) :: (flagReturn (a.length+1) ++ flagPad k) = (h-1,1) :: (h,1) :: t
      obtain ⟨t,e⟩ := flagReturn_cons (a.length+1)
      rw [e,show 6+8*((a.length+1:ℕ):ℤ) = h by unfold h column; omega]
      exact ⟨_,rfl⟩
    | cons y ys =>
      simp only [afterBit,List.cons_ne_nil,if_false]
      exact ⟨_,rfl⟩
  · simp [r,west]
  · change (endColumn n,-1) ∈ r
    simp [r,endColumn,east]
  · intro p hp
    have hp' : p ∈ flagPadded (a ++ false :: c) k := by
      rw [cut']; exact List.mem_append_right _ hp
    rcases List.mem_append.mp hp' with he|he
    · have := flagWalk_mem_bounds he
      unfold low
      split <;> omega
    · have := flagPad_mem_bounds he
      have hk : k ≠ 0 := by rintro rfl; simp [flagPad] at he
      rw [low,if_neg hk]
      omega

end Doors.Flag
