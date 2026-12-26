import Doors.Walk.Reversal
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int

/-!
The walker sees just the past. The analyst can instead count directed
adjacencies in the completed drawing. The checkerboard supplies the
outgoing axis of each room, with that convention flipped on return.
-/

namespace Doors

inductive Decision where
  | choice | compulsion | failure
deriving DecidableEq, Repr

/-- `past` includes the reserved gate and the previous room `a`.
The current room `b` cannot be its own neighbor. -/
def classify (a b : Grid) (past : List Grid) : Decision :=
  if step a b .L ∈ past then
    if step a b .R ∈ past then .failure else .compulsion
  else
    if step a b .R ∈ past then .compulsion else .choice

def decisionsAux (a : Grid) (past : List Grid) : List Grid → List Decision
  | [] => []
  | b :: rooms => classify a b past :: decisionsAux b (past ++ [b]) rooms

/-- Each decision is made at a room, including the last one. -/
def decisions (gate : Grid) (rooms : List Grid) : List Decision :=
  decisionsAux gate [gate] rooms

def compulsions (gate : Grid) (rooms : List Grid) : ℕ :=
  (decisions gate rooms).count .compulsion

/-- Horizontal iff the grid color agrees with that of the origin on
the outward journey. In the same physical frame, the reverse walker
uses the other axis at every room. -/
def outgoing (back : Bool) (r : Grid) : Bool :=
  if (r.1+r.2)%2 = 0 then !back else back

theorem Edge.opposite {a b : Grid} {hor : Bool} (h : Edge a b hor) (back : Bool) :
    outgoing back b = !outgoing back a := by
  cases hor <;> simp [Edge] at h <;>
    unfold outgoing <;> split_ifs <;> simp <;> omega

theorem Edge.swap_axis {a b : Grid} {hor : Bool} (h : Edge a b hor) (back : Bool) :
    outgoing (!back) b = outgoing back a := by
  rw [h.opposite]
  unfold outgoing
  split <;> simp

/-- Contact of an earlier site `a` with a later room `b`. Such an edge
cannot be the incoming passage, which lies on the perpendicular axis. -/
def active (back : Bool) (a b : Grid) : Bool := decide (Edge b a (outgoing back b))

theorem active_swap (back : Bool) (a b : Grid) :
    active (!back) b a = active back a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [active,decide_eq_true_eq]
  constructor
  · intro h
    rw [← h.symm.swap_axis back]
    exact h.symm
  · intro h
    rw [h.swap_axis back]
    exact h.symm

/-- Count each active pair of rooms once, in chronological order. -/
def interiorContacts (back : Bool) : List Grid → ℕ
  | [] => 0
  | a :: rs => rs.countP (active back a) + interiorContacts back rs

def gateContacts (back : Bool) (gate : Grid) (rooms : List Grid) : ℕ :=
  rooms.countP (active back gate)

private theorem interior_snoc (back : Bool) (rs : List Grid) (b : Grid) :
    interiorContacts back (rs ++ [b]) =
      interiorContacts back rs + rs.countP (fun a => active back a b) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.cons_append,interiorContacts,ih,List.countP_append,
      List.countP_cons,List.countP_nil]
    omega

/-- A directed contact contributes to the opposite endpoint after reversal. -/
theorem interior_reverse (back : Bool) (rs : List Grid) :
    interiorContacts (!back) rs.reverse = interiorContacts back rs := by
  induction rs with
  | nil => rfl
  | cons b rs ih =>
    rw [List.reverse_cons, interior_snoc, ih, List.countP_reverse, interiorContacts]
    simp only [active_swap,Nat.add_comm]

theorem gateContacts_le_two (back : Bool) (gate : Grid) {rs : List Grid}
    (h : rs.Nodup) : gateContacts back gate rs ≤ 2 := by
  let ns : List Grid := if outgoing (!back) gate then
    [(gate.1+1,gate.2),(gate.1-1,gate.2)] else
    [(gate.1,gate.2+1),(gate.1,gate.2-1)]
  have hn : ns.length = 2 := by unfold ns; split <;> rfl
  rw [gateContacts,List.countP_eq_length_filter,← hn]
  apply (h.filter _).length_le_of_subset
  rintro ⟨x,y⟩ hr
  have ha := (List.mem_filter.mp hr).2
  rw [← active_swap back] at ha
  simp only [active,decide_eq_true_eq,Edge] at ha
  unfold ns
  split <;> simp_all <;> omega

/-- The checkerboard orientation applies to every edge, including gates. -/
def Oriented (back : Bool) (a : Grid) : List Grid → Prop
  | [] => True
  | b :: rs => Edge a b (outgoing back a) ∧ Oriented back b rs

theorem Along.oriented {back : Bool} {a : Grid} {rs : List Grid}
    (h : Along a (outgoing back a) rs) : Oriented back a rs := by
  induction rs generalizing a with
  | nil => trivial
  | cons b rs ih =>
    obtain ⟨he,ht⟩ := h
    exact ⟨he,ih (by rwa [he.opposite])⟩

private theorem oriented_snoc {back : Bool} {a b c : Grid} {rs : List Grid}
    (h : Oriented back a (rs ++ [b])) (e : Edge b c (outgoing back b)) :
    Oriented back a (rs ++ [b,c]) := by
  induction rs generalizing a with
  | nil => exact ⟨h.1,e,trivial⟩
  | cons q rs ih => exact ⟨h.1,ih h.2⟩

theorem Oriented.reverse {back : Bool} {a g : Grid} {rs : List Grid}
    (h : Oriented back a (rs ++ [g])) : Oriented (!back) g (rs.reverse ++ [a]) := by
  induction rs generalizing a with
  | nil =>
    refine ⟨?_,trivial⟩
    rw [h.1.swap_axis]
    exact h.1.symm
  | cons b rs ih =>
    rw [List.reverse_cons,List.append_assoc]
    apply oriented_snoc (ih h.2)
    rw [h.1.swap_axis]
    exact h.1.symm


private theorem blocker_iff {a b : Grid} {back : Bool}
    (h : Edge a b (outgoing back a)) (q : Grid) :
    active back q b = true ↔ q = step a b .L ∨ q = step a b .R := by
  simp only [active,decide_eq_true_eq,h.opposite]
  constructor
  · intro hq
    obtain ⟨d,rfl⟩ := h.turn_exists hq
    cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl) <;> exact h.turn _

/-- Local agreement. At least one destination is available. Thus counting
earlier blockers gives exactly the indicator of compulsion. -/
private theorem count_blockers {a b : Grid} {back : Bool} {past : List Grid}
    (h : Edge a b (outgoing back a)) (nd : past.Nodup)
    (free : step a b .L ∉ past ∨ step a b .R ∉ past) :
    classify a b past ≠ .failure ∧
      past.countP (fun q => active back q b) =
        if classify a b past = .compulsion then 1 else 0 := by
  by_cases hL : step a b .L ∈ past
  · have hR := free.resolve_left (not_not.mpr hL)
    have e : past.countP (fun q => active back q b) = past.count (step a b .L) := by
      rw [List.count_eq_countP]
      refine List.countP_congr fun q hq => ?_
      simp only [blocker_iff h,beq_iff_eq]
      exact or_iff_left (fun eq => hR (eq ▸ hq))
    simp [e,List.count_eq_one_of_mem nd hL,classify,hL,hR]
  · have e : past.countP (fun q => active back q b) = past.count (step a b .R) := by
      rw [List.count_eq_countP]
      refine List.countP_congr fun q hq => ?_
      simp only [blocker_iff h,beq_iff_eq]
      exact or_iff_right (fun eq => hL (eq ▸ hq))
    by_cases hR : step a b .R ∈ past
    · simp [e,List.count_eq_one_of_mem nd hR,classify,hL,hR]
    · simp [e,List.count_eq_zero.mpr hR,classify,hL,hR]

/-- Active contacts that cross a cut between two lists of sites. -/
def crossing (back : Bool) (past : List Grid) : List Grid → ℕ
  | [] => 0
  | b :: rs => past.countP (fun q => active back q b) + crossing back past rs

theorem crossing_snoc (back : Bool) (past : List Grid) (b : Grid) (rs : List Grid) :
    crossing back (past ++ [b]) rs =
      crossing back past rs + rs.countP (active back b) := by
  induction rs with
  | nil => rfl
  | cons q rs ih =>
    rw [crossing,List.countP_append,List.countP_singleton,ih,crossing,List.countP_cons]
    omega

theorem crossing_singleton (back : Bool) (a : Grid) (rs : List Grid) :
    crossing back [a] rs = gateContacts back a rs := by
  simpa [gateContacts,show crossing back [] rs = 0 by
    induction rs with
    | nil => rfl
    | cons _ _ ih => simp [crossing,ih]] using crossing_snoc back [] a rs

/-- For any cut, count decisions yet to come using the past available at
that cut. `a` is the site immediately preceding the rooms under study. -/
theorem ledger_aux {a g : Grid} {back : Bool} {past rs : List Grid}
    (h : Oriented back a (rs ++ [g])) (nd : (past ++ (rs ++ [g])).Nodup) :
    .failure ∉ decisionsAux a past rs ∧
    (decisionsAux a past rs).count .compulsion =
      interiorContacts back rs + crossing back past rs := by
  induction rs generalizing past a with
  | nil => simp [decisionsAux,interiorContacts,crossing]
  | cons b rs ih =>
    have nd' : (past ++ [b] ++ (rs ++ [g])).Nodup := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using nd
    obtain ⟨nofail,counts⟩ := ih h.2 nd'
    obtain ⟨ndp,_,hd⟩ := List.nodup_append.mp nd
    have hx : ∃ c ∈ rs ++ [g], Edge b c (outgoing back b) := by
      cases rs with
      | nil => exact ⟨g,by simp,h.2.1⟩
      | cons c _ => exact ⟨c,by simp,h.2.1⟩
    obtain ⟨c,hc,he⟩ := hx
    rw [h.1.opposite back] at he
    obtain ⟨d,hdc⟩ := h.1.turn_exists he
    have free : step a b d ∉ past := by
      intro hp
      exact hd _ hp c (List.mem_cons_of_mem _ hc) hdc
    have free' : step a b .L ∉ past ∨ step a b .R ∉ past := by
      cases d
      · exact Or.inl free
      · exact Or.inr free
    obtain ⟨hn,ct⟩ := count_blockers h.1 ndp free'
    rw [decisionsAux,List.count_cons,counts,crossing_snoc,interiorContacts,crossing,ct]
    constructor
    · simp [nofail,Ne.symm hn]
    · simp only [beq_iff_eq]
      omega

theorem ledger {a g : Grid} {back : Bool} {rs : List Grid}
    (h : Oriented back a (rs ++ [g])) (nd : (a :: (rs ++ [g])).Nodup) :
    .failure ∉ decisions a rs ∧
    compulsions a rs = interiorContacts back rs + gateContacts back a rs := by
  have e := ledger_aux (past := [a]) h nd
  rwa [crossing_singleton] at e


/-- Both walkers pay for precisely the same number of interior contacts.
Only the initially reserved gate can add further compulsions. -/
theorem compulsion_conservation {rooms : List Grid} {exit : Grid}
    (h : Legal rooms exit) :
    let i := interiorContacts false rooms
    compulsions (0,-1) rooms = i + gateContacts false (0,-1) rooms ∧
    compulsions exit rooms.reverse = i + gateContacts true exit rooms ∧
    .failure ∉ decisions (0,-1) rooms ∧ .failure ∉ decisions exit rooms.reverse := by
  obtain ⟨_,nd,ha⟩ := legal_iff.mp h
  have hf : Oriented false (0,-1) (rooms ++ [exit]) := Along.oriented ha
  have nr : (exit :: (rooms.reverse ++ [(0,-1)])).Nodup := by
    simpa only [List.reverse_cons,List.reverse_append,List.reverse_nil,List.cons_append,
      List.nil_append] using List.nodup_reverse.mpr nd
  obtain ⟨nf,cf⟩ := ledger hf nd
  obtain ⟨nb,cb⟩ := ledger hf.reverse nr
  rw [interior_reverse,gateContacts,List.countP_reverse] at cb
  exact ⟨cf,cb,nf,nb⟩

theorem compulsion_bound {rooms : List Grid} {exit : Grid} (h : Legal rooms exit) :
    |(compulsions (0,-1) rooms : ℤ) - compulsions exit rooms.reverse| ≤ 2 := by
  have hn := (List.nodup_append.mp (List.nodup_cons.mp h.2.1).2).1
  obtain ⟨cf,cb,_,_⟩ := compulsion_conservation h
  rw [cf,cb]
  have := gateContacts_le_two false (0,-1) hn
  have := gateContacts_le_two true exit hn
  rw [abs_le]
  omega

end Doors
