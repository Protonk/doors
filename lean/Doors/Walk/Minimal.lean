import Doors.Walk.Word

/-!
Minimality of the eleven-room discrepancy. The two horizontal neighbors of
the entrance are the only candidates. At the first one the walker must step
*away* from the entrance. That puts the second one three columns away, with
a vertical step due next and a vertical arrival required.
-/

namespace Doors

/-- One unit of credit when the next move is horizontal. -/
private def credit (p : Grid) : ℤ := if outgoing false p then 1 else 0

/-- A step can increase either signed potential ±2x + credit by at most one. -/
private theorem credit_step {p q : Grid} (e : Edge p q (outgoing false p)) :
    2*(q.1-p.1) + credit q ≤ credit p + 1 ∧
    2*(p.1-q.1) + credit q ≤ credit p + 1 := by
  unfold credit
  rw [e.opposite false]
  cases h : outgoing false p <;> simp [h,Edge] at * <;> omega

private theorem reach {p q : Grid} {before after : List Grid}
    (h : Oriented false p (before ++ q :: after)) :
    2*(q.1-p.1) + credit q ≤ credit p + before.length + 1 ∧
    2*(p.1-q.1) + credit q ≤ credit p + before.length + 1 ∧
    Oriented false q after := by
  induction before generalizing p with
  | nil =>
    obtain ⟨a,b⟩ := credit_step h.1
    exact ⟨by simpa using a,by simpa using b,h.2⟩
  | cons r rs ih =>
    obtain ⟨a,b⟩ := credit_step h.1
    obtain ⟨c,d,hq⟩ := ih h.2
    simp only [List.length_cons]
    exact ⟨by omega,by omega,hq⟩

private theorem both_sides_length {a b exit : Grid} {u mid v : List Grid}
    (h : Legal (u ++ a :: (mid ++ b :: v)) exit)
    (sides : a = (-1,-1) ∧ b = (1,-1) ∨ a = (1,-1) ∧ b = (-1,-1)) :
    11 ≤ (u ++ a :: (mid ++ b :: v)).length := by
  have o : Oriented false (0,-1) ((u ++ a :: (mid ++ b :: v)) ++ [exit]) :=
    Along.oriented (legal_iff.mp h).2.2
  rw [List.append_assoc,List.cons_append,List.append_assoc,List.cons_append] at o
  obtain ⟨fwd,bwd,tail⟩ := reach o
  have coords : (a.1 = -1 ∧ b.1 = 1 ∨ a.1 = 1 ∧ b.1 = -1) ∧
      a.2 = -1 ∧ outgoing false a = true ∧ credit a = 1 ∧ credit b = 1 := by
    rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  obtain ⟨xs,ay,ax,ca,cb⟩ := coords
  have first : 3 ≤ u.length+1 := by
    rw [show credit (0,-1) = 0 from rfl] at fwd bwd
    dsimp only at fwd bwd
    omega
  cases mid with
  | nil =>
    have he := tail.1
    simp only [ax,Edge,if_true] at he
    omega
  | cons r rs =>
    have ne : r ≠ (0,-1) := by
      intro eq
      apply (List.nodup_cons.mp h.2.1).1
      simp [eq]
    have hx : r.1 ≠ 0 := by
      have he := tail.1
      simp only [ax,Edge,if_true] at he
      intro hx
      exact ne (Prod.ext hx (he.1.symm.trans ay))
    have cr : credit r = 0 := by
      simp only [credit,tail.1.opposite false,ax]
      rfl
    have he := tail.1
    simp only [ax,Edge,if_true] at he
    obtain ⟨f,b',_⟩ := reach tail.2
    have rest : 7 ≤ rs.length+1 := by omega
    simp only [List.length_append,List.length_cons]
    omega

private theorem entrance_candidates {rs : List Grid} (nd : rs.Nodup)
    (h : 2 ≤ gateContacts false (0,-1) rs) :
    (-1,-1) ∈ rs ∧ (1,-1) ∈ rs := by
  let hits := rs.filter (active false (0,-1))
  have two : 2 ≤ hits.length := by rwa [gateContacts,List.countP_eq_length_filter] at h
  have distinct : hits.Nodup := nd.filter _
  have both : ∀ q, ¬ hits ⊆ [q] := by
    intro q hs
    have le := distinct.length_le_of_subset hs
    simp only [List.length_cons,List.length_nil] at le
    omega
  have only : ∀ r ∈ hits, r = (-1,-1) ∨ r = (1,-1) := by
    rintro ⟨x,y⟩ hr
    have e := (List.mem_filter.mp hr).2
    rw [← active_swap false] at e
    simp only [active,decide_eq_true_eq] at e
    change Edge (0,-1) (x,y) true at e
    simp only [Edge,if_true] at e
    simp only [Prod.mk.injEq]
    omega
  constructor
  · by_contra hn
    apply both (1,-1)
    intro r hr
    exact List.mem_singleton.mpr ((only r hr).resolve_left
      (fun eq => hn (eq ▸ (List.mem_filter.mp hr).1)))
  · by_contra hn
    apply both (-1,-1)
    intro r hr
    exact List.mem_singleton.mpr ((only r hr).resolve_right
      (fun eq => hn (eq ▸ (List.mem_filter.mp hr).1)))

/-- The entrance cannot contribute twice before room eleven. -/
theorem entrance_minimum {rs : List Grid} {exit : Grid} (h : Legal rs exit)
    (two : 2 ≤ gateContacts false (0,-1) rs) : 11 ≤ rs.length := by
  have nd := (List.nodup_append.mp (List.nodup_cons.mp h.2.1).2).1
  obtain ⟨hl,hr⟩ := entrance_candidates nd two
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hl
  rcases List.mem_append.mp hr with hu|hv
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hu
    rw [List.append_assoc,List.cons_append] at h ⊢
    exact both_sides_length h (Or.inr ⟨rfl,rfl⟩)
  · rcases List.mem_cons.mp hv with he|he
    · contradiction
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp he
    exact both_sides_length h (Or.inl ⟨rfl,rfl⟩)

private theorem forward_minimum {w : List Turn} (h : Valid w)
    (gap : compulsionCount (reversed w) + 2 ≤ compulsionCount w) : 11 ≤ w.length := by
  rw [← wordRooms_length w]
  apply entrance_minimum h.legal
  have hr : compulsionCount (reversed w) = compulsions (wordExit w) (wordRooms w).reverse := by
    unfold compulsionCount compulsions
    rw [decisions_reversed]
  obtain ⟨hf,hb,_,_⟩ := compulsion_conservation h.legal
  rw [hr,hb,compulsionCount,hf] at gap
  omega

/-- Together with `compulsion_sharp`, this gives the exact minimum length
at which two directions can differ by two compulsory turns. -/
theorem compulsion_minimal {w : List Turn} (h : Valid w)
    (gap : |(compulsionCount w : ℤ) - compulsionCount (reversed w)| = 2) :
    11 ≤ w.length := by
  rcases (abs_eq (by decide : (0:ℤ) ≤ 2)).mp gap with e|e
  · exact forward_minimum h (by omega)
  · rw [← reversed_length w]
    apply forward_minimum h.reversed
    rw [reversed_reversed]
    omega

end Doors
