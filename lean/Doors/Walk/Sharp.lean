import Doors.Walk.Word

/-! Continuing the eleven-room witness. The exit travels up and right.
The original two entrance contacts remain and no exit contact is active. -/
namespace Doors

private def seed : List Grid :=
  [(0,0),(-1,0),(-1,-1),(-2,-1),(-2,-2),(-1,-2),
   (-1,-3),(0,-3),(0,-2),(1,-2),(1,-1)]

private def rise (i : ℕ) : Grid :=
  (2+((i/2:ℕ):ℤ), (((i+1)/2:ℕ):ℤ)-1)

private theorem seed_bounds {r : Grid} (hr : r ∈ seed) :
    r.1 ≤ 1 ∧ r.2 ≤ 0 ∧ (r.2 = 0 → r.1 ≤ 0) := by
  simp only [seed,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem rise_inj : Function.Injective rise := by
  intro i j hij
  simp only [rise,Prod.mk.injEq] at hij
  omega

private theorem along_rise (i k : ℕ) :
    Along (rise i) (decide (i%2 = 1)) ((List.range' (i+1) k).map rise) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    rw [List.range'_succ,List.map_cons,Along]
    refine ⟨?_,?_⟩
    · simp only [rise, Edge,decide_eq_true_eq]
      split <;> omega
    · rw [show (!decide (i%2 = 1)) = decide ((i+1)%2 = 1) by
        apply Bool.eq_iff_iff.mpr
        simp
        omega]
      exact ih (i+1)

private theorem rise_legal (k : ℕ) : Legal (seed ++ (List.range k).map rise) (rise k) := by
  rw [legal_iff, List.append_assoc,
    show (List.range k).map rise ++ [rise k] = (List.range (k+1)).map rise by
      simp [List.range_succ]]
  refine ⟨rfl,?_,?_⟩
  · rw [← List.cons_append,List.nodup_append]
    refine ⟨by decide,List.nodup_range.map rise_inj,?_⟩
    rintro r hr _ hs rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
    rcases List.mem_cons.mp hr with he|he
    · simp only [rise,Prod.mk.injEq] at he
      omega
    · have := seed_bounds he
      dsimp only [rise] at this
      omega
  · rw [List.range_eq_range',List.range'_succ,List.map_cons]
    have hh : Along (2,-1) false ((List.range' 1 k).map rise) := along_rise 0 k
    rw [show rise 0 = (2,-1) from rfl]
    simp [seed,Along,Edge,hh]

private theorem rise_front (k : ℕ) :
    gateContacts false (0,-1) (seed ++ (List.range k).map rise) = 2 := by
  have h : seed.countP (active false (0,-1)) = 2 := by decide
  rw [gateContacts,List.countP_append,h]
  have h0 : ((List.range k).map rise).countP (active false (0,-1)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro q hq ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    rw [← active_swap false] at ha
    simp only [active, decide_eq_true_eq] at ha
    simp only [Edge, rise] at ha
    split at ha <;> omega
  rw [h0]

private theorem rise_back (k : ℕ) :
    gateContacts true (rise k) (seed ++ (List.range k).map rise) = 0 := by
  refine List.countP_eq_zero.mpr ?_
  intro r hr ha
  change active (!false) (rise k) r = true at ha
  rw [active_swap] at ha
  simp only [active, decide_eq_true_eq] at ha
  have hp : outgoing false (rise k) = decide (k%2=1) := by
    apply Bool.eq_iff_iff.mpr
    simp [outgoing,rise]
    omega
  rw [hp] at ha
  simp only [Edge, rise, decide_eq_true_eq] at ha
  rcases List.mem_append.mp hr with h | h
  · have := seed_bounds h
    split at ha <;> omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    simp only [rise] at ha
    split at ha <;> omega

/-- The directional bound is attained at every length starting at eleven. -/
theorem compulsion_sharp_all (n : ℕ) (hn : 11 ≤ n) :
    ∃ rooms exit, Legal rooms exit ∧ rooms.length = n ∧
      compulsions (0,-1) rooms = compulsions exit rooms.reverse + 2 := by
  let k := n - 11
  have h := rise_legal k
  refine ⟨_,_,h,?_,?_⟩
  · simp only [List.length_append,List.length_map,List.length_range,
      show seed.length = 11 from rfl]
    omega
  · obtain ⟨hf,hb,_,_⟩ := compulsion_conservation h
    rw [hf,hb,rise_front,rise_back,Nat.add_zero]

end Doors
