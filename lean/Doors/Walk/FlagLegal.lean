import Doors.Walk.Flag

/-!
Injectivity of the path, including both gates. Blocks and bridges do
share columns. The two extra height bounds on the first three columns
of a block are the separation needed there. No disk facts are used.
-/

namespace Doors

theorem flagBlock_mem_bounds {h : ℤ} {b : Bool} {r : Grid}
    (hr : r ∈ flagBlock h b) :
    h-4 ≤ r.1 ∧ r.1 ≤ h-1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 6 ∧
    (r.1 ≤ h-3 → r.2 ≤ 4) ∧ (r.1 ≤ h-2 → r.2 ≤ 5) := by
  simp only [flagBlock, List.mem_cons,List.not_mem_nil,or_false] at hr
  have ha : 0 ≤ (if b then 0 else 2 : ℤ) ∧ (if b then 0 else 2 : ℤ) ≤ 2 := by
    cases b <;> decide
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp only <;> omega

theorem flagBridge_mem_bounds {h : ℤ} {r : Grid} (hr : r ∈ flagBridge h) :
    h ≤ r.1 ∧ r.1 ≤ h+6 ∧ 1 ≤ r.2 ∧ r.2 ≤ 7 ∧
    (h+4 ≤ r.1 → 5 ≤ r.2) ∧ (h+5 ≤ r.1 → 6 ≤ r.2) ∧
    (r.2 = 7 → h+5 ≤ r.1) := by
  simp only [flagBridge, List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp only <;> omega

theorem flagBody_mem_bounds {h : ℤ} {bs : List Bool} {r : Grid}
    (hr : r ∈ flagBody h bs) :
    h-4 ≤ r.1 ∧ r.1 ≤ h+8*((bs.length:ℤ)-1)-1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 7 ∧
    (r.1 ≤ h-3 → r.2 ≤ 4) ∧ (r.1 ≤ h-2 → r.2 ≤ 5) ∧
    (r.2 = 7 → r.1 < h+8*((bs.length:ℤ)-1)-1) := by
  induction bs generalizing h with
  | nil => simp [flagBody] at hr
  | cons b bs ih =>
    cases bs with
    | nil =>
      rw [flagBody] at hr
      have := flagBlock_mem_bounds hr
      simp only [List.length_cons, List.length_nil]
      omega
    | cons c cs =>
      rw [flagBody] at hr
      simp only [List.length_cons]
      rcases List.mem_append.mp hr with hs|hs
      · rcases List.mem_append.mp hs with hx|hx
        · have := flagBlock_mem_bounds hx
          omega
        · have := flagBridge_mem_bounds hx
          omega
      · have := ih hs
        simp only [List.length_cons] at this
        omega

theorem flagApproach_mem_bounds {r : Grid} (hr : r ∈ flagApproach) :
    -1 ≤ r.1 ∧ r.1 ≤ 12 ∧ 0 ≤ r.2 ∧ r.2 ≤ 7 ∧
    (10 ≤ r.1 → 5 ≤ r.2) ∧ (11 ≤ r.1 → 6 ≤ r.2) ∧
    (r.2 = 7 → 11 ≤ r.1) := by
  simp only [flagApproach,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem block_nodup (h : ℤ) (b : Bool) : (flagBlock h b).Nodup := by
  cases b <;> simp [flagBlock]

private theorem bridge_nodup (h : ℤ) : (flagBridge h).Nodup := by
  simp [flagBridge]
  omega

private theorem body_nodup (h : ℤ) (bs : List Bool) : (flagBody h bs).Nodup := by
  induction bs generalizing h with
  | nil => simp [flagBody]
  | cons b bs ih =>
    cases bs with
    | nil => exact block_nodup h b
    | cons c cs =>
      rw [flagBody, List.nodup_append]
      refine ⟨?_, ih _, ?_⟩
      · refine List.nodup_append.mpr ⟨block_nodup h b, bridge_nodup h, ?_⟩
        rintro r hr _ hs rfl
        have := flagBlock_mem_bounds hr
        have := flagBridge_mem_bounds hs
        omega
      · rintro r hr _ hs rfl
        have := flagBody_mem_bounds hs
        rcases List.mem_append.mp hr with hx|hx
        · have := flagBlock_mem_bounds hx
          omega
        · have := flagBridge_mem_bounds hx
          omega

private theorem west_nodup (n : ℕ) : (flagWest n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [flagWest, List.nodup_append]
    refine ⟨?_,ih,?_⟩
    · simp; omega
    · rintro r hr _ hs rfl
      have hb := flagWest_mem_bounds hs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> dsimp only at hb <;> omega

private theorem return_nodup (n : ℕ) : (flagReturn n).Nodup := by
  rw [flagReturn, List.nodup_append]
  refine ⟨?_,west_nodup _,?_⟩
  · simp; omega
  · rintro r hr _ hs rfl
    have hb := flagWest_mem_bounds hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> dsimp only at hb <;> omega

theorem flagWalk_nodup {bs : List Bool} (h : bs ≠ []) :
    ((0,-1) :: flagWalk bs).Nodup := by
  have hpos := List.length_pos_of_ne_nil h
  rw [flagWalk, ← List.cons_append, ← List.cons_append, List.nodup_append]
  refine ⟨?_,return_nodup _,?_⟩
  · refine List.nodup_append.mpr ⟨by decide, body_nodup 14 bs, ?_⟩
    rintro r hr _ hs rfl
    have hb := flagBody_mem_bounds hs
    rcases List.mem_cons.mp hr with rfl|ha
    · simp only at hb
      omega
    · have := flagApproach_mem_bounds ha
      omega
  · rintro r hr _ hs rfl
    have hb : r.1 ≤ 6 + 8*(bs.length:ℤ)-1 ∧
        (0 ≤ r.2 ∨ r = (0,-1)) := by
      rcases List.mem_append.mp hr with hh|hh
      · rcases List.mem_cons.mp hh with rfl|ha
        · exact ⟨by dsimp; omega, Or.inr rfl⟩
        · have := flagApproach_mem_bounds ha
          omega
      · have := flagBody_mem_bounds hh
        omega
    rw [flagReturn] at hs
    rcases List.mem_append.mp hs with hh|hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl|rfl|rfl|rfl <;> dsimp only at hb <;> omega
    · have hw := flagWest_mem_bounds hh
      rcases hb.2 with hy|rfl
      · omega
      · dsimp only at hw
        omega

theorem flagWalk_mem_bounds {bs : List Bool} {r : Grid} (hr : r ∈ flagWalk bs) :
    -2 ≤ r.2 ∧ r.2 ≤ 7 := by
  rcases List.mem_append.mp hr with hs|hs
  · rcases List.mem_append.mp hs with hh|hh
    · have := flagApproach_mem_bounds hh
      omega
    · have := flagBody_mem_bounds hh
      omega
  · have := flagReturn_mem_bounds hs
    omega

theorem flagWalk_legal {bs : List Bool} (h : bs ≠ []) :
    Legal (flagWalk bs) (1,-3) := by
  refine ⟨List.ne_nil_of_length_pos (by rw [flagWalk_length h]; omega),
          ?_, flagWord bs, trace_flagWord h⟩
  rw [← List.cons_append, List.nodup_append]
  refine ⟨flagWalk_nodup h,by simp,?_⟩
  rintro r hr _ hx rfl
  obtain rfl := List.mem_singleton.mp hx
  rcases List.mem_cons.mp hr with he|he
  · contradiction
  · have := flagWalk_mem_bounds he
    dsimp only at this
    omega

end Doors
