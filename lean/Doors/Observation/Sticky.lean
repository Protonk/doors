import Doors.Observation.Recovery

namespace Doors

theorem geometric_take (s : List Grid) (n : ℕ) :
    (geometricFlags s).take n = geometricFlags (s.take n) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  have lt : i < n := by simp at hi; omega
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi, ← List.getElem?_eq_getElem hj,
    List.getElem?_take_of_lt lt,geometric_at,geometric_at,List.take_take,
    min_eq_left lt, List.getElem?_take_of_lt lt]

private def opening : List Grid := [(0,0),(-1,0),(-1,1),(0,1),(0,2),(1,2)]

private theorem opening_disks :
    diskHistory opening = [⟨0,0,1/2⟩,⟨-1/2,0,5/4⟩,⟨-1/2,1/2,2⟩,
        ⟨-1/2,1/2,2⟩,⟨-1/2,1,13/4⟩,⟨0,1,9/2⟩] := by
  change [minimumDisk (opening.take 1), minimumDisk (opening.take 2),
    minimumDisk (opening.take 3), minimumDisk (opening.take 4),
    minimumDisk (opening.take 5), minimumDisk (opening.take 6)] = _
  simp only [List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply minimumDisk_eq
    simp only [opening,List.take_succ_cons,List.take_zero]
  · apply diameter_minimum (p := (0,0)) (q := (0,0)) _ (by decide) (by decide)
      (-1/2,-1/2) (1/2,1/2) <;> norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · apply diameter_minimum (p := (-1,0)) (q := (0,0)) _ (by decide) (by decide)
      (-3/2,-1/2) (1/2,1/2) <;> norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · apply diameter_minimum (p := (-1,1)) (q := (0,0)) _ (by decide) (by decide)
      (-3/2,3/2) (1/2,-1/2) <;> norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · apply diameter_minimum (p := (-1,1)) (q := (0,0)) _ (by decide) (by decide)
      (-3/2,3/2) (1/2,-1/2) <;> norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · apply diameter_minimum (p := (-1,0)) (q := (0,2)) _ (by decide) (by decide)
      (-3/2,-1/2) (1/2,5/2) <;> norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · apply diameter_minimum (p := (-1,0)) (q := (1,2)) _ (by decide) (by decide)
      (-3/2,-1/2) (3/2,5/2) <;> norm_num [Covers,far,InRoom,sqDist,Disk.center]

private theorem no_half (x : ℤ) : (-1:ℝ)/2 ≠ x := by
  intro h
  have hi : -1 = 2*x := by exact_mod_cast (show (-1:ℝ) = 2*x by linarith)
  omega

private theorem opening_flags :
    geometricFlags opening = [false,false,false,false,false,true] := by
  rw [geometricFlags,opening_disks]
  simp only [opening,List.zipWith_cons_cons,List.zipWith_nil_left,List.cons.injEq,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Bool.eq_false_iff,ne_eq,eligibleRim_iff]
    rintro ⟨⟨x,y,m,hm,_,_,hr⟩,_⟩
    dsimp only at hr
    have : (0:ℝ) < m := by positivity
    linarith
  all_goals first
    | (rw [Bool.eq_false_iff,ne_eq,eligibleRim_iff]
       rintro ⟨⟨x,_,_,_,h,_,_⟩,_⟩
       exact no_half x h)
    | (rw [eligibleRim_iff]
       exact ⟨⟨0,1,4,by decide,by norm_num,by norm_num,by norm_num⟩,by norm_num [Rim,far]⟩)

theorem first_six (bs : List Bool) (k : ℕ) :
    (geometricFlags (flagPadded bs k)).take 6 =
      [false,false,false,false,false,true] := by
  rw [geometric_take]
  exact opening_flags

theorem sticky_eq {xs ys : List Bool} (len : xs.length = ys.length)
    (prefix_eq : xs.take 6 = ys.take 6) (fire : xs[5]? = some true) :
    stickyHistory xs = stickyHistory ys := by
  rw [stickyHistory,stickyHistory,← len]
  apply List.map_congr_left
  intro i _
  by_cases h : i+1 ≤ 6
  · have eq := congrArg (List.take (i+1)) prefix_eq
    rw [List.take_take,List.take_take,min_eq_left h] at eq
    rw [eq]
  · have hf : ys[5]? = some true := by
      rw [← List.getElem?_take_of_lt (show 5 < 6 by decide),←prefix_eq,
        List.getElem?_take_of_lt (by decide),fire]
    have h₁ : true ∈ xs.take (i+1) := List.mem_iff_getElem?.mpr
      ⟨5, (List.getElem?_take_of_lt (by omega)).trans fire⟩
    have h₂ : true ∈ ys.take (i+1) := List.mem_iff_getElem?.mpr
      ⟨5, (List.getElem?_take_of_lt (by omega)).trans hf⟩
    simp [h₁,h₂]

end Doors
