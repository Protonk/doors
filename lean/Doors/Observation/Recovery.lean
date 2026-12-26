import Doors.Construction.Histories

namespace Doors

/-- Each output coordinate uses just one Boolean in the input. All array
indices are zero based. The zero-based address 41 is visit 42. -/
def decodeN (n : ℕ) (flags : List Bool) : List Bool :=
  (List.range n).map fun j => flags[41+28*j]?.getD false

def decodeFlags (flags : List Bool) : List Bool :=
  decodeN ((flags.length-30)/44) flags

def stickyHistory (flags : List Bool) : List Bool :=
  (List.range flags.length).map fun i => (flags.take (i+1)).contains true

@[simp] theorem geometric_length (s : List Grid) : (geometricFlags s).length = s.length := by
  simp [geometricFlags,diskHistory]

theorem geometric_at (s : List Grid) (i : ℕ) :
    (geometricFlags s)[i]? = s[i]?.map (eligibleRim (minimumDisk (s.take (i+1)))) := by
  rw [geometricFlags,List.getElem?_zipWith]
  by_cases hi : i < s.length
  · simp [diskHistory,List.getElem?_map,List.getElem?_range hi,List.getElem?_eq_getElem hi]
  · simp [List.getElem?_eq_none (le_of_not_gt hi)]

namespace Flag

variable {l r : List Grid} {j n k : ℕ}

theorem Frame.first (f : Frame j n k l r) (b : Bool) :
    (geometricFlags (l ++ patch (column j) b ++ r))[l.length]? = some false := by
  rw [geometric_at, f.during b _ (by omega) (by omega), List.append_assoc,
    List.getElem?_append_right le_rfl, Nat.sub_self]
  change some (eligibleRim _ (column j-2,height b)) = some false
  rw [Option.some.injEq,Bool.eq_false_iff,ne_eq,eligibleRim_iff]
  exact fun h => (first_interior (h := column j) (by unfold column; omega) b).ne h.2

theorem Frame.second (f : Frame j n k l r) (b : Bool) :
    (geometricFlags (l ++ patch (column j) b ++ r))[l.length+1]? = some b := by
  rw [geometric_at,f.during b _ (by omega) (by omega),List.append_assoc,
    List.getElem?_append_right (by omega), show l.length+1-l.length=1 by omega]
  change some (eligibleRim _ (column j-1,height b)) = some b
  rw [Option.some.injEq,Bool.eq_iff_iff,eligibleRim_iff,
    second_rim (by unfold column; omega),and_iff_right (focus_eligible j)]

theorem Frame.elsewhere (f : Frame j n k l r) (b c : Bool) {i : ℕ} (h : i ≠ l.length+1) :
    (geometricFlags (l ++ patch (column j) b ++ r))[i]? =
    (geometricFlags (l ++ patch (column j) c ++ r))[i]? := by
  by_cases h0 : i = l.length
  · rw [h0,f.first,f.first]
  rw [geometric_at,geometric_at,f.forward b c]
  by_cases h1 : i < l.length
  · rw [List.append_assoc,List.append_assoc,List.getElem?_append_left h1,List.getElem?_append_left h1]
  simp only [List.getElem?_append_right (show (l ++ patch (column j) b).length ≤ i by
      simp [patch]; omega), List.getElem?_append_right (show (l ++ patch (column j) c).length ≤ i by
      simp [patch]; omega),List.length_append,show (patch (column j) b).length=2 by rfl,
      show (patch (column j) c).length=2 by rfl]


theorem sample (bs : List Bool) (k j : ℕ) (hj : j < bs.length) :
    (geometricFlags (flagPadded bs k))[41+28*j]? = some bs[j] := by
  obtain ⟨l,r,f,w⟩ := isolate (bs.take j) (bs.drop (j+1)) k
  have eq := f.second bs[j]
  rw [← w,← List.drop_eq_getElem_cons hj,List.take_append_drop,f.len,
      List.length_take,min_eq_left hj.le,show 40+28*j+1=41+28*j by omega] at eq
  exact eq

theorem elsewhere {bs cs : List Bool} (len : bs.length = cs.length) (k i : ℕ)
    (off : ∀ j < bs.length, i ≠ 41+28*j) :
    (geometricFlags (flagPadded bs k))[i]? = (geometricFlags (flagPadded cs k))[i]? := by
  refine via_replacements (fun w => (geometricFlags (flagPadded w k))[i]?) bs.length
    ?_ bs cs rfl len.symm
  intro a b c t e
  obtain ⟨l,r,f,w⟩ := isolate a t k
  rw [w,w]
  apply f.elsewhere
  have := off a.length (by omega)
  rw [f.len]
  omega

theorem decoded (bs : List Bool) (k : ℕ) :
    decodeN bs.length (geometricFlags (flagPadded bs k)) = bs := by
  apply List.ext_getElem (by simp [decodeN])
  intro j _ hj
  simp only [decodeN,List.getElem_map,List.getElem_range,sample bs k j hj,Option.getD_some]

theorem start (bs : List Bool) (k : ℕ) : (0,0) ∈ (flagPadded bs k).take 1 :=
  List.Mem.head _

theorem read_clear (bs : List Bool) (k : ℕ) :
    (retryFlags (flagPadded bs k)).map (decodeN bs.length) = some bs := by
  rw [retryFlags_eq (start bs k),Option.map_some,decoded]

theorem padded_injective (k : ℕ) : Function.Injective (fun bs => flagPadded bs k) := by
  intro bs cs e
  have len : bs.length = cs.length := by
    have h := congrArg List.length e
    change (flagPadded bs k).length = (flagPadded cs k).length at h
    by_cases hb : bs = [] <;> by_cases hc : cs = []
    · simp [hb,hc]
    · rw [hb,flagPadded_length hc] at h
      simp [flagPadded,flagWalk,flagBody] at h; omega
    · rw [hc,flagPadded_length hb] at h
      simp [flagPadded,flagWalk,flagBody] at h; omega
    · rw [flagPadded_length hb,flagPadded_length hc] at h; omega
  change flagPadded bs k = flagPadded cs k at e
  have h := decoded bs k
  rw [e,len,decoded] at h
  exact h.symm

end Flag
end Doors
