import Doors.Walk.Word
import Doors.Walk.Revisions

/-!
Arrival k reveals k−1 turns. The reader is given the total length, but
the next letter and even the final turn through the exit remain hidden.
The three predicates below are used at arrivals 1 through w.length.
-/

namespace Doors
noncomputable section

def reportAt (w : List Turn) (k : ℕ) := minimumDisk ((wordRooms w).take k)

def Settled (w : List Turn) (k : ℕ) : Prop :=
  reportAt w k = minimumDisk (wordRooms w)

def Completion (w : List Turn) (k : ℕ) (v : List Turn) : Prop :=
  Valid v ∧ v.length = w.length ∧ v.take (k-1) = w.take (k-1)

def Predictable (w : List Turn) (k : ℕ) : Prop :=
  ∀ v, Completion w k v → minimumDisk (wordRooms v) = minimumDisk (wordRooms w)

def Certified (w : List Turn) (k : ℕ) : Prop :=
  ∀ v, Completion w k v → reportAt w k = minimumDisk (wordRooms v)

theorem certified_iff {w : List Turn} (h : Valid w) (k : ℕ) :
    Certified w k ↔ Settled w k ∧ Predictable w k := by
  constructor
  · intro hc
    have ha := hc w ⟨h,rfl,rfl⟩
    exact ⟨ha,fun v hv => (hc v hv).symm.trans ha⟩
  · rintro ⟨hs,hp⟩ v hv
    exact hs.trans (hp v hv).symm

/-- The retrospective definition really does imply permanence. -/
theorem Settled.later {w : List Turn} {k j : ℕ} (h : Settled w k)
    (hk : 0 < k) (hkj : k ≤ j) (hj : j ≤ w.length) : Settled w j := by
  let rs := wordRooms w
  have hk' : rs.take k ≠ [] := List.ne_nil_of_length_pos (by
    simp only [rs,List.length_take, wordRooms_length]; omega)
  have hw : rs ≠ [] := List.ne_nil_of_length_pos (by rw [wordRooms_length]; omega)
  have early : IsMinimumDisk (minimumDisk rs) (rs.take k) := by
    exact (show minimumDisk (rs.take k) = minimumDisk rs from h) ▸ minimumDisk_spec _ hk'
  have final := minimumDisk_spec rs hw
  apply minimumDisk_eq
  constructor
  · exact fun q hq => final.1 q (List.mem_of_mem_take hq)
  · intro d hd
    apply early.2
    intro q hq
    have ht : q ∈ (rs.take j).take k := by simpa [List.take_take,min_eq_left hkj] using hq
    exact hd q (List.mem_of_mem_take ht)

open Turn

private theorem lowerL : minimumDisk [(0,0),(-1,0),(-1,-1)] =
    ⟨-1/2,-1/2,2⟩ := by
  apply minimumDisk_eq
  apply diameter_minimum (p:=(0,0)) (q:=(-1,-1))
    _ (by simp) (by simp) (1/2,1/2) (-3/2,-3/2) <;>
    norm_num [Covers,far,InRoom,sqDist,Disk.center]

private theorem upperL : IsMinimumDisk ⟨-1/2,1/2,2⟩ [(0,0),(-1,0),(-1,1)] := by
  apply diameter_minimum (p:=(0,0)) (q:=(-1,1))
    _ (by simp) (by simp) (1/2,-1/2) (-3/2,3/2) <;>
    norm_num [Covers,far,InRoom,sqDist,Disk.center]

/-- At the third room of LRRL the report is already final. LRLL has
the very same observed turns and requires a different final report. -/
theorem settled_without_prediction :
    Valid [L,R,R,L] ∧ Settled [L,R,R,L] 3 ∧
      ¬ Predictable [L,R,R,L] 3 ∧ ¬ Certified [L,R,R,L] 3 := by
  have hw : Valid [L,R,R,L] := by unfold Valid; decide
  have h : minimumDisk (wordRooms [L,R,R,L]) = ⟨-1/2,1/2,2⟩ :=
    minimumDisk_eq (upperL.redundant (t:=[(0,1)]) (by norm_num [Covers,far]))
  have hn : ¬ Predictable [L,R,R,L] 3 := by
    intro hp
    have he := hp [L,R,L,L] ⟨by unfold Valid; decide,rfl,rfl⟩
    have hc := (minimumDisk_spec (wordRooms [L,R,L,L]) (by decide)).1 (-2,1) (by decide)
    rw [he,h] at hc
    norm_num [far] at hc
  refine ⟨hw,?_,hn,fun hc => hn ((certified_iff hw _).mp hc).2⟩
  exact (show reportAt [L,R,R,L] 3 = _ from minimumDisk_eq upperL).trans h.symm

/-- At the third room of LLRL the remaining room is forced by the
reserved entrance. The report can be predicted before it is displayed. -/
theorem prediction_before_settling :
    Valid [L,L,R,L] ∧ Predictable [L,L,R,L] 3 ∧
      ¬ Settled [L,L,R,L] 3 ∧ ¬ Certified [L,L,R,L] 3 := by
  have hw : Valid [L,L,R,L] := by unfold Valid; decide
  have hn : ¬ Settled [L,L,R,L] 3 := by
    intro hs
    have hc := (minimumDisk_spec (wordRooms [L,L,R,L]) (by decide)).1 (-2,-1) (by decide)
    rw [← hs,show reportAt [L,L,R,L] 3 = _ from lowerL] at hc
    norm_num [far] at hc
  refine ⟨hw,?_,hn,fun hc => hn ((certified_iff hw _).mp hc).1⟩
  rintro v ⟨hv,hl,he⟩
  rcases v with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨z,zs⟩⟩⟩⟩⟩ <;> simp at hl
  simp at he
  obtain ⟨rfl,rfl⟩ := he
  cases c with
  | L =>
    cases d <;> exfalso <;> revert hv <;> unfold Valid <;> decide
  | R => cases d <;> rfl

/-- The correct final center alone can be lost at the next arrival. -/
theorem center_lost :
    ∃ w, Valid w ∧ w.length = 17 ∧ reportAt w 3 = ⟨1/2,-1/2,2⟩ ∧
      reportAt w 4 = ⟨1,-1/2,13/4⟩ ∧ reportAt w 17 = ⟨1/2,-1/2,10⟩ := by
  let w : List Turn := [R,R,L,R,R,L,R,R,L,R,L,R,R,L,R,L,R]
  have hw : Valid w := by unfold Valid w; decide
  have hr : wordRooms w =
      [(0,0),(1,0),(1,-1),(2,-1),(2,-2),(1,-2),(1,-3),(0,-3),(0,-2),
       (-1,-2),(-1,-1),(-2,-1),(-2,0),(-1,0),(-1,1),(0,1),(0,2)] := rfl
  refine ⟨w,hw,rfl,?_,?_,?_⟩
  · rw [reportAt,hr]
    apply minimumDisk_eq
    apply diameter_minimum (p:=(0,0)) (q:=(1,-1))
      _ (by decide) (by decide) (-1/2,1/2) (3/2,-3/2) <;>
      norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · rw [reportAt,hr]
    apply minimumDisk_eq
    apply diameter_minimum (p:=(0,0)) (q:=(2,-1))
      _ (by decide) (by decide) (-1/2,1/2) (5/2,-3/2) <;>
      norm_num [Covers,far,InRoom,sqDist,Disk.center]
  · rw [reportAt,hr]
    apply minimumDisk_eq
    apply diameter_minimum (p:=(1,-3)) (q:=(0,2))
      _ (by decide) (by decide) (3/2,-7/2) (-1/2,5/2) <;>
      norm_num [Covers,far,InRoom,sqDist,Disk.center]

end
end Doors
