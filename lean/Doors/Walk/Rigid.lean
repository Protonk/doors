import Doors.Walk.Word
import Doors.Observation.History

/-!
Registration of exact reports. The initial heading and translation are
integral, but the comparison with competing disks uses arbitrary real
centers. No equivariance of a finite-precision calculation is asserted.
-/

namespace Doors
noncomputable section

def registerDisk (x y : Grid) (d : Disk) : Disk :=
  let a : ℝ := (y.1:ℝ)-x.1
  let b : ℝ := (y.2:ℝ)-x.2
  ⟨y.1 + b*d.x + a*d.y, y.2 - a*d.x + b*d.y, d.r2⟩

private theorem coefficients {x y : Grid} {hor : Bool} (h : Edge x y hor) :
    ((y.1:ℝ)-x.1 = 0 ∧ ((y.2:ℝ)-x.2 = 1 ∨ (y.2:ℝ)-x.2 = -1)) ∨
    ((y.2:ℝ)-x.2 = 0 ∧ ((y.1:ℝ)-x.1 = 1 ∨ (y.1:ℝ)-x.1 = -1)) := by
  cases hor <;> simp [Edge] at h <;> rcases h with ⟨h₁,h₂|h₂⟩ <;>
    simp [h₁,h₂]

theorem register_far {x y : Grid} {hor : Bool} (h : Edge x y hor) (d : Disk) (p : Grid) :
    far (registerDisk x y d).x (registerDisk x y d).y (register x y p) = far d.x d.y p := by
  have e₁ : ((register x y p).1:ℝ) - (registerDisk x y d).x =
      ((y.2:ℝ)-x.2)*((p.1:ℝ)-d.x) + ((y.1:ℝ)-x.1)*((p.2:ℝ)-d.y) := by
    simp only [register,registerDisk,Int.cast_add,Int.cast_sub,Int.cast_mul]
    ring
  have e₂ : ((register x y p).2:ℝ) - (registerDisk x y d).y =
      ((y.2:ℝ)-x.2)*((p.2:ℝ)-d.y) - ((y.1:ℝ)-x.1)*((p.1:ℝ)-d.x) := by
    simp only [register,registerDisk,Int.cast_add,Int.cast_sub,Int.cast_mul]
    ring
  unfold far
  rw [e₁,e₂]
  rcases coefficients h with ⟨hu,hv|hv⟩|⟨hu,hv|hv⟩ <;> simp [hu,hv,add_comm,abs_sub_comm]

theorem register_covers {x y : Grid} {hor : Bool} (h : Edge x y hor)
    {s : List Grid} {d : Disk} :
    Covers (registerDisk x y d) (s.map (register x y)) ↔ Covers d s := by
  constructor
  · intro hd p hp
    rw [← register_far h]
    exact hd _ (List.mem_map_of_mem hp)
  · intro hd q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [register_far h]
    exact hd _ hp

private theorem registerDisk_surjective {x y : Grid} {hor : Bool} (h : Edge x y hor) :
    Function.Surjective (registerDisk x y) := by
  intro d
  let a : ℝ := (y.1:ℝ)-x.1
  let b : ℝ := (y.2:ℝ)-x.2
  refine ⟨⟨b*(d.x-y.1)-a*(d.y-y.2), a*(d.x-y.1)+b*(d.y-y.2), d.r2⟩,?_⟩
  rcases coefficients h with ⟨hu,hv|hv⟩|⟨hu,hv|hv⟩ <;>
    ext <;> simp [registerDisk,a,b,hu,hv]

theorem register_minimum {x y : Grid} {hor : Bool} (h : Edge x y hor)
    {s : List Grid} {d : Disk} (hd : IsMinimumDisk d s) :
    IsMinimumDisk (registerDisk x y d) (s.map (register x y)) := by
  refine ⟨(register_covers h).mpr hd.1,?_⟩
  intro f hf
  obtain ⟨e,rfl⟩ := registerDisk_surjective h f
  exact hd.2 e ((register_covers h).mp hf)

theorem register_history {x y : Grid} {hor : Bool} (h : Edge x y hor) (s : List Grid) :
    diskHistory (s.map (register x y)) = (diskHistory s).map (registerDisk x y) := by
  unfold diskHistory
  rw [List.length_map,List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  have hn : s.take (i+1) ≠ [] := List.ne_nil_of_length_pos (by rw [List.length_take]; omega)
  rw [← List.map_take]
  exact minimumDisk_eq (register_minimum h (minimumDisk_spec _ hn))

/-- The reverse appraiser in a common frame can just read the original
room list backwards. The reports agree visit by visit after registration. -/
theorem registered_reversal (w : List Turn) :
    ∃ x y axis, Edge x y axis ∧ x = wordExit w ∧
      (wordRooms (reversed w)).map (register x y) = (wordRooms w).reverse ∧
      (diskHistory (wordRooms (reversed w))).map (registerDisk x y) =
        reverseDiskHistory (wordRooms w) := by
  obtain ⟨x,y,axis,h,hx,hr⟩ := register_rooms w
  refine ⟨x,y,axis,h,hx,hr,?_⟩
  rw [← register_history h, hr]
  rfl

end
end Doors
