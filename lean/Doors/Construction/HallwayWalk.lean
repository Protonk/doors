import Doors.Walk.Rigid

/-!
The adjustable hallway. Each message bit chooses the outer column of
two new rows. Includes the empty message, i.e. just the two fixed ends.
-/

namespace Doors.Hallway

def side (b : Bool) : ℤ := if b then 0 else 2

def run : ℤ → List Bool → List Grid
  | _, [] => []
  | h, b::bs => (1,h)::(side b,h)::(side b,h+1)::(1,h+1)::run (h+2) bs

def height (bs : List Bool) : ℤ := 1 + 2*(bs.length : ℤ)

def walk (bs : List Bool) : List Grid :=
  [(0,0),(1,0)] ++ run 1 bs ++ [(1,height bs),(2,height bs)]

def gate (bs : List Bool) : Grid := (2,height bs+1)

private theorem run_length (bs : List Bool) (h : ℤ) : (run h bs).length = 4*bs.length := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih => simp [run, ih]; omega

theorem walk_length (bs : List Bool) : (walk bs).length = 4*bs.length + 4 := by
  simp [walk, run_length]

private def trail (h : ℤ) (bs : List Bool) : List Grid :=
  let top := h + 2*(bs.length : ℤ)
  run h bs ++ [(1,top),(2,top),(2,top+1)]

private theorem trail_safe (h : ℤ) (bs : List Bool) :
    (trail h bs).Nodup ∧ (∀ p ∈ trail h bs, h ≤ p.2) ∧ Along (1,h-1) false (trail h bs) := by
  induction bs generalizing h with
  | nil =>
    simp [trail, run, Along, Edge]
  | cons b bs ih =>
    have he : trail h (b::bs) = (1,h)::(side b,h)::(side b,h+1)::(1,h+1)::trail (h+2) bs := by
      simp [trail, run, show h + 2*((bs.length:ℤ)+1) = h+2 + 2*bs.length by ring]
    obtain ⟨hn,hlo,ha⟩ := ih (h+2)
    rw [show h+2-1=h+1 by omega] at ha
    have fresh (x y : ℤ) (hy : y < h+2) : (x,y) ∉ trail (h+2) bs :=
      fun hx => hy.not_ge (hlo _ hx)
    rw [he]
    refine ⟨?_,?_,?_⟩
    · have ha := fresh 1 h (by omega)
      have hb := fresh (side b) h (by omega)
      have hc := fresh (side b) (h+1) (by omega)
      have hd := fresh 1 (h+1) (by omega)
      have hside : side b ≠ 1 := by cases b <;> decide
      simp [ha,hb,hc,hd,hn,hside,hside.symm]
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl|rfl|rfl|rfl|h
      all_goals first | exact (by simp) | exact le_trans (by omega) (hlo _ h)
    · cases b <;> simp [Along, Edge, side, ha]

theorem legal (bs : List Bool) : Legal (walk bs) (gate bs) := by
  obtain ⟨hn,hlo,ha⟩ := trail_safe 1 bs
  have he : walk bs ++ [gate bs] = (0,0)::(1,0)::trail 1 bs := by
    simp [walk,gate,trail,height]
  rw [legal_iff,he]
  have fresh (x y : ℤ) (hy : y < 1) : (x,y) ∉ trail 1 bs :=
    fun hx => hy.not_ge (hlo _ hx)
  refine ⟨rfl,?_,?_⟩
  · simp [fresh 0 (-1) (by decide),fresh 0 0 (by decide),fresh 1 0 (by decide),hn]
  · exact ⟨by decide, by decide, ha⟩

def flipped (bs : List Bool) : List Bool := bs.reverse.map (!·)

def turn (H : ℤ) : Grid → Grid := register (2,H+1) (2,H)

private theorem turn_apply (H x y : ℤ) : turn H (x,y) = (2-x,H-y) := by
  apply Prod.ext <;> simp [turn, register] <;> ring

private theorem run_append (h : ℤ) (a b : List Bool) :
    run h (a ++ b) = run h a ++ run (h+2*a.length) b := by
  induction a generalizing h with
  | nil => simp [run]
  | cons x a ih =>
    simp [run, ih, show h+2*((a.length:ℤ)+1)=h+2+2*a.length by ring]

private theorem run_flip (bs : List Bool) (h g H : ℤ)
    (he : g + h + 2*bs.length = H+1) :
    (run g (flipped bs)).map (turn H) = (run h bs).reverse := by
  induction bs generalizing h with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, Nat.cast_succ] at he
    have append : flipped (b::bs) = flipped bs ++ [!b] := by simp [flipped]
    have hl : (flipped bs).length = bs.length := by simp [flipped]
    have hs : g + 2*bs.length = H-h-1 := by omega
    rw [append, run_append, hl, hs, List.map_append, ih (h+2) (by omega)]
    cases b <;> simp [run, side, turn_apply] <;> omega

/-- Reversing and exchanging the choices registers the hallway by a
half-turn. The reversed list retains the original physical coordinates. -/
theorem walk_flip (bs : List Bool) :
    (walk (flipped bs)).map (turn (height bs)) = (walk bs).reverse := by
  have hh : height (flipped bs) = height bs := by simp [height, flipped]
  have he : (1 : ℤ) + 1 + 2*bs.length = height bs + 1 := by unfold height; omega
  unfold walk
  rw [hh,List.map_append,List.map_append,run_flip bs 1 1 _ he]
  simp [turn_apply]

end Doors.Hallway
