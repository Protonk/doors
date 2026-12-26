import Doors.Construction.HallwayWalk
import Doors.Geometry.Support

/-!
The hallway's reports are fixed by occupied opposite corners. A temporary
narrowing can put earlier outer squares beyond the current rectangle, but
retains their containment in its circumdisk.
-/

namespace Doors.Hallway
noncomputable section

/-- The circumdisk of the outer square corners for columns 0 through w,
and rows 0 through h. -/
def box (w h : ℤ) : Disk :=
  ⟨w/2, h/2, (((w:ℝ)+1)^2 + ((h:ℝ)+1)^2)/4⟩

private theorem axis {x b : ℝ} (lo : 0 ≤ x) (hi : x ≤ b) :
    (|x-b/2|+1/2)^2 ≤ (b/2+1/2)^2 := by
  apply pow_le_pow_left₀ (by positivity)
  linarith [abs_le.mpr (show - (b/2) ≤ x-b/2 ∧ x-b/2 ≤ b/2 by constructor <;> linarith)]

private theorem inside {x y w h : ℤ}
    (hx : 0 ≤ x ∧ x ≤ w) (hy : 0 ≤ y ∧ y ≤ h) :
    far (box w h).x (box w h).y (x,y) ≤ (box w h).r2 := by
  have xbound : (0:ℝ) ≤ x ∧ (x:ℝ) ≤ w := by exact_mod_cast hx
  have ybound : (0:ℝ) ≤ y ∧ (y:ℝ) ≤ h := by exact_mod_cast hy
  simp only [far, box]
  linarith [axis xbound.1 xbound.2, axis ybound.1 ybound.2]

/-- The extra cost of the third column is three, since the horizontal
distance to the farthest corner rises from one to two. -/
theorem third_column_cost (h y : ℤ) :
    far (box 1 h).x (box 1 h).y (2,y) - far (box 1 h).x (box 1 h).y (1,y) = 3 := by
  norm_num [far, box]

/-- Moving the top row in by one saves h, enough to pay the three
squared units needed by any earlier square in the third column. -/
private theorem outside {y h : ℤ} (hh : 3 ≤ h) (hy : 1 ≤ y ∧ y < h) :
    far (box 1 h).x (box 1 h).y (2,y) ≤ (box 1 h).r2 := by
  have h3 : (3:ℝ) ≤ h := by exact_mod_cast hh
  have lo : (1:ℝ) ≤ y := by exact_mod_cast hy.1
  have hi : (y:ℝ)+1 ≤ h := by exact_mod_cast (show y+1 ≤ h by omega)
  have bound : |(y:ℝ)-h/2| ≤ (h:ℝ)/2-1 := by
    rw [abs_le]
    constructor <;> linarith
  have spare := pow_le_pow_left₀ (show 0 ≤ |(y:ℝ)-h/2|+1/2 by positivity)
    (show |(y:ℝ)-h/2|+1/2 ≤ (h:ℝ)/2-1/2 by linarith) 2
  norm_num [far, box]
  linarith

private structure Base (h : ℤ) (s : List Grid) : Prop where
  pos : 1 ≤ h
  left : (0,0) ∈ s
  right : (1,0) ∈ s
  bound : ∀ p ∈ s, 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 < h ∧ (p.1 = 2 → 1 ≤ p.2)

private theorem Base.extend {h : ℤ} {s : List Grid} (hs : Base h s) {x y : ℤ}
    (hx : 0 ≤ x ∧ x ≤ 2) (hy : 0 ≤ y ∧ y ≤ 2) :
    Base (h+1) (s ++ [(x,h),(y,h)]) := by
  refine ⟨by have := hs.pos; omega, List.mem_append_left _ hs.left,
    List.mem_append_left _ hs.right, ?_⟩
  intro p hp
  have := hs.pos
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h₁|rfl|rfl
  · have := hs.bound _ h₁
    omega
  all_goals dsimp; omega

-- The only possible early exposure would be row 2 after reaching x = 2
-- in row 1. In that case row 2 itself starts at x = 2.
private def Guard (h w : ℤ) (s : List Grid) :=
  h = 2 → w = 1 → ∀ p ∈ s, p.1 ≠ 2

private theorem next {h w : ℤ} {s : List Grid} (hs : Base h s)
    (hw : 1 ≤ w ∧ w ≤ 2) (guard : Guard h w s) (t : List Grid)
    (ht : ∀ p ∈ t, 0 ≤ p.1 ∧ p.1 ≤ w ∧ p.2 = h)
    (wit : (w,h) ∈ t ∨ (w = 1 ∧ (0,h) ∈ t)) :
    minimumDisk (s ++ t) = box w h := by
  have hh := hs.pos
  have covers : Covers (box w h) (s ++ t) := by
    rintro ⟨x,y⟩ hp
    rcases List.mem_append.mp hp with hp|hp
    · have b := hs.bound _ hp
      dsimp at b
      by_cases edge : x ≤ w
      · exact inside (by omega) (by omega)
      have hx : x = 2 := by omega
      have hw' : w = 1 := by omega
      subst x w
      have hne : h ≠ 2 := fun he => guard he rfl _ hp rfl
      exact outside (by omega) (by omega)
    · have b := ht _ hp
      dsimp at b
      exact inside (by omega) (by omega)
  apply minimumDisk_eq
  rcases wit with hwit | ⟨rfl,hwit⟩
  · apply diameter_minimum covers (List.mem_append_left _ hs.left)
      (List.mem_append_right _ hwit) (-1/2,-1/2) (w+1/2,h+1/2)
    all_goals norm_num [InRoom, box, sqDist, Disk.center] <;> ring
  · apply diameter_minimum covers (List.mem_append_left _ hs.right)
      (List.mem_append_right _ hwit) (3/2,-1/2) (-1/2,h+1/2)
    all_goals norm_num [InRoom, box, sqDist, Disk.center] <;> ring

private def observe (s : List Grid) : List Grid → List Disk
  | [] => []
  | p::ps => minimumDisk (s ++ [p]) :: observe (s ++ [p]) ps

private theorem observe_formula (s t : List Grid) :
    observe s t = (List.range t.length).map (fun i => minimumDisk (s ++ t.take (i+1))) := by
  have size (l r : List Grid) : (observe l r).length = r.length := by
    induction r generalizing l <;> simp_all [observe]
  apply List.ext_getElem (by simp [size])
  intro i hi hj
  rw [List.getElem_map, List.getElem_range]
  clear hj
  induction t generalizing s i with
  | nil => simp [observe] at hi
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < (observe (s ++ [p]) ps).length := by simpa [observe] using hi
      simpa [observe] using ih _ _ h

def width (b : Bool) : ℤ := if b then 1 else 2

/-- After the first arrival at each odd height h, the next three reports
retain the chosen width. The first step to the next odd row resets it. -/
def rest : ℤ → List Bool → List Disk
  | h, [] => [box 2 h]
  | h, b::bs => box (width b) h :: box (width b) (h+1) ::
      box (width b) (h+1) :: box 1 (h+2) :: rest (h+2) bs

private def continuation (h : ℤ) (bs : List Bool) : List Grid :=
  let top := h + 2*(bs.length : ℤ)
  run h bs ++ [(1,top),(2,top)]

private theorem reports {s : List Grid} {h : ℤ} (hs : Base h s)
    (odd : h ≠ 2) (bs : List Bool) :
    observe s (continuation h bs) = box 1 h :: rest h bs := by
  induction bs generalizing h s with
  | nil =>
    have f := next hs (show 1 ≤ 1 ∧ (1:ℤ) ≤ 2 by decide)
      (fun a => (odd a).elim) [(1,h)] (by simp) (by simp)
    have g := next hs (show 1 ≤ 2 ∧ (2:ℤ) ≤ 2 by decide)
      (fun _ hw => by contradiction) [(1,h),(2,h)]
      (by simp) (by simp)
    simp [continuation, run, observe, f, g, rest]
  | cons b bs ih =>
    have hh := hs.pos
    have hw : 1 ≤ width b ∧ width b ≤ 2 := by cases b <;> decide
    have ha : 0 ≤ side b ∧ side b ≤ 2 := by cases b <;> decide
    have hs' := hs.extend (x:=1) (by decide) ha
    have hs'' := hs'.extend (y:=1) ha (by decide)
    rw [show h+1+1=h+2 by omega] at hs''
    have gd : Guard (h+1) (width b) (s ++ [(1,h),(side b,h)]) := by
      intro hh' hw' p hp
      have hb : b = true := by cases b <;> simp [width] at hw' ⊢
      subst b
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h₁ | rfl | rfl
      · have := hs.bound _ h₁
        omega
      all_goals simp [side]
    have f := next hs (show 1 ≤ 1 ∧ (1:ℤ) ≤ 2 by decide)
      (fun a => (odd a).elim) [(1,h)] (by simp) (by simp)
    have g := next hs hw (fun a => (odd a).elim) [(1,h),(side b,h)]
      (by cases b <;> simp [side,width]) (by cases b <;> simp [side,width])
    have i := next hs' hw gd [(side b,h+1)]
      (by cases b <;> simp [side,width]) (by cases b <;> simp [side,width])
    have j := next hs' hw gd [(side b,h+1),(1,h+1)]
      (by cases b <;> simp [side,width]) (by cases b <;> simp [side,width])
    have tail := ih hs'' (by omega)
    have step : continuation h (b::bs) =
        (1,h)::(side b,h)::(side b,h+1)::(1,h+1)::continuation (h+2) bs := by
      simp [continuation, run, show h + 2*((bs.length:ℤ)+1) = h+2 + 2*bs.length by ring]
    rw [step, rest]
    simp only [observe, List.append_assoc, List.cons_append, List.nil_append] at i j tail ⊢
    rw [f,g,i,j,tail]

private theorem first : minimumDisk [(0,0)] = box 0 0 := by
  apply minimumDisk_eq
  apply diameter_minimum (p:=(0,0)) (q:=(0,0)) _ (by simp) (by simp)
    (-1/2,-1/2) (1/2,1/2)
  all_goals norm_num [InRoom, box, sqDist, Disk.center, Covers, far]

private theorem second : minimumDisk [(0,0),(1,0)] = box 1 0 := by
  apply minimumDisk_eq
  apply diameter_minimum (p:=(0,0)) (q:=(1,0)) _ (by simp) (by simp)
    (-1/2,-1/2) (3/2,1/2)
  all_goals norm_num [InRoom, box, sqDist, Disk.center, Covers, far]

def forward (bs : List Bool) : List Disk :=
  box 0 0 :: box 1 0 :: box 1 1 :: rest 1 bs

theorem forward_history (bs : List Bool) : diskHistory (walk bs) = forward bs := by
  have he : diskHistory (walk bs) = observe [] (walk bs) := by
    simp [observe_formula,diskHistory]
  have hb : Base 1 [(0,0),(1,0)] := by
    constructor <;> simp
  rw [he]
  change observe [] ((0,0)::(1,0)::continuation 1 bs) = _
  change minimumDisk [(0,0)] :: minimumDisk [(0,0),(1,0)] ::
    observe [(0,0),(1,0)] (continuation 1 bs) = _
  rw [first,second,reports hb (by decide)]
  rfl

/-- A half-turn in the physical frame of the hallway. -/
def turnDisk (H : ℤ) (d : Disk) : Disk := ⟨2-d.x,H-d.y,d.r2⟩

theorem reverse_history (bs : List Bool) :
    reverseDiskHistory (walk bs) = (forward (flipped bs)).map (turnDisk (height bs)) := by
  have he : Edge (2,height bs+1) (2,height bs) false := by simp [Edge]
  have ht : registerDisk (2,height bs+1) (2,height bs) = turnDisk (height bs) := by
    funext d
    ext <;> simp [turnDisk,registerDisk] <;> ring
  unfold reverseDiskHistory
  rw [← walk_flip]
  unfold turn
  rw [register_history he, ht, forward_history]

end
end Doors.Hallway
