import Doors.Arithmetic.Retry
import Doors.Observation.History

/-!
The real disk history is supplied by the mathematical appraiser. Once
eligibility is established, the calculation uses only integer arithmetic.
A skipped room contributes false. A failed comparison aborts the transcript.
-/

namespace Doors

noncomputable section
open scoped Classical

/-- The purely geometric observation, with initialization excluded by m > 0. -/
def eligibleRim (d : Disk) (p : Grid) : Bool :=
  decide ((∃ x y : ℤ, ∃ m : ℕ, 0 < m ∧ d.x = x ∧ d.y = y ∧ d.r2 = (m : ℝ) + 1/2) ∧ Rim d p)

theorem eligibleRim_iff (d : Disk) (p : Grid) :
    eligibleRim d p = true ↔
      (∃ x y : ℤ, ∃ m : ℕ, 0 < m ∧ d.x = x ∧ d.y = y ∧ d.r2 = (m : ℝ) + 1/2) ∧ Rim d p := by
  simp [eligibleRim]

def geometricFlags (s : List Grid) : List Bool :=
  List.zipWith (fun p d => eligibleRim d p) s (diskHistory s)

end

/-- Four checked corners in SW, NW, SE, NE order. Any failure rejects the room. -/
def verifyRoom (m : ℕ) (cx cy : ℤ) (p : Grid) : Option Bool := do
  let sw ← Arithmetic.verify m cx cy (2*p.1-1) (2*p.2-1)
  let nw ← Arithmetic.verify m cx cy (2*p.1-1) (2*p.2+1)
  let se ← Arithmetic.verify m cx cy (2*p.1+1) (2*p.2-1)
  let ne ← Arithmetic.verify m cx cy (2*p.1+1) (2*p.2+1)
  return sw || nw || se || ne

noncomputable section
open scoped Classical

def eligibleDisk (v : ℤ × ℤ × ℕ) : Disk := ⟨v.1, v.2.1, (v.2.2 : ℝ) + 1/2⟩

/-- Eligibility uses only the supplied disk, never the position of a rim contact. -/
def retryRoom (d : Disk) (p : Grid) : Option Bool :=
  if h : ∃ v, d = eligibleDisk v then
    let v := h.choose
    verifyRoom v.2.2 v.1 v.2.1 p
  else some false

def retryFlags (s : List Grid) : Option (List Bool) :=
  (s.zip (diskHistory s)).mapM (fun (p,d) => retryRoom d p)

end

open Arithmetic

private def peak4 (cx cy : ℤ) (p : Grid) : ℤ :=
  max (max (dist4 cx cy (2*p.1-1) (2*p.2-1)) (dist4 cx cy (2*p.1-1) (2*p.2+1)))
    (max (dist4 cx cy (2*p.1+1) (2*p.2-1)) (dist4 cx cy (2*p.1+1) (2*p.2+1)))

private theorem axis_peak (p c : ℤ) :
    4*(|(p : ℝ) - c| + 1/2)^2 =
      ((max ((2*p-1-2*c)^2) ((2*p+1-2*c)^2) : ℤ) : ℝ) := by
  rcases le_total p c with h | h
  · have h' : (p : ℝ) ≤ c := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr h'), max_eq_left (by nlinarith)]
    push_cast
    ring
  · have h' : (c : ℝ) ≤ p := by exact_mod_cast h
    rw [abs_of_nonneg (sub_nonneg.mpr h'), max_eq_right (by nlinarith)]
    push_cast
    ring

private theorem far_peak (cx cy : ℤ) (p : Grid) :
    4*far cx cy p = (peak4 cx cy p : ℝ) := by
  rw [far, mul_add, axis_peak, axis_peak, ← Int.cast_add]
  unfold peak4 dist4
  rw [max_add, add_max, add_max]


private theorem peak_mod (cx cy : ℤ) (p : Grid) : peak4 cx cy p % 8 = 2 := by
  have parity (x y : ℤ) (hx : x % 2 = 1) (hy : y % 2 = 1) :=
    dist4_mod (cx := cx) (cy := cy) hx hy
  unfold peak4
  have := parity (2*p.1-1) (2*p.2-1) (by omega) (by omega)
  have := parity (2*p.1-1) (2*p.2+1) (by omega) (by omega)
  have := parity (2*p.1+1) (2*p.2-1) (by omega) (by omega)
  have := parity (2*p.1+1) (2*p.2+1) (by omega) (by omega)
  omega

private theorem peak_bound {cx cy : ℤ} {m : ℕ} {p : Grid}
    (h : far cx cy p ≤ (m : ℝ)+1/2) : peak4 cx cy p ≤ 4*(m : ℤ)+2 := by
  have : (peak4 cx cy p : ℝ) ≤ 4*(m : ℝ)+2 := by linarith [far_peak cx cy p]
  exact_mod_cast this

private theorem peak_eq {cx cy : ℤ} {m : ℕ} {p : Grid} :
    peak4 cx cy p = 4*(m : ℤ)+2 ↔ Rim (eligibleDisk (cx,cy,m)) p := by
  change _ ↔ far cx cy p = (m : ℝ)+1/2
  rw [← Int.cast_inj (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith [far_peak cx cy p]

/-- An actual rim witness forces the even parity used by the binary verifier. -/
theorem IsMinimumDisk.radius_even {s : List Grid} {cx cy : ℤ} {m : ℕ}
    (hd : IsMinimumDisk (eligibleDisk (cx,cy,m)) s) (hs : s ≠ []) :
    m % 2 = 0 := by
  obtain ⟨p,_,hp⟩ := hd.touches hs
  have := peak_eq.mpr hp
  have := peak_mod cx cy p
  omega

theorem IsMinimumDisk.origin_bound {s : List Grid} {cx cy : ℤ} {m : ℕ}
    (hd : IsMinimumDisk (eligibleDisk (cx,cy,m)) s) (ho : (0,0) ∈ s) :
    cx^2 + cy^2 ≤ (m : ℤ) := by
  have h : far cx cy (0,0) ≤ (m : ℝ)+1/2 := hd.1 _ ho
  simp only [far, Int.cast_zero, zero_sub, abs_neg] at h
  have h' : (cx : ℝ)^2 + (cy : ℝ)^2 ≤ m := by
    nlinarith [sq_abs (cx : ℝ), sq_abs (cy : ℝ), abs_nonneg (cx : ℝ), abs_nonneg (cy : ℝ)]
  exact_mod_cast h'


private theorem fourCorners {a b c d n : ℤ} {M : Prop} (h : max (max a b) (max c d) ≤ n) :
    (((M ∧ a = n) ∨ (M ∧ b = n)) ∨ (M ∧ c = n)) ∨ (M ∧ d = n) ↔
    M ∧ max (max a b) (max c d) = n := by
  by_cases hM : M
  · simp only [hM, true_and]; omega
  · simp [hM]

/-- The executable room check succeeds at every eligible minimum disk.
Reading its OR returns precisely the geometric observation. -/
theorem verifyRoom_eq {s : List Grid} {cx cy : ℤ} {m : ℕ} {p : Grid}
    (hd : IsMinimumDisk (eligibleDisk (cx,cy,m)) s) (ho : (0,0) ∈ s) (hp : p ∈ s) :
    verifyRoom m cx cy p = some (eligibleRim (eligibleDisk (cx,cy,m)) p) := by
  have hm := hd.radius_even (List.ne_nil_of_mem hp)
  have hc := hd.origin_bound ho
  have hb : peak4 cx cy p ≤ 4*(m : ℤ)+2 := peak_bound (hd.1 _ hp)
  unfold peak4 at hb
  have h1 := verify_eq hm hc (x:=2*p.1-1) (y:=2*p.2-1) (by omega) (by omega) (by omega)
  have h2 := verify_eq hm hc (x:=2*p.1-1) (y:=2*p.2+1) (by omega) (by omega) (by omega)
  have h3 := verify_eq hm hc (x:=2*p.1+1) (y:=2*p.2-1) (by omega) (by omega) (by omega)
  have h4 := verify_eq hm hc (x:=2*p.1+1) (y:=2*p.2+1) (by omega) (by omega) (by omega)
  have he : (∃ x y : ℤ, ∃ n : ℕ, 0 < n ∧ (eligibleDisk (cx,cy,m)).x = x ∧
      (eligibleDisk (cx,cy,m)).y = y ∧ (eligibleDisk (cx,cy,m)).r2 = (n : ℝ)+1/2) ↔ 0 < m := by
    constructor
    · rintro ⟨_,_,n,hn,_,_,hr⟩
      change (m : ℝ)+1/2 = (n : ℝ)+1/2 at hr
      have : m = n := Nat.cast_inj.mp (add_right_cancel hr)
      omega
    · exact fun h => ⟨cx,cy,m,h,rfl,rfl,rfl⟩
  simp only [verifyRoom, h1, h2, h3, h4, Bind.bind, Option.bind, pure, Option.some.injEq]
  rw [Bool.eq_iff_iff, eligibleRim_iff, he, ← peak_eq]
  simp only [peak4, Bool.or_eq_true, decide_eq_true_eq]
  exact fourCorners hb

theorem retryRoom_eq {s : List Grid} {d : Disk} {p : Grid}
    (hd : IsMinimumDisk d s) (ho : (0,0) ∈ s) (hp : p ∈ s) :
    retryRoom d p = some (eligibleRim d p) := by
  unfold retryRoom
  split
  · rename_i h
    have he := h.choose_spec
    rw [he] at hd
    conv_rhs => rw [he]
    exact verifyRoom_eq (m:=h.choose.2.2) (cx:=h.choose.1) (cy:=h.choose.2.1) hd ho hp
  · rename_i h
    suffices eligibleRim d p = false by rw [this]
    apply Bool.eq_false_iff.mpr
    intro he
    obtain ⟨⟨x,y,m,_,hx,hy,hr⟩,_⟩ := (eligibleRim_iff d p).mp he
    exact h ⟨(x,y,m), Disk.ext hx hy hr⟩

private theorem traverse_success {α β : Type} {f : α → Option β} {g : α → β}
    {xs : List α} (h : ∀ x ∈ xs, f x = some (g x)) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- The only frame requirement is that the first arrival be at the origin.
Repeated centers cannot invalidate the arithmetic statement. -/
theorem retryFlags_eq {s : List Grid} (h : (0,0) ∈ s.take 1) :
    retryFlags s = some (geometricFlags s) := by
  unfold retryFlags
  have he : geometricFlags s =
      (s.zip (diskHistory s)).map (fun (p,d) => eligibleRim d p) :=
    by rw [List.map_zip_eq_zipWith]; rfl
  rw [he]
  apply traverse_success
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_zip]
  simp only [diskHistory, List.getElem_map, List.getElem_range]
  have hi' : i < s.length := by simpa [diskHistory] using hi
  have ho : (0,0) ∈ s.take (i+1) := by
    have : (0,0) ∈ (s.take (i+1)).take 1 := by simpa [List.take_take] using h
    exact List.mem_of_mem_take this
  apply retryRoom_eq (minimumDisk_spec _ (List.ne_nil_of_mem ho)) ho
  exact List.mem_iff_getElem.mpr ⟨i, by simp [hi'], List.getElem_take⟩


/-- The m = 0 exception cannot survive arrival at a second distinct room. -/
theorem IsMinimumDisk.radius_positive {s : List Grid} {cx cy : ℤ} {m : ℕ}
    (hd : IsMinimumDisk (eligibleDisk (cx,cy,m)) s) {p q : Grid}
    (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q) : 0 < m := by
  by_contra! hm
  obtain rfl := Nat.eq_zero_of_le_zero hm
  have h (a : Grid) (ha : a ∈ s) : a = (cx,cy) := by
    have hf : far cx cy a ≤ 1/2 := by
      simpa [eligibleDisk] using hd.1 a ha
    unfold far at hf
    have x0 := abs_nonneg ((a.1 : ℝ) - cx)
    have y0 := abs_nonneg ((a.2 : ℝ) - cy)
    have x : |(a.1 : ℝ) - cx| = 0 := by nlinarith
    have y : |(a.2 : ℝ) - cy| = 0 := by nlinarith
    exact Prod.ext (Int.cast_inj.mp (sub_eq_zero.mp (abs_eq_zero.mp x)))
      (Int.cast_inj.mp (sub_eq_zero.mp (abs_eq_zero.mp y)))
  exact hne ((h p hp).trans (h q hq).symm)

/-- Translation can manufacture a retry on a strictly interior room. The
two disks have the same radius and the rooms share their respective centers. -/
theorem translation_changes_retry :
    verifyRoom 4 0 0 (0,0) = some false ∧ verifyRoom 4 8 0 (8,0) = some true := by
  decide

end Doors
