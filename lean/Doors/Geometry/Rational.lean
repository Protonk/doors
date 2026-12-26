import Doors.Geometry.Support
import Doors.Observation.History

/-!
Executable certificates for finite rational disks. The test checks every
corner and a supplied diameter or strict supporting triangle. Acceptance
implies minimality against arbitrary real competitors.
-/
namespace Doors.Rational

abbrev Pair := ℤ × ℕ

/-- The three numbers are numerator/denominator pairs. The witnesses
are doubled room corners, in the same coordinate frame as the rooms. -/
structure Report where
  x : Pair
  y : Pair
  r2 : Pair
  support : List Grid

def q (p : Pair) : ℚ := (p.1:ℚ) / (p.2:ℚ)

/-- Corner coordinates use half-units. -/
def corners2 (p : Grid) : List Grid :=
  [(2*p.1-1, 2*p.2-1), (2*p.1-1, 2*p.2+1),
   (2*p.1+1, 2*p.2-1), (2*p.1+1, 2*p.2+1)]

private def dx (d : Report) (p : Grid) := (p.1:ℚ) / 2 - q d.x
private def dy (d : Report) (p : Grid) := (p.2:ℚ) / 2 - q d.y
private def sq (d : Report) (p : Grid) := dx d p ^ 2 + dy d p ^ 2
private def cross (d : Report) (a b : Grid) := dx d a * dy d b - dx d b * dy d a

private def surrounding (d : Report) : List Grid → Bool
  | [a,b] => dx d a + dx d b == 0 && dy d a + dy d b == 0
  | [a,b,c] =>
    let sides := [cross d a b, cross d b c, cross d c a]
    sides.all (fun v => decide (0 < v)) || sides.all (fun v => decide (v < 0))
  | _ => false

/-- Reject zero denominators, then check coverage, boundary membership
and the position of the center relative to the supporting corners. -/
def certificate (rs : List Grid) (d : Report) : Bool :=
  let xs := rs.flatMap corners2
  d.x.2 != 0 && d.y.2 != 0 && d.r2.2 != 0 &&
  xs.all (fun p => decide (sq d p ≤ q d.r2)) &&
  d.support.all (fun p => xs.contains p && sq d p == q d.r2) &&
  surrounding d d.support

def certificates (rs : List Grid) (ds : List Report) : Bool :=
  rs.length == ds.length && ds.zipIdx.all fun (d,i) => certificate (rs.take (i+1)) d

noncomputable def Report.disk (d : Report) : Disk :=
  ⟨q d.x, q d.y, q d.r2⟩

private noncomputable def point (p : Grid) : ℝ × ℝ := ((p.1:ℝ) / 2, (p.2:ℝ) / 2)

private theorem axis (u : ℤ) (x : ℝ) : |x - u| = 1/2 ↔
    ((2*u-1:ℤ):ℝ)/2=x ∨ ((2*u+1:ℤ):ℝ)/2=x := by
  rw [abs_eq (by norm_num : (0:ℝ) ≤ 1/2)]
  push_cast
  constructor <;> rintro (h|h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

private theorem corner_iff (p : Grid) (z : ℝ × ℝ) :
    Corner p z ↔ ∃ a ∈ corners2 p, point a = z := by
  rw [Corner, axis, axis]
  simp [corners2, or_and_right, exists_or, point, Prod.ext_iff]
  tauto

private theorem cast_sq (d : Report) (p : Grid) :
    sqDist (point p) d.disk.center = (sq d p : ℝ) := by
  simp [sqDist, point, Report.disk, Disk.center, sq, dx, dy]

private theorem mix {u v w z : ℝ × ℝ} {s : Set (ℝ × ℝ)} (hu : u ∈ s) (hv : v ∈ s)
    (hw : w ∈ s) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a • u + b • v + c • w = (a+b+c) • z) :
    z ∈ convexHull ℝ s := by
  have hab := add_pos ha hb
  have habc := add_pos hab hc
  have uv := convex_convexHull ℝ s (subset_convexHull ℝ s hu) (subset_convexHull ℝ s hv)
    (a := a/(a+b)) (b := b/(a+b)) (by positivity) (by positivity)
    (by rw [← add_div, div_self hab.ne'])
  have uvw := convex_convexHull ℝ s uv (subset_convexHull ℝ s hw)
    (a := (a+b)/(a+b+c)) (b := c/(a+b+c)) (by positivity) (by positivity)
    (by rw [← add_div, div_self habc.ne'])
  rw [smul_add,smul_smul,smul_smul,
      show (a+b)/(a+b+c)*(a/(a+b)) = a/(a+b+c) by field_simp,
      show (a+b)/(a+b+c)*(b/(a+b)) = b/(a+b+c) by field_simp] at uvw
  simp only [div_eq_inv_mul, mul_smul, ← smul_add, h, inv_smul_smul₀ habc.ne'] at uvw
  exact uvw

private noncomputable def det (z a b : ℝ × ℝ) :=
  (a.1 - z.1) * (b.2 - z.2) - (b.1 - z.1) * (a.2 - z.2)

private theorem cast_cross (d : Report) (a b : Grid) :
    det d.disk.center (point a) (point b) = (cross d a b : ℝ) := by
  simp [det, point, Report.disk, Disk.center, cross, dx, dy]

/-- Cyclic signed areas of the three subtriangles give the weights. -/
private theorem triangle {s : Set (ℝ × ℝ)} {u v w z : ℝ × ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s)
    (huv : 0 < det z u v) (hvw : 0 < det z v w) (hwu : 0 < det z w u) :
    z ∈ convexHull ℝ s := by
  apply mix hu hv hw hvw hwu huv
  ext <;> simp [det] <;> ring

private theorem swap {u v z : ℝ × ℝ} (h : det z u v < 0) : 0 < det z v u := by
  simp only [det] at h ⊢
  linarith

private def boundary (rs : List Grid) (d : Disk) : Set (ℝ × ℝ) :=
  {z | (∃ r ∈ rs, InRoom r z) ∧ sqDist z d.center = d.r2}

private theorem witnesses {d : Report} {rs xs : List Grid} (h : Covers d.disk rs)
    (hb : ∀ p ∈ xs, point p ∈ boundary rs d.disk)
    (ht : surrounding d xs = true) : IsMinimumDisk d.disk rs := by
  match xs with
  | [a,b] =>
    obtain ⟨⟨r,hr,hra⟩,hrim⟩ := hb a (by simp)
    obtain ⟨⟨t,ht',htb⟩,_⟩ := hb b (by simp)
    simp [surrounding] at ht
    have hx := congrArg (fun q : ℚ => (q:ℝ)) ht.1
    have hy := congrArg (fun q : ℚ => (q:ℝ)) ht.2
    apply diameter_minimum h hr ht' _ _ hra htb _ _ hrim
    · simp [point, Report.disk, dx] at hx ⊢
      linarith
    · simp [point, Report.disk, dy] at hy ⊢
      linarith
  | [a,b,c] =>
    have ha := hb a (by simp)
    have hb' := hb b (by simp)
    have hc := hb c (by simp)
    apply support_minimum h (boundary rs d.disk) (fun _ hz => hz)
    simp [surrounding] at ht
    rcases ht with ⟨hab,hbc,hca⟩ | ⟨hab,hbc,hca⟩
    · apply triangle ha hb' hc <;> rw [cast_cross] <;> assumption_mod_cast
    · apply triangle hc hb' ha <;> apply swap <;> rw [cast_cross] <;> assumption_mod_cast
  | [] | [_] | _::_::_::_::_ => simp [surrounding] at ht

/-- An accepted rational certificate minimizes over all real disks. -/
theorem certificate_sound {rs : List Grid} {d : Report} (ok : certificate rs d = true) :
    IsMinimumDisk d.disk rs := by
  simp only [certificate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.contains_iff_mem, beq_iff_eq] at ok
  obtain ⟨⟨⟨_,all⟩,rim⟩,test⟩ := ok
  refine witnesses ?_ ?_ test
  · apply covers_iff_corners.mpr
    intro r hr z hz
    obtain ⟨p,hp,rfl⟩ := (corner_iff _ _).mp hz
    rw [cast_sq]
    change _ ≤ (q d.r2 : ℝ)
    exact_mod_cast all p (List.mem_flatMap.mpr ⟨r,hr,hp⟩)
  · intro p hp
    obtain ⟨hm,he⟩ := rim p hp
    obtain ⟨r,hr,hrp⟩ := List.mem_flatMap.mp hm
    have hc := (corner_iff r (point p)).mpr ⟨p,hrp,rfl⟩
    exact ⟨⟨r,hr,hc.inRoom⟩, by rw [cast_sq,he]; rfl⟩

/-- Prefix certificates determine the entire ordered disk history. -/
theorem certificates_sound {rs : List Grid} {ds : List Report}
    (ok : certificates rs ds = true) : ds.map Report.disk = diskHistory rs := by
  simp only [certificates, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨hlen,h⟩ := ok
  apply List.ext_getElem (by simp [diskHistory,hlen])
  intro i hi hj
  have bound : i < ds.length := by simpa using hi
  have mem := List.getElem_mem (l := ds.zipIdx) (n := i) (by simpa using bound)
  simp only [List.getElem_zipIdx, Nat.zero_add] at mem
  have he := minimumDisk_eq (certificate_sound (h _ mem))
  simpa [diskHistory] using he.symm

end Doors.Rational
