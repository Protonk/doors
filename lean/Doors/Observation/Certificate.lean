import Doors.Arithmetic.Contact
import Doors.Observation.Diagnostic
import Doors.Observation.Recovery

namespace Doors.Certificate

open Arithmetic

/-- A rule can depend on the public squared radius parameter. It has no
access to the word, coordinates, support, visit number or evidence. -/
abbrev Policy := ℕ → Rule

def fixed (r : Rule) : Policy := fun _ => r

def corner (r : Rule) (m : ℕ) (cx cy x y : ℤ) :=
  r.read m (evidence m cx cy x y)

def room (r : Rule) (m : ℕ) (cx cy : ℤ) (p : Grid) : Option Bool := do
  let sw ← corner r m cx cy (2*p.1-1) (2*p.2-1)
  let nw ← corner r m cx cy (2*p.1-1) (2*p.2+1)
  let se ← corner r m cx cy (2*p.1+1) (2*p.2-1)
  let ne ← corner r m cx cy (2*p.1+1) (2*p.2+1)
  return sw || nw || se || ne

noncomputable section
open scoped Classical

def report (f : Policy) (d : Disk) (p : Grid) : Option Bool :=
  if h : ∃ v, d = eligibleDisk v then
    let v := h.choose
    room (f v.2.2) v.2.2 v.1 v.2.1 p
  else some false

/-- A skip publishes false. An unsuccessful verification has no bit. -/
def history (f : Policy) (s : List Grid) : List (Option Bool) :=
  s.zipWith (fun p d => report f d p) (diskHistory s)
end

theorem report_eligible (f : Policy) (cx cy : ℤ) (m : ℕ) (p : Grid) :
    report f (eligibleDisk (cx,cy,m)) p = room (f m) m cx cy p := by
  have h : ∃ v, eligibleDisk (cx,cy,m) = eligibleDisk v := ⟨_,rfl⟩
  have he : h.choose = (cx,cy,m) := by
    have a := h.choose_spec
    simpa [eligibleDisk, Prod.ext_iff] using
      (show eligibleDisk h.choose = eligibleDisk (cx,cy,m) from a.symm)
  rw [report,dif_pos h]
  simp only [he]

theorem at_visit (f : Policy) (s : List Grid) (i : ℕ) :
    (history f s)[i]? = s[i]?.map (report f (minimumDisk (s.take (i+1)))) := by
  rw [history,List.getElem?_zipWith]
  by_cases hi : i < s.length
  · simp [diskHistory,List.getElem?_map,List.getElem?_range hi,List.getElem?_eq_getElem hi]
  simp [List.getElem?_eq_none (le_of_not_gt hi)]

/-- A successful strict reading remains successful, and a first-pass
success cannot become a retry. -/
private def Refines (r : Rule) (a b : Option Bool) : Prop :=
  b = a ∨ (r ≠ .strict ∧ b = some false)

private theorem weaker (r : Rule) {m : ℕ} {cx cy x y : ℤ} (hm : m % 2 = 0)
    (hc : cx^2 + cy^2 ≤ (m:ℤ)) (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hd : dist4 cx cy x y ≤ 4*(m:ℤ)+2) :
    Refines r (verify m cx cy x y) (corner r m cx cy x y) := by
  rw [← strict_verify hm hc hx hy hd,corner]
  have fine := fine_pass hc hd
  generalize evidence m cx cy x y = e at *
  have go (h : Rule.strict.accept m e.first = true) : r.accept m e.first = true :=
    r.of_strict (of_decide_eq_true h)
  by_cases hr : r = .strict
  · subst r; exact .inl rfl
  by_cases ha : r.accept m e.first = true
  · exact .inr ⟨hr,if_pos ha⟩
  have hn := mt go ha
  simp [Refines,Rule.read,ha,hn,r.of_strict fine,Rule.strict.of_strict fine]

private def either (a b : Option Bool) : Option Bool := do
  let x ← a
  let y ← b
  return x || y

private theorem either_refines {r : Rule} {a b x y : Option Bool}
    (na : a ≠ none) (nb : b ≠ none) (hx : Refines r a x) (hy : Refines r b y) :
    Refines r (either a b) (either x y) := by
  obtain ⟨i,rfl⟩ := Option.ne_none_iff_exists'.mp na
  obtain ⟨j,rfl⟩ := Option.ne_none_iff_exists'.mp nb
  rcases hx with rfl | ⟨hr,rfl⟩ <;> rcases hy with rfl | ⟨hr',rfl⟩ <;>
    cases i <;> cases j <;> simp_all [Refines,either]

private theorem four {r : Rule} {a b c d x y z w : Option Bool}
    (hx : Refines r a x) (hy : Refines r b y) (hz : Refines r c z) (hw : Refines r d w)
    {bit : Bool} (h : either (either (either a b) c) d = some bit) :
    Refines r (some bit) (either (either (either x y) z) w) := by
  have ne {a b : Option Bool} (p : either a b ≠ none) : a ≠ none ∧ b ≠ none := by
    cases a <;> cases b <;> simp_all [either]
  have ⟨p,nd⟩ := ne (Option.ne_none_iff_exists'.mpr ⟨_,h⟩)
  have ⟨q,nc⟩ := ne p
  have ⟨na,nb⟩ := ne q
  rw [← h]
  exact either_refines p nd (either_refines q nc (either_refines na nb hx hy) hz) hw

private theorem room_refines {s : List Grid} {cx cy : ℤ} {m : ℕ} {p : Grid}
    (r : Rule) (hd : IsMinimumDisk (eligibleDisk (cx,cy,m)) s) (ho : (0,0) ∈ s) (hp : p ∈ s) :
    Refines r (some (eligibleRim (eligibleDisk (cx,cy,m)) p)) (room r m cx cy p) := by
  have hm := hd.radius_even (List.ne_nil_of_mem hp)
  have hc := hd.origin_bound ho
  have hb : peak4 cx cy p ≤ 4*(m:ℤ)+2 := peak_bound (hd.1 _ hp)
  unfold peak4 at hb
  have h1 := weaker r hm hc (x:=2*p.1-1) (y:=2*p.2-1) (by omega) (by omega) (by omega)
  have h2 := weaker r hm hc (x:=2*p.1-1) (y:=2*p.2+1) (by omega) (by omega) (by omega)
  have h3 := weaker r hm hc (x:=2*p.1+1) (y:=2*p.2-1) (by omega) (by omega) (by omega)
  have h4 := weaker r hm hc (x:=2*p.1+1) (y:=2*p.2+1) (by omega) (by omega) (by omega)
  have he := verifyRoom_eq hd ho hp
  simp only [verifyRoom] at he
  simp only [room]
  have h := four h1 h2 h3 h4 (bit:=eligibleRim (eligibleDisk (cx,cy,m)) p)
  simp only [either,bind_assoc,pure_bind] at h
  exact h he

private theorem report_refines {s : List Grid} {d : Disk} {p : Grid} (f : Policy)
    (hd : IsMinimumDisk d s) (ho : (0,0) ∈ s) (hp : p ∈ s) :
    ∃ m, Refines (f m) (some (eligibleRim d p)) (report f d p) := by
  by_cases h : ∃ v, d = eligibleDisk v
  · obtain ⟨⟨x,y,m⟩,rfl⟩ := h
    rw [report_eligible]
    exact ⟨m,room_refines _ hd ho hp⟩
  rw [report,dif_neg h]
  refine ⟨0,.inl ?_⟩
  have hs := retryRoom_eq hd ho hp
  rwa [retryRoom,dif_neg h] at hs

theorem interior (f : Policy) {s : List Grid} {d : Disk} {p : Grid}
    (hd : IsMinimumDisk d s) (ho : (0,0) ∈ s) (hp : p ∈ s) (hi : ¬ Rim d p) :
    report f d p = some false := by
  have hf : eligibleRim d p = false :=
    Bool.eq_false_iff.mpr (fun h => hi ((eligibleRim_iff _ _).mp h).2)
  obtain ⟨_,h|⟨_,h⟩⟩ := report_refines f hd ho hp
  · rwa [hf] at h
  · exact h

/-- At every arrival a counterfactual retry is defined. The original
strict certificate yields exactly the original retry bit. -/
theorem guaranteed (f : Policy) {s : List Grid} (ho : (0,0) ∈ s.take 1)
    (i : ℕ) (hi : i < s.length) :
    ∃ b : Bool, (history f s)[i]? = some (some b) ∧
      (b = true → (geometricFlags s)[i]? = some true) ∧
      (f = fixed .strict → (geometricFlags s)[i]? = some b) := by
  have p : s[i] ∈ s.take (i+1) :=
    List.mem_take_iff_getElem.mpr ⟨i,by omega,rfl⟩
  have o : (0,0) ∈ s.take (i+1) :=
    List.mem_of_mem_take (by simpa [List.take_take] using ho : (0,0) ∈ (s.take (i+1)).take 1)
  obtain ⟨m,h|⟨hne,h⟩⟩ := report_refines f (minimumDisk_spec _ (List.ne_nil_of_mem p)) o p
  · refine ⟨eligibleRim (minimumDisk (s.take (i+1))) s[i], ?_⟩
    rw [at_visit, geometric_at, List.getElem?_eq_getElem hi]
    simp [h]
  · refine ⟨false,?_⟩
    have no : f ≠ fixed .strict := fun e => hne (congrFun e m)
    simp [at_visit,hi,h,no]

theorem strict_history {s : List Grid} (ho : (0,0) ∈ s.take 1) :
    some (history (fixed .strict) s) = (retryFlags s).map (List.map some) := by
  rw [retryFlags_eq ho, Option.map_some,Option.some.injEq]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases h : i < s.length
  · obtain ⟨b,hb,_,hg⟩ := guaranteed (fixed .strict) ho i h
    rw [hb,hg rfl]; rfl
  simp [at_visit,geometric_at,List.getElem?_eq_none (le_of_not_gt h)]

end Doors.Certificate
