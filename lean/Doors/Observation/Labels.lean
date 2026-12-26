import Doors.Observation.Fork
import Doors.Walk.Word
import Doors.Observation.Reader

/-! Compare review of a submitted disk series with reconstruction from
a truthful series. The proffered centers and radii need not be minima. -/
namespace Doors.Review
open Rational Observation.Fork
noncomputable section

def ordered (d : Disk) (p : Grid) : List ℝ :=
  (corners2 p).map fun a => sqDist (point a) d.center

theorem labelled (d : Disk) : Function.Injective (ordered d) := by
  intro p q h
  simp only [ordered, corners2, List.map_cons, List.map_nil, List.cons.injEq] at h
  obtain ⟨sw,nw,se,_⟩ := h
  simp only [sqDist,point] at sw nw se
  push_cast at sw nw se
  apply Prod.ext
  · have : (p.1:ℝ) = q.1 := by linarith
    exact_mod_cast this
  · have : (p.2:ℝ) = q.2 := by linarith
    exact_mod_cast this

abbrev Record := List (Disk × Multiset ℝ × Option Bool)

def record (rs : List Grid) (ds : List Report) : Record :=
  List.zipWith (fun p d => (d.disk, (ordered d.disk p : Multiset ℝ), checkRoom d p)) rs ds

abbrev Signed := List (Disk × List ℝ × Option Bool)

def full (rs : List Grid) (ds : List Report) : Signed :=
  List.zipWith (fun p d => (d.disk, ordered d.disk p, checkRoom d p)) rs ds

def forget (xs : Signed) : Record := xs.map fun (d,xs,v) => (d, (xs : Multiset ℝ), v)

theorem forget_eq (rs : List Grid) (ds : List Report) :
    forget (full rs ds) = record rs ds := by
  induction rs generalizing ds with
  | nil => rfl
  | cons p rs ih =>
    cases ds with
    | nil => rfl
    | cons d ds => exact congrArg (List.cons _) (ih ds)

/-- A mathematical reader, with no access to the supplier or gate. -/
def reconstruct (xs : Signed) : List Grid :=
  xs.map fun (d,values,_) => Function.invFun (ordered d) values

def audit (xs : Signed) : Prop := xs.map Prod.fst = diskHistory (reconstruct xs)

theorem audit_iff (rs : List Grid) (ds : List Report) (len : rs.length = ds.length) :
    reconstruct (full rs ds) = rs ∧
    (audit (full rs ds) ↔ ds.map Report.disk = diskHistory rs) := by
  have eq : reconstruct (full rs ds) = rs ∧
      (full rs ds).map Prod.fst = ds.map Report.disk := by
    induction rs generalizing ds with
    | nil => cases ds <;> simp_all [full,reconstruct]
    | cons p rs ih =>
      cases ds with
      | nil => simp at len
      | cons d ds =>
        obtain ⟨a,b⟩ := ih ds (by simpa using len)
        simp only [full,List.zipWith_cons_cons,reconstruct,List.map_cons,
          List.cons.injEq] at a b ⊢
        simp [a,b]
        exact Function.leftInverse_invFun (labelled d.disk) p
  exact ⟨eq.1,by rw [audit,eq.2,eq.1]⟩

/-- At every step the proposed disk encloses the whole prefix.
This is a promise on the examples, independent of minimality. -/
def enclosed (rs : List Grid) (ds : List Report) : Prop :=
  rs.length = ds.length ∧ ∀ i (h : i < ds.length), Covers ds[i].disk (rs.take (i+1))

private theorem enclosed_of_true {rs : List Grid} {ds : List Report}
    (correct : ds.map Report.disk = diskHistory rs) : enclosed rs ds := by
  have len := congrArg List.length correct
  simp [diskHistory] at len
  refine ⟨len.symm, fun i hi => ?_⟩
  have he : ds[i].disk = minimumDisk (rs.take (i+1)) := by
    have h := congrArg (fun l : List Disk => l[i]?) correct
    simpa [diskHistory,hi,show i < rs.length by omega] using h
  rw [he]
  exact (minimumDisk_spec _ (List.ne_nil_of_length_pos (by simp; omega))).1

private theorem both_cover : enclosed (rooms (-2,0)) submitted := by
  have earlier := enclosed_of_true (certificates_sound fork.2.2.2.2.2.1)
  refine ⟨rfl,fun i hi => ?_⟩
  change i < 5 at hi
  have old := earlier.2 i hi
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega with rfl|rfl|rfl|rfl|rfl
  · exact old
  · exact old
  · exact old
  · exact old
  · change Covers candidate.disk (rooms (-2,0))
    intro p hp
    simp only [rooms,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;>
      norm_num [far,candidate,Report.disk,q,abs_of_neg,abs_of_pos]

private theorem indistinguishable :
    record (rooms (-2,-2)) submitted = record (rooms (-2,0)) submitted := by
  have he : (ordered candidate.disk (-2,-2) : Multiset ℝ) =
      (ordered candidate.disk (-2,0) : Multiset ℝ) := by
    apply Multiset.coe_eq_coe.mpr
    norm_num [ordered,corners2,sqDist,point,Disk.center,candidate,Report.disk,q]
    exact (List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))
  have hb : checkRoom candidate (-2,-2) = checkRoom candidate (-2,0) := by decide +kernel
  simp only [record, rooms, submitted, initialReports,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,he,hb]

/-- False selects LLRLR, true selects LLRRL. Select the actual walk and
the source of a submitted disk history independently. -/
def pairRooms (b : Bool) := if b then rooms (-2,0) else rooms (-2,-2)
def pairReports (b : Bool) := if b then initialReports ++ [fourth] else submitted

theorem pair_correct (b : Bool) :
    (pairReports b).map Report.disk = diskHistory (pairRooms b) := by
  obtain ⟨_,_,_,_,a,c,_⟩ := fork
  cases b
  · exact certificates_sound a
  · exact certificates_sound c

/-- Ordered fifth-room distances in the three transactions. The second
truthful submission skips the check at the last visit. The other two
retry vectors are computed in Observation.Fork.fork. -/
theorem pair_table :
    ordered candidate.disk (-2,-2) = [9/2,5/2,5/2,1/2] ∧
    ordered fourth.disk (-2,0) = [9/4,13/4,1/4,5/4] ∧
    ordered candidate.disk (-2,0) = [5/2,9/2,1/2,5/2] ∧
    List.zipWith checkRoom (pairReports true) (pairRooms true) =
      List.replicate 5 (some false) := by
  refine ⟨?_,?_,?_,?_⟩
  case refine_4 => decide +kernel
  all_goals norm_num [ordered,sqDist,corners2,point,Disk.center,candidate,fourth,Report.disk,q]

/-- On truthful submissions the last retry bit alone identifies the walk. -/
theorem pair_recovers :
    Recovers (fun b => record (pairRooms b) (pairReports b)) := by
  refine ⟨fun xs => !((xs[4]?).bind (fun x => x.2.2)).getD false, ?_⟩
  intro b
  cases b
  · change (!((checkRoom candidate (-2,-2)).getD false)) = false
    decide +kernel
  · change (!((checkRoom fourth (-2,0)).getD false)) = true
    decide +kernel

/-- The third transaction covers the walk and agrees with the first
transaction on the whole record, although its last disk is too large. -/
theorem pair_collision :
    enclosed (pairRooms true) (pairReports false) ∧
    record (pairRooms false) (pairReports false) =
      record (pairRooms true) (pairReports false) ∧
    (pairReports false).map Report.disk ≠ diskHistory (pairRooms true) := by
  refine ⟨both_cover, indistinguishable, ?_⟩
  intro fake
  have eq := congrArg (fun s : List Disk => s[4]?) (fake.trans (pair_correct true).symm)
  change some candidate.disk = some fourth.disk at eq
  have bad := congrArg Disk.r2 (Option.some.inj eq)
  exact (show fourth.disk.r2 < candidate.disk.r2 by norm_num [fourth,candidate,Report.disk,q]).ne bad.symm

/-- Even if both the walk and the proposed history come from this pair,
no test of the unlabelled record works on all covered submissions. -/
theorem no_pair_audit :
    ¬ ∃ test : Record → Prop, ∀ b y : Bool, enclosed (pairRooms b) (pairReports y) →
      (test (record (pairRooms b) (pairReports y)) ↔
        (pairReports y).map Report.disk = diskHistory (pairRooms b)) := by
  rintro ⟨test,h⟩
  obtain ⟨cover,eq,bad⟩ := pair_collision
  have yes := (h false false (enclosed_of_true (pair_correct false))).mpr (pair_correct false)
  rw [eq] at yes
  exact bad ((h true false cover).mp yes)

/-- The public input consists of disk, multiset of squared distances
and strict check outcome at each visit. Even on five-room legal walks
under a coverage promise, no predicate of this record recognizes exactly
the true minimum-disk histories. -/
theorem no_audit :
    ¬ ∃ test : Record → Prop, ∀ w : List Turn, Valid w → w.length = 5 →
      ∀ ds : List Report, enclosed (wordRooms w) ds →
      (test (record (wordRooms w) ds) ↔ ds.map Report.disk = diskHistory (wordRooms w)) := by
  rintro ⟨test,h⟩
  refine no_pair_audit ⟨test, ?_⟩
  obtain ⟨a,_,b,_⟩ := fork
  intro i j
  cases i
  · exact h _ a rfl (pairReports j)
  · exact h _ b rfl (pairReports j)

end
end Doors.Review
