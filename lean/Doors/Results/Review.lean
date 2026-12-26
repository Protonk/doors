import Doors.Observation.Reader
import Doors.Observation.Submission
import Doors.Results.Certificates

/-! Review a proposed pass at every write, using a trusted observation
fixed before the proposal. The strict rule governs sufficiency even when
the observation was made under a different rule. -/
namespace Doors.Submission
open Review Certificate

variable {n : ℕ}

/-- Ask for coarse at one write and fine everywhere else. -/
def probe (i : Fin n) : Message n := fun j => decide (j ≠ i)

theorem probe_iff (b : Message n) (i : Fin n) :
    sufficient b (probe i) ↔ b i = false := by
  rw [← allowed_iff]
  constructor
  · intro h
    exact Bool.eq_false_iff.mpr fun hi => by simpa [probe] using h i hi
  · intro hi j hj
    exact decide_eq_true fun e => by subst j; simp [hi] at hj

/-- One reviewer for every proposal is equivalent to one decoder for
the entire message. Neither function is given the hidden input. -/
theorem review_iff_recovery {E : Type*} (S : Message n → E) :
    Reviews S sufficient ↔ Recovers S := by
  constructor
  · rintro ⟨test,h⟩
    refine ⟨fun e i => !(test e (probe i)), ?_⟩
    intro b
    funext i
    have eq := (h b (probe i)).trans (probe_iff b i)
    cases t : test (S b) (probe i) <;> cases bit : b i <;> simp [t,bit] at eq ⊢
  · rintro ⟨decode,h⟩
    refine ⟨fun e y => decide (∀ i, decode e i = true → y i = true), ?_⟩
    intro b y
    rw [decide_eq_true_eq,h]
    exact allowed_iff b y

/-- One strict retry bit per arrival is enough to review any pass string. -/
theorem strict_reviews (n : ℕ) :
    Reviews (fun b : Message n => (retryFlags (flagWalk (List.ofFn b))).getD []) sufficient := by
  rw [review_iff_recovery]
  refine ⟨fun flags i => flags[41+28*i.val]?.getD false, ?_⟩
  intro b
  funext i
  have bit := Results.recovery_bit (List.ofFn b) i.val (by simp)
  rw [Results.recovery_success] at bit
  simpa [Results.recovery_success] using congrArg (fun a : Option Bool => a.getD false) bit

/-- Complete replay, including the non-writing visits and any skips. -/
noncomputable def transcript (f : Policy) (b : Message n) :=
  history f (flagWalk (List.ofFn b))

/-- A fixed proposal can be checked on all messages precisely when
it uses fine at every position hidden by the trusted record. -/
theorem reviewable_iff (f : Policy) (y : Message n) :
    Reviewable (transcript f) sufficient y ↔
      ∀ i : Fin n, passes f i = false → y i = true := by
  constructor
  · rintro ⟨test,h⟩ i hi
    let z : Message n := fun _ => false
    let one : Message n := fun j => decide (j = i)
    have same : transcript f z = transcript f one := by
      apply (Results.certificate_projection f (by simp)).mpr
      intro j hj seen
      have ne : j ≠ i.val := by rintro rfl; simp [hi] at seen
      simp only [List.getElem?_ofFn]
      simp [z,one,Fin.ext_iff,ne]
    have yes := (h z).mpr ((allowed_iff z y).mp (by simp [allowed,z]))
    rw [same] at yes
    exact (allowed_iff one y).mpr ((h one).mp yes) i (by simp [one])
  · intro fine
    refine ⟨fun xs => decide (∀ i : Fin n,
      xs[41+28*i.val]? = some (some true) → y i = true), ?_⟩
    intro b
    rw [decide_eq_true_eq,← allowed_iff]
    have read (i : Fin n) : (transcript f b)[41+28*i.val]? =
        some (some (b i && passes f i)) := by
      simpa [transcript,flagPadded,flagPad] using
        sample f (List.ofFn b) 0 i.val (by simp)
    constructor
    · intro ok i hb
      cases hi : passes f i
      · exact fine i hi
      · exact ok i (by simp [read,hb,hi])
    · intro ok i hit
      rw [read] at hit
      simp at hit
      exact ok i hit.1

/-- Count the proposals that can be judged for every possible message. -/
theorem reviewable_count (f : Policy) (n : ℕ) :
    {y : Message n | Reviewable (transcript f) sufficient y}.ncard =
      2 ^ Fintype.card {i : Fin n // passes f i = true} := by
  let J := Finset.univ.filter fun i : Fin n => passes f i = true
  have eq : {y : Message n | Reviewable (transcript f) sufficient y} =
      cell J (fun _ => true) := by
    ext y
    simp [cell,reviewable_iff,J]
  rw [eq,cell_size]
  simp [J,Fintype.card_subtype]

def hidden (f : Policy) (n : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => passes f i = true)ᶜ

/-- Exactly the range of the attaining policy with the hidden writes designated. -/
theorem reviewable_range (f : Policy) (n : ℕ) :
    {y : Message n | Reviewable (transcript f) sufficient y} =
      Set.range (promote (hidden f n)) := by
  ext y
  rw [Set.mem_ofPred_eq,reviewable_iff]
  constructor
  · intro h
    refine ⟨y,?_⟩
    funext i
    by_cases hi : passes f i = false
    · simp [promote,hidden,hi,h i hi]
    · simp [promote,hidden,hi]
  · rintro ⟨b,rfl⟩ i hi
    simp [promote,hidden,hi]

/-- A sender required to use only reviewable proposals must pay for
each hidden coordinate on the zero message. Promotion attains that cost. -/
theorem reviewable_budget (f : Policy) (n t : ℕ) :
    (∃ send : Message n → Message n, Budget t send ∧
      ∀ b, Reviewable (transcript f) sufficient (send b)) ↔
      n - Fintype.card {i : Fin n // passes f i = true} ≤ t := by
  have card : (hidden f n).card =
      n - Fintype.card {i : Fin n // passes f i = true} := by
    rw [hidden,Finset.card_compl]
    simp [Fintype.card_subtype]
  rw [← card]
  constructor
  · rintro ⟨send,h,review⟩
    let z : Message n := fun _ => false
    refine le_trans ?_ (h z).2
    rw [count_extra]
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,?_⟩
    exact (reviewable_iff f _).mp (review z) i (by simpa [hidden] using hi)
  · intro ht
    refine ⟨promote (hidden f n), ?_, ?_⟩
    · intro b
      obtain ⟨ok,cost⟩ := (promote_attains (hidden f n)).1 b
      exact ⟨ok,cost.trans ht⟩
    · intro b
      change promote (hidden f n) b ∈ {y | Reviewable (transcript f) sufficient y}
      rw [reviewable_range]
      exact ⟨b,rfl⟩

end Doors.Submission
