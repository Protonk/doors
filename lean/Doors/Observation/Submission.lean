import Doors.Results.Recovery
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A separate protocol. The observer may choose any sufficient pass
at the write visits. The cost counts fine submissions beyond the first
sufficient pass, not evaluations of the frozen arithmetic. -/
namespace Doors.Submission

def unitCost (b : Bool) : ℕ := if b then 1 else 0

variable {n : ℕ}

abbrev Message (n : ℕ) := Fin n → Bool

/-- Fine is always sufficient. Coarse is sufficient exactly when
the strict outcome is false. -/
def allowed (b y : Message n) : Prop := ∀ j, b j = true → y j = true

def sufficient (b y : Message n) : Prop :=
  ∀ j : Fin n, y j = true ∨
    (retryFlags (flagWalk (List.ofFn b))).bind (fun f => f[41+28*j.val]?) = some false

theorem allowed_iff (b y : Message n) : allowed b y ↔ sufficient b y := by
  have eq (j : Fin n) := Results.recovery_bit (List.ofFn b) j.val (by simp)
  simp only [allowed,sufficient,eq,List.getElem_ofFn,Fin.eta,Option.some.injEq]
  constructor
  · intro h j
    cases e : b j
    · exact .inr rfl
    · exact .inl (h j e)
  · intro h j e
    exact (h j).resolve_right (by simp [e])

theorem constant_iff (y : Message n) :
    (∀ b, allowed b y) ↔ y = fun _ => true := by
  constructor
  · intro h
    funext j
    exact h (fun _ => true) j rfl
  · rintro rfl b i _
    rfl

def excess (b y : Message n) : ℕ :=
  ∑ i, (unitCost (y i) - unitCost (b i))

theorem worst (y : Message n) (ok : ∀ b, allowed b y) :
    (∀ b, excess b y ≤ n) ∧ excess (fun _ => false) y = n := by
  rw [(constant_iff y).mp ok]
  constructor
  · intro b
    unfold excess
    calc
      _ ≤ ∑ _i : Fin n, (1:ℕ) := Finset.sum_le_sum fun i _ => Nat.sub_le 1 (unitCost (b i))
      _ = n := by simp
  · simp [excess,unitCost]

/-- A001787. The sum counts every edge of the cube once at its lower end. -/
theorem total (n : ℕ) :
    ∑ b : Message n, excess b (fun _ => true) = n * 2^(n-1) := by
  classical
  cases n with
  | zero => simp [excess]
  | succ n =>
    let flip : Message (n+1) ≃ Message (n+1) :=
      ⟨fun b i => !(b i),fun b i => !(b i),by intro b; funext i; simp,
        by intro b; funext i; simp⟩
    let f := fun b : Message (n+1) => excess b (fun _ => true)
    have h (b) : f b + f (flip b) = n+1 := by
      unfold f excess
      rw [← Finset.sum_add_distrib]
      trans ∑ _i : Fin (n+1), (1:ℕ)
      · apply Finset.sum_congr rfl
        intro i _
        simp only [flip,Equiv.coe_fn_mk]
        cases b i <;> decide
      simp
    have eq : ∑ b, f b + ∑ b, f b = 2^(n+1)*(n+1) := by
      conv => lhs; rhs; rw [← Equiv.sum_comp flip f]
      rw [← Finset.sum_add_distrib]
      simp [h,Message]
    change (∑ b, f b) = _
    rw [Nat.succ_sub_one]
    rw [pow_succ,show 2^n * 2 * (n+1) = 2 * ((n+1) * 2^n) by ring] at eq
    omega

def Budget (t : ℕ) (send : Message n → Message n) : Prop :=
  ∀ b, allowed b (send b) ∧ excess b (send b) ≤ t

/-- All messages agreeing with b outside the specified positions. -/
def cell (J : Finset (Fin n)) (b : Message n) :=
  {c : Message n | ∀ i ∉ J, c i = b i}

theorem cell_size (J : Finset (Fin n)) (b : Message n) :
    (cell J b).ncard = 2^J.card := by
  let extend := fun (a : J → Bool) (i : Fin n) =>
    if hi : i ∈ J then a ⟨i,hi⟩ else b i
  have inj : Function.Injective extend := by
    intro a c he
    funext i
    simpa [extend,i.property] using congrFun he i
  have eq : cell J b = Set.range extend := by
    ext c
    constructor
    · intro hc
      refine ⟨fun i => c i,?_⟩
      funext i
      by_cases hi : i ∈ J
      · simp [extend,hi]
      · simp [extend,hi,hc i hi]
    · rintro ⟨a,rfl⟩ i hi
      simp [extend,hi]
  rw [eq,Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_coe]

theorem count_extra (b y : Message n) :
    excess b y = (Finset.univ.filter (fun i => b i = false ∧ y i = true)).card := by
  unfold excess
  trans ∑ i, if b i = false ∧ y i = true then (1:ℕ) else 0
  swap
  · simp [Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro i _
  cases b i <;> cases y i <;> simp [unitCost]

/-- The all-zero input limits the smallest compatible class. -/
theorem upper {t : ℕ} {send : Message n → Message n} (h : Budget t send) :
    ∃ b, {c | send c = send b}.ncard ≤ 2^t := by
  let z : Message n := fun _ => false
  let J := Finset.univ.filter fun i => z i = false ∧ send z i = true
  refine ⟨z,?_⟩
  have incl : {c | send c = send z} ⊆ cell J z := by
    intro c hc i hi
    change send c = send z at hc
    by_cases he : c i = true
    · have e := (h c).1 i he
      rw [hc] at e
      exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,e⟩))
    exact Bool.eq_false_iff.mpr he
  have cost := (h z).2
  rw [count_extra] at cost
  exact (Set.ncard_le_ncard incl).trans ((cell_size J z).le.trans
    (Nat.pow_le_pow_right (by decide) cost))

/-- Use fine on J, and the first sufficient pass elsewhere. -/
def promote (J : Finset (Fin n)) (b : Message n) : Message n :=
  fun i => if i ∈ J then true else b i

theorem promote_attains (J : Finset (Fin n)) :
    Budget J.card (promote J) ∧
    ∀ b, {c | promote J c = promote J b}.ncard = 2^J.card := by
  refine ⟨fun b => ⟨?_,?_⟩,?_⟩
  · intro i h
    simp [promote,h]
  · rw [count_extra]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_,a,b⟩ := Finset.mem_filter.mp hi
    simpa [promote,a] using b
  · intro b
    have eq : {c | promote J c = promote J b} = cell J b := by
      ext c
      constructor
      · intro e i hi
        simpa [promote,hi] using congrFun (show promote J c = promote J b from e) i
      · intro h
        change promote J c = promote J b
        funext i
        by_cases hi : i ∈ J
        · simp [promote,hi]
        · simp [promote,hi,h i hi]
    rw [eq,cell_size]

/-- Always using fine at a fixed set of t writes attains the bound
simultaneously on every input. -/
theorem attain (t : ℕ) (ht : t ≤ n) :
    ∃ send : Message n → Message n, Budget t send ∧
      ∀ b, {c | send c = send b}.ncard = 2^t := by
  obtain ⟨J,_,card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ (α := Fin n)) (show t ≤ _ by simpa using ht)
  exact ⟨promote J, card ▸ promote_attains J⟩

end Doors.Submission
