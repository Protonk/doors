import Doors.Results.Recovery
import Mathlib.Data.Fintype.Pi

namespace Doors.Results

/-- A statement about both the path family and the information supplied to
a reader. The Boolean decoder can be fixed externally. -/
def Carries (n rooms : ℕ) (encode : (Fin n → Bool) → List Grid)
    (gate : Grid) (decode : List Bool → List Bool) : Prop :=
  (Set.range encode).ncard = 2^n ∧
  (∀ b, (encode b).length = rooms ∧ Legal (encode b) gate ∧
    (retryFlags (encode b)).map decode = some (List.ofFn b)) ∧
  (∀ b c, diskHistory (encode b) = diskHistory (encode c) ∧
    reverseDiskHistory (encode b) = reverseDiskHistory (encode c) ∧
    (retryFlags (encode b)).map stickyHistory = (retryFlags (encode c)).map stickyHistory)

theorem message_count {n : ℕ} {encode : (Fin n → Bool) → List Grid}
    (h : Function.Injective encode) : (Set.range encode).ncard = 2^n := by
  rw [Set.ncard_range_of_injective h, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

theorem recovery (n : ℕ) (hn : 0 < n) :
    Carries n (44*n+30) (fun b => flagWalk (List.ofFn b)) (1,-3) decodeFlags := by
  have h (b : Fin n → Bool) : List.ofFn b ≠ [] :=
    List.ne_nil_of_length_pos (by simpa)
  refine ⟨message_count (recovery_injective.comp List.ofFn_injective),?_,?_⟩
  · intro b
    exact ⟨by rw [recovery_length (h b),List.length_ofFn],recovery_legal (h b),
      recovery_read_clear (h b)⟩
  · intro b c
    have l : (List.ofFn b).length = (List.ofFn c).length := by simp
    exact ⟨recovery_forward l,recovery_reverse l,recovery_sticky (h b) l⟩

theorem padded (n k : ℕ) (hn : 2 ≤ n) :
    Carries n (44*n+30+k) (fun b => flagPadded (List.ofFn b) k) (padGate k) (decodeN n) := by
  have h (b : Fin n → Bool) : List.ofFn b ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; omega)
  refine ⟨message_count ((Flag.padded_injective k).comp List.ofFn_injective),?_,?_⟩
  · intro b
    refine ⟨by rw [flagPadded_length (h b),List.length_ofFn],flagPadded_legal (h b) k,?_⟩
    simpa only [List.length_ofFn] using Flag.read_clear (List.ofFn b) k
  · intro b c
    have l : (List.ofFn b).length = (List.ofFn c).length := by simp
    obtain ⟨f,r⟩ := Flag.histories (k := k) l (.inr (by simpa))
    refine ⟨f,r,?_⟩
    rw [retryFlags_eq (Flag.start _ _),retryFlags_eq (Flag.start _ _),
      Option.map_some,Option.map_some]
    apply congrArg some
    refine sticky_eq ?_ ((first_six _ k).trans (first_six _ k).symm) ?_
    · rw [geometric_length,geometric_length,flagPadded_length (h b),flagPadded_length (h c),l]
    · rw [← List.getElem?_take_of_lt (show 5 < 6 by decide),first_six]
      rfl

/-- Lower bound at every length. The length and schedule are public.
No optimality assertion is implicit in this construction. -/
theorem recovery_lower_bound (rooms : ℕ) (h : 118 ≤ rooms) :
    let n := (rooms-30)/44
    let k := (rooms-30)%44
    Carries n rooms (fun b => flagPadded (List.ofFn b) k) (padGate k) (decodeN n) := by
  dsimp only
  have result := padded ((rooms-30)/44) ((rooms-30)%44) (by omega)
  rwa [show 44 * ((rooms-30)/44) + 30 + (rooms-30)%44 = rooms by omega] at result

end Doors.Results
