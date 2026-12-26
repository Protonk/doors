import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

namespace Doors.Results

theorem message_count {n : ℕ} {encode : (Fin n → Bool) → List Grid}
    (h : Function.Injective encode) : (Set.range encode).ncard = 2^n := by
  rw [Set.ncard_range_of_injective h, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

end Doors.Results
