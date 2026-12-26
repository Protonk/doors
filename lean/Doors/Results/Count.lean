import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi

namespace Doors.Results

theorem message_count {n : ℕ} {encode : (Fin n → Bool) → List Grid}
    (h : Function.Injective encode) : (Set.range encode).ncard = 2^n := by
  rw [Set.ncard_range_of_injective h, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Fixed-length Boolean communication without auxiliary observations. -/
theorem bits_bound {n rooms : ℕ} {send : (Fin n → Bool) → Fin rooms → Bool}
    (h : Function.Injective send) : n ≤ rooms := by
  have size := Fintype.card_le_of_injective send h
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at size
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp size

end Doors.Results
