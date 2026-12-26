import Doors.Construction.CantorHistory

namespace Doors.Cantor
noncomputable section

def bits (b : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map b

@[simp] theorem bits_length (b : ℕ → Bool) (n : ℕ) : (bits b n).length = n := by
  simp [bits]

/-- An infinite walk as a coherent family of finite prefixes. The right cap
of the finite construction starts strictly after the requested n rooms. -/
def streamRooms (b : ℕ → Bool) (n : ℕ) := (walk (bits b n)).take n

@[simp] theorem streamRooms_length (b : ℕ → Bool) (n : ℕ) :
    (streamRooms b n).length = n := by simp [streamRooms, length]; omega

theorem prefix_extension (bs cs : List Bool) (n : ℕ) (hn : n ≤ 12+4*bs.length) :
    (walk (bs ++ cs)).take n = (walk bs).take n := by
  have h : n ≤ (lead ++ joinPair 4 ++ street 4 bs).length := by
    simp [lead, joinPair]
    omega
  unfold walk
  rw [street_append, ← List.append_assoc (lead ++ _), List.append_assoc _ (street _ cs),
      List.take_append_of_le_length h, List.take_append_of_le_length h]

theorem coherent (b : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    (streamRooms b m).take n = streamRooms b n := by
  unfold streamRooms
  rw [List.take_take, min_eq_left h]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bits, List.range_add, List.map_append]
  exact prefix_extension (bits b n) _ _ (by simp; omega)

private theorem trace_take (a p : Grid) (w : List Turn) (n : ℕ) :
    trace a p (w.take n) = (trace a p w).take (n+1) := by
  induction n generalizing a p w with
  | zero => cases w <;> rfl
  | succ n ih => cases w <;> simp [trace, ih]

/-- Every nonempty finite prefix is legal with the very next room as exit. -/
theorem stream_legal (b : ℕ → Bool) (n : ℕ) (hn : 0 < n) :
    ∃ q, Legal (streamRooms b n) q ∧ streamRooms b (n+1) = streamRooms b n ++ [q] := by
  let bs := bits b (n+1)
  have bound : n < (walk bs).length := by simp [length,bs]; omega
  have next : streamRooms b n = (walk bs).take n := by
    rw [← coherent b (show n ≤ n+1 by omega)]
    simp only [streamRooms, List.take_take, min_eq_left (show n ≤ n+1 by omega)]
    rfl
  have e : streamRooms b n ++ [(walk bs)[n]] = streamRooms b (n+1) := by
    rw [next]
    exact List.take_concat_get' _ _ bound
  refine ⟨_, ⟨?_, ?_, (word bs).take n, ?_⟩, e.symm⟩
  · exact List.ne_nil_of_length_pos (by simpa using hn)
  · rw [e]
    have nd := (legal bs).2.1
    have h := nd.sublist (List.take_sublist (n+2) _)
    rw [List.take_succ_cons, List.take_append_of_le_length bound] at h
    exact h
  · rw [e]
    rw [trace_take, trace_word, List.take_append_of_le_length bound]
    rfl


/-- These are streams of finite appraisals. Index zero denotes visit one. -/
def streamHistory (b : ℕ → Bool) (i : ℕ) : Disk := minimumDisk (streamRooms b (i+1))

def streamOmit (b : ℕ → Bool) (i : ℕ) : Option Disk :=
  ((omitFirst (streamRooms b (i+1)))[i]?).join

theorem stream_constant (b c : ℕ → Bool) : streamHistory b = streamHistory c := by
  funext i
  exact forward_prefix (bs := bits b (i+1)) (cs := bits c (i+1)) (by simp) _

private theorem current (s : List Grid) (i : ℕ) (hi : i < s.length) :
    (omitFirst (s.take (i+1)))[i]? = (omitFirst s)[i]? := by
  simp only [omitFirst, omitHistory, List.length_take, List.getElem?_map,
    min_eq_left (show i+1 ≤ s.length from hi), List.getElem?_range hi,
    List.getElem?_range (show i < i+1 by omega), List.take_take, Option.map_some, min_self]

theorem stream_identity (b : ℕ → Bool) (j : ℕ) :
    (streamOmit b (12 + 4*j)).map (fun d => 2 * (d.y - 1)) =
    some (if b j then 1 else 0) := by
  let i := 12 + 4*j
  have hj : j < (bits b (i+1)).length := by rw [bits_length]; dsimp [i]; omega
  have hi : i < (walk (bits b (i+1))).length := by simp [length]; omega
  have h := omission_identity _ j hj 0 (by decide)
  have he : (bits b (i+1))[j] = b j := by simp [bits]
  simp only [he, Nat.add_zero, reportY] at h
  unfold streamOmit streamRooms
  rw [current _ _ hi]
  cases hv : (omitFirst (walk (bits b (i+1))))[i]? with
  | none =>
    rw [hv] at h
    contradiction
  | some d =>
    rw [hv] at h
    cases d <;> exact h

def streamDecode (reports : ℕ → Option Disk) (j : ℕ) : Bool :=
  ((reports (12 + 4*j)).map (fun d => decide (5/4 < d.y))).getD false

theorem stream_leftInverse : Function.LeftInverse streamDecode streamOmit := by
  intro b
  funext j
  have h := stream_identity b j
  unfold streamDecode
  cases e : streamOmit b (12+4*j) with
  | none => simp [e] at h
  | some d =>
    simp only [e, Option.map_some, Option.some.injEq] at h
    cases hb : b j <;> simp [hb] at h ⊢ <;> linarith

/-- A finite modulus for the coding and appraisal maps in the prefix
topology. A shared n-bit prefix suffices for the first n reports. -/
theorem stream_local {b c : ℕ → Bool} {n : ℕ} (same : ∀ j < n, b j = c j) :
    streamRooms b n = streamRooms c n ∧ ∀ i < n, streamOmit b i = streamOmit c i := by
  have he : bits b n = bits c n := List.map_congr_left fun j hj => same j (List.mem_range.mp hj)
  have hs : streamRooms b n = streamRooms c n := by simp [streamRooms, he]
  refine ⟨hs, ?_⟩
  intro i hi
  unfold streamOmit
  rw [← coherent b hi, ← coherent c hi, hs]

/-- Agreement through visit 13+4m suffices to recover bits 0 through m.
This gives an explicit modulus of continuity of the inverse on the image. -/
theorem stream_inverse_local {b c : ℕ → Bool} {m : ℕ}
    (h : ∀ i ≤ 12 + 4*m, streamOmit b i = streamOmit c i) :
    ∀ j ≤ m, b j = c j := by
  intro j hj
  calc
    b j = streamDecode (streamOmit b) j := by rw [stream_leftInverse b]
    _ = streamDecode (streamOmit c) j := by unfold streamDecode; rw [h _ (by omega)]
    _ = c j := by rw [stream_leftInverse c]

theorem stream_injective : Function.Injective streamOmit := stream_leftInverse.injective

theorem streamRooms_injective : Function.Injective streamRooms := by
  intro b c h
  apply stream_injective
  funext i
  unfold streamOmit
  rw [h]

end
end Doors.Cantor
