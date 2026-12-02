import Mathlib.Tactic

namespace Erdos222

/-- A natural number represented as a sum of two squares, with nonnegative coordinates. -/
def IsSumTwoSquares (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + y ^ 2

theorem isSumTwoSquares_of_int {n : ℕ} {x y : ℤ}
    (h : (n : ℤ) = x ^ 2 + y ^ 2) : IsSumTwoSquares n := by
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  have hx : ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2 := by simp [sq_abs]
  have hy : ((y.natAbs : ℕ) : ℤ) ^ 2 = y ^ 2 := by simp [sq_abs]
  exact_mod_cast (show (n : ℤ) = ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) by
    simpa [hx, hy] using h)

theorem isSumTwoSquares_iff_int (n : ℕ) :
    IsSumTwoSquares n ↔ ∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, by exact_mod_cast h⟩
  · rintro ⟨x, y, h⟩
    exact isSumTwoSquares_of_int h

/-- The parameter `u` in the first family of the paper. -/
def U0 (m : ℕ) : ℕ := m * (m + 2) / 2

/-- The first family of starting values. -/
def Q0 (m : ℕ) : ℕ := U0 m ^ 2 + m ^ 2

/-- The five families of starting values in Theorem 2 (`0 ≤ c ≤ 4`). -/
def Uc (c m : ℕ) : ℕ := (m ^ 2 + 2 * m + c) / 2

def Qc (c m : ℕ) : ℕ := Uc c m ^ 2 + m ^ 2

theorem q0_isSumTwoSquares (m : ℕ) : IsSumTwoSquares (Q0 m) := by
  exact ⟨U0 m, m, rfl⟩

theorem exists_larger_sum (q : ℕ) :
    ∃ s : ℕ, q < s ∧ IsSumTwoSquares s := by
  refine ⟨(q + 1) ^ 2, ?_, ⟨q + 1, 0, by simp⟩⟩
  nlinarith

/-- The least sum of two squares strictly greater than `q`. -/
noncomputable def nextSum (q : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_larger_sum q)

theorem nextSum_spec (q : ℕ) :
    q < nextSum q ∧ IsSumTwoSquares (nextSum q) := by
  classical
  exact Nat.find_spec (exists_larger_sum q)

theorem nextSum_le {q s : ℕ} (hqs : q < s) (hs : IsSumTwoSquares s) :
    nextSum q ≤ s := by
  classical
  exact Nat.find_min' (exists_larger_sum q) ⟨hqs, hs⟩

theorem nextSum_eq_of_no_between {q s : ℕ}
    (hqs : q < s) (hs : IsSumTwoSquares s)
    (hnone : ∀ t : ℕ, q < t → t < s → ¬ IsSumTwoSquares t) :
    nextSum q = s := by
  have hle := nextSum_le hqs hs
  have hspec := nextSum_spec q
  by_contra hne
  have hlt : nextSum q < s := by omega
  exact hnone (nextSum q) hspec.1 hlt hspec.2

theorem nextSum_gap_le {q m : ℕ}
    (h : ∃ s : ℕ, q < s ∧ s ≤ q + m ∧ IsSumTwoSquares s) :
    nextSum q - q ≤ m := by
  obtain ⟨s, hqs, hsm, hs⟩ := h
  have hle := nextSum_le hqs hs
  omega

end Erdos222
