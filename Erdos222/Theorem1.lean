import Erdos222.Defs
import Mathlib.Data.Nat.Sqrt

namespace Erdos222

private theorem twice_U0 (m : ℕ) (hm : Even m) :
    2 * U0 m = m * (m + 2) := by
  obtain ⟨k, hk⟩ := hm
  subst m
  simp only [U0]
  have h : (k + k) * (k + k + 2) = 2 * (k * (k + k + 2)) := by ring
  rw [h]
  omega

private theorem lattice_identity (m u g : ℕ)
    (hu : 2 * u = m * (m + 2)) :
    ((u : ℤ) + 2 - (g : ℤ) ^ 2) ^ 2 + ((m : ℤ) * g) ^ 2 =
      (u : ℤ) ^ 2 + (m : ℤ) ^ 2 + ((m : ℤ) + 2 - (g : ℤ) ^ 2) ^ 2 := by
  have huZ : 2 * (u : ℤ) = (m : ℤ) * ((m : ℤ) + 2) := by exact_mod_cast hu
  linear_combination (2 - (g : ℤ) ^ 2) * huZ

private theorem lattice_sum (m g : ℕ) (hm : Even m) :
    IsSumTwoSquares
      (Q0 m + (((m : ℤ) + 2 - (g : ℤ) ^ 2).natAbs) ^ 2) := by
  let x : ℤ := (U0 m : ℤ) + 2 - (g : ℤ) ^ 2
  let r : ℤ := (m : ℤ) + 2 - (g : ℤ) ^ 2
  have hid := lattice_identity m (U0 m) g (twice_U0 m hm)
  have hx : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_pow_two x
  have hr : (r.natAbs : ℤ) ^ 2 = r ^ 2 := Int.natAbs_pow_two r
  refine ⟨x.natAbs, m * g, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  change ((Q0 m + r.natAbs ^ 2 : ℕ) : ℤ) =
    ((x.natAbs ^ 2 + (m * g) ^ 2 : ℕ) : ℤ)
  simp only [Q0, Nat.cast_add, Nat.cast_pow, Nat.cast_mul]
  rw [hx, hr]
  simpa [x, r] using hid.symm

private theorem nearby_square (m : ℕ) (hm4 : 4 ≤ m)
    (hnot : (Nat.sqrt (m + 2)) ^ 2 ≠ m + 2) :
    ∃ g r : ℕ, 0 < r ∧ r ^ 2 ≤ m ∧
      (((m : ℤ) + 2 - (g : ℤ) ^ 2).natAbs) = r := by
  let a := Nat.sqrt (m + 2)
  let d := m + 2 - a ^ 2
  let e := (a + 1) ^ 2 - (m + 2)
  have ha : a ^ 2 ≤ m + 2 := by simpa [a] using Nat.sqrt_le' (m + 2)
  have hb : m + 2 < (a + 1) ^ 2 := by
    simpa [a, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (m + 2)
  have had : a ^ 2 + d = m + 2 := by dsimp [d]; omega
  have hae : m + 2 + e = (a + 1) ^ 2 := by dsimp [e]; omega
  have hdpos : 0 < d := by
    dsimp [d]
    change a ^ 2 ≠ m + 2 at hnot
    omega
  have hepos : 0 < e := by dsimp [e]; omega
  have hsum : d + e = 2 * a + 1 := by nlinarith [had, hae]
  let r := min d e
  have hrd : r ≤ d := min_le_left d e
  have hre : r ≤ e := min_le_right d e
  have hrpos : 0 < r := by simp [r, hdpos, hepos]
  have hra : r ≤ a := by omega
  have hrr : r ^ 2 ≤ a ^ 2 := by
    have hh := Nat.mul_self_le_mul_self hra
    nlinarith
  have hrm : r ^ 2 ≤ m := by
    have hbound : r ^ 2 + r ≤ m + 2 := by omega
    by_cases h1 : r = 1
    · subst r; nlinarith
    · have hr2 : 2 ≤ r := by omega
      omega
  by_cases hde : d ≤ e
  · have hr : r = d := min_eq_left hde
    refine ⟨a, d, hdpos, ?_, ?_⟩
    · simpa [hr] using hrm
    · have hadZ : (a : ℤ) ^ 2 + (d : ℤ) = (m : ℤ) + 2 := by
        exact_mod_cast had
      have hz : (m : ℤ) + 2 - (a : ℤ) ^ 2 = (d : ℤ) := by omega
      simp [hz]
  · have hr : r = e := min_eq_right (by omega : e ≤ d)
    refine ⟨a + 1, e, hepos, ?_, ?_⟩
    · simpa [hr] using hrm
    · have haeZ : (m : ℤ) + 2 + (e : ℤ) = ((a : ℤ) + 1) ^ 2 := by
        exact_mod_cast hae
      have hz : (m : ℤ) + 2 - ((a : ℤ) + 1) ^ 2 = -(e : ℤ) := by omega
      simp [hz]

private theorem square_shift_96 (m g : ℕ) (hm : Even m)
    (hsq : g ^ 2 = m + 2) : IsSumTwoSquares (Q0 m + 96) := by
  have hu : 2 * U0 m = m * (m + 2) := twice_U0 m hm
  have huZ : 2 * (U0 m : ℤ) = (m : ℤ) * ((m : ℤ) + 2) := by
    exact_mod_cast hu
  have hsqZ : (g : ℤ) ^ 2 = (m : ℤ) + 2 := by exact_mod_cast hsq
  apply isSumTwoSquares_of_int (x := (U0 m : ℤ) - (m : ℤ) + 8)
    (y := (g : ℤ) * ((m : ℤ) - 4))
  simp only [Q0, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination ((m : ℤ) - 8) * huZ - ((m : ℤ) - 4) ^ 2 * hsqZ

/-- Theorem 1, in its stronger short-interval form. -/
theorem theorem1_strong (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) :
    ∃ s : ℕ, Q0 m < s ∧ s ≤ Q0 m + m ∧ IsSumTwoSquares s := by
  by_cases hsq : (Nat.sqrt (m + 2)) ^ 2 = m + 2
  · by_cases hlarge : 96 ≤ m
    · refine ⟨Q0 m + 96, by omega, by omega, ?_⟩
      exact square_shift_96 m (Nat.sqrt (m + 2)) hm hsq
    · have hcases : m = 14 ∨ m = 34 ∨ m = 62 := by
        let g := Nat.sqrt (m + 2)
        have hg : g ^ 2 = m + 2 := hsq
        have hgi : g ≤ 9 := by nlinarith
        obtain ⟨k, hk⟩ := hm
        interval_cases g <;> norm_num at hg <;> omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨Q0 14 + 5, by omega, by omega, ?_⟩
        exact ⟨107, 36, by norm_num [Q0, U0]⟩
      · refine ⟨Q0 34 + 1, by omega, by omega, ?_⟩
        exact ⟨599, 130, by norm_num [Q0, U0]⟩
      · refine ⟨Q0 62 + 5, by omega, by omega, ?_⟩
        exact ⟨1968, 259, by norm_num [Q0, U0]⟩
  · obtain ⟨g, r, hrpos, hrm, habs⟩ := nearby_square m hm4 hsq
    refine ⟨Q0 m + r ^ 2, ?_, by omega, ?_⟩
    · have : 0 < r ^ 2 := by positivity
      omega
    · simpa [habs] using lattice_sum m g hm

/-- The explicit integral-coordinate version of the strong interval result. -/
theorem theorem1_integer_witness (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) :
    ∃ x y : ℤ, (Q0 m : ℤ) < x ^ 2 + y ^ 2 ∧
      x ^ 2 + y ^ 2 ≤ (Q0 m : ℤ) + m := by
  obtain ⟨s, hlo, hhi, x, y, hs⟩ := theorem1_strong m hm hm4
  refine ⟨x, y, ?_, ?_⟩
  · rw [hs] at hlo
    exact_mod_cast hlo
  · rw [hs] at hhi
    exact_mod_cast hhi

theorem theorem1_gap_le_m (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) :
    nextSum (Q0 m) - Q0 m ≤ m := by
  exact nextSum_gap_le (theorem1_strong m hm hm4)

theorem theorem1_gap_le_two_m (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) :
    nextSum (Q0 m) - Q0 m ≤ 2 * m := by
  have h := theorem1_gap_le_m m hm hm4
  omega

theorem theorem1_intervening (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) :
    ∃ s : ℕ, Q0 m < s ∧ s < Q0 m + 2 * m + 1 ∧ IsSumTwoSquares s := by
  obtain ⟨s, hqs, hsm, hs⟩ := theorem1_strong m hm hm4
  exact ⟨s, hqs, by omega, hs⟩

theorem classical_candidate (m : ℕ) (hm : Even m) :
    IsSumTwoSquares (Q0 m + 2 * m + 1) := by
  refine ⟨U0 m + 1, 0, ?_⟩
  have hu := twice_U0 m hm
  simp only [Q0]
  nlinarith

private theorem no_sum_between_20_25 (n : ℕ) (hlo : 20 < n) (hhi : n < 25) :
    ¬ IsSumTwoSquares n := by
  rintro ⟨x, y, h⟩
  have hx : x ≤ 4 := by nlinarith
  have hy : y ≤ 4 := by nlinarith
  interval_cases n <;> interval_cases x <;> interval_cases y <;> norm_num at h

theorem nextSum_20 : nextSum 20 = 25 := by
  apply nextSum_eq_of_no_between (by omega)
  · exact ⟨3, 4, by norm_num⟩
  · exact no_sum_between_20_25

theorem theorem1_m2 : Q0 2 = 20 ∧ nextSum (Q0 2) = 25 := by
  constructor
  · norm_num [Q0, U0]
  · simpa [Q0, U0] using nextSum_20

theorem theorem1_candidate_iff_m2 (m : ℕ) (hm : Even m) (hmpos : 0 < m) :
    nextSum (Q0 m) = Q0 m + 2 * m + 1 ↔ m = 2 := by
  constructor
  · intro h
    by_contra hne
    have hm4 : 4 ≤ m := by
      obtain ⟨k, hk⟩ := hm
      omega
    have hgap := theorem1_gap_le_two_m m hm hm4
    rw [h] at hgap
    omega
  · intro h
    subst m
    simpa [Q0, U0] using nextSum_20

end Erdos222
