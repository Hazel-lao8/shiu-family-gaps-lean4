import Erdos222.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.style.header false

namespace Erdos222

/-- The increasing enumeration of sums of two squares, starting at zero. -/
noncomputable def qSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => nextSum (qSeq k)

@[simp] theorem qSeq_zero : qSeq 0 = 0 := rfl
@[simp] theorem qSeq_succ (k : ℕ) : qSeq (k + 1) = nextSum (qSeq k) := rfl

theorem qSeq_isSumTwoSquares (k : ℕ) : IsSumTwoSquares (qSeq k) := by
  induction k with
  | zero => exact ⟨0, 0, by simp⟩
  | succ k _ => exact (nextSum_spec (qSeq k)).2

theorem qSeq_lt_succ (k : ℕ) : qSeq k < qSeq (k + 1) := by
  exact (nextSum_spec (qSeq k)).1

theorem qSeq_strictMono : StrictMono qSeq := by
  exact strictMono_nat_of_lt_succ qSeq_lt_succ

theorem index_le_qSeq (k : ℕ) : k ≤ qSeq k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h := qSeq_lt_succ k
      omega

/-- Every sum of two squares occurs in the recursive increasing enumeration. -/
theorem qSeq_covers {s : ℕ} (hs : IsSumTwoSquares s) :
    ∃ k : ℕ, qSeq k = s := by
  have hex : ∃ k : ℕ, s ≤ qSeq k := ⟨s, index_le_qSeq s⟩
  let k := Nat.find hex
  have hk : s ≤ qSeq k := Nat.find_spec hex
  by_cases hzero : k = 0
  · refine ⟨0, ?_⟩
    simp [hzero] at hk ⊢
    omega
  · obtain ⟨j, hkj⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    change Nat.find hex = j + 1 at hkj
    have hmin : ¬ s ≤ qSeq j := Nat.find_min hex (by omega)
    have hj : qSeq j < s := by omega
    have hle : qSeq (j + 1) ≤ s := by
      rw [qSeq_succ]
      exact nextSum_le hj hs
    have hge : s ≤ qSeq (j + 1) := by simpa only [← hkj] using hk
    exact ⟨j + 1, by omega⟩

theorem qSeq_eventually_iff {P : ℕ → Prop} :
    (∃ K : ℕ, ∀ k ≥ K, P (qSeq k)) ↔
      (∃ N : ℕ, ∀ s ≥ N, IsSumTwoSquares s → P s) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨qSeq K, ?_⟩
    intro s hNs hs
    obtain ⟨k, rfl⟩ := qSeq_covers hs
    have hKk : K ≤ k := by
      by_contra hnot
      have hlt : k < K := by omega
      have hstrict := qSeq_strictMono hlt
      omega
    exact hK k hKk
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    exact hN (qSeq k) (by have h := index_le_qSeq k; omega)
      (qSeq_isSumTwoSquares k)

theorem qc_isSumTwoSquares (c m : ℕ) : IsSumTwoSquares (Qc c m) := by
  exact ⟨Uc c m, m, rfl⟩

/-- A sum of two squares in the half-open interval from Theorem 2. -/
def ShortInterval (c m : ℕ) : Prop :=
  ∃ s : ℕ, IsSumTwoSquares s ∧ Qc c m < s ∧ s ≤ Qc c m + 2 * m

theorem shortInterval_iff_gap_le (c m : ℕ) :
    ShortInterval c m ↔ nextSum (Qc c m) - Qc c m ≤ 2 * m := by
  constructor
  · rintro ⟨s, hs, hlt, hle⟩
    exact nextSum_gap_le ⟨s, hlt, hle, hs⟩
  · intro h
    refine ⟨nextSum (Qc c m), (nextSum_spec _).2, (nextSum_spec _).1, ?_⟩
    have hlt := (nextSum_spec (Qc c m)).1
    omega

/-- `2√2 n^(1/4)` with a real exponent, as in the paper. -/
noncomputable def Phi (n : ℕ) : ℝ :=
  2 * Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4)

/-- The global bound stated using the increasing enumeration `qSeq`. -/
def GlobalBound (A : ℝ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    ((qSeq (k + 1) - qSeq k : ℕ) : ℝ) < Phi (qSeq k + 1) + 1 - A

/-- Equivalent formulation of the global bound using strict successors. -/
def EventuallyNextBound (A : ℝ) : Prop :=
  ∃ N : ℕ, ∀ q ≥ N, IsSumTwoSquares q →
    ((nextSum q - q : ℕ) : ℝ) < Phi (q + 1) + 1 - A

theorem globalBound_iff_eventuallyNextBound (A : ℝ) :
    GlobalBound A ↔ EventuallyNextBound A := by
  simpa only [GlobalBound, EventuallyNextBound, qSeq_succ] using
    (qSeq_eventually_iff
      (P := fun q => ((nextSum q - q : ℕ) : ℝ) < Phi (q + 1) + 1 - A))

/-- The common-`M` short-interval condition in Theorem 2. -/
def FiveFamilyCondition : Prop :=
  ∃ M : ℕ, ∀ c m : ℕ,
    c ≤ 4 → 0 < m → m % 2 = c % 2 → M ≤ m → ShortInterval c m

end Erdos222
