import Erdos222.Theorem2Base
import Erdos222.Theorem1
import Erdos222.OffFamily

set_option linter.style.header false

namespace Erdos222

theorem qSeq_covers_unique {s : ℕ} (hs : IsSumTwoSquares s) :
    ∃! k : ℕ, qSeq k = s := by
  obtain ⟨k, hk⟩ := qSeq_covers hs
  refine ⟨k, hk, ?_⟩
  intro j hj
  exact qSeq_strictMono.injective (hj.trans hk.symm)

theorem phi_pow_four (n : ℕ) : Phi n ^ 4 = 64 * (n : ℝ) := by
  have hr : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) := by
    simpa [one_div] using
      (Real.rpow_inv_natCast_pow (x := (n : ℝ)) (n := 4)
        (by positivity) (by norm_num))
  have hs : (Real.sqrt (2 : ℝ)) ^ 4 = 4 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [sq_nonneg (Real.sqrt (2 : ℝ))]
  unfold Phi
  rw [mul_pow, mul_pow, hr, hs]
  ring

/-- A uniform polynomial upper bound for all five exceptional families. -/
theorem qc_quartic_upper {c m : ℕ} (hc : c ≤ 4) (hm : 0 < m) :
    4 * ((Qc c m + 1 : ℕ) : ℝ) ≤
      ((m : ℝ) + 1) ^ 4 + 41 * (m : ℝ) ^ 2 := by
  have hdivNat : 2 * Uc c m ≤ m ^ 2 + 2 * m + c := by
    unfold Uc
    omega
  have hdiv : 2 * (Uc c m : ℝ) ≤ (m : ℝ) ^ 2 + 2 * (m : ℝ) + (c : ℝ) := by
    exact_mod_cast hdivNat
  have hcReal : (c : ℝ) ≤ 4 := by exact_mod_cast hc
  have hmReal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let t : ℝ := m
  let u : ℝ := Uc c m
  let B : ℝ := t ^ 2 + 2 * t + 4
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hB : 2 * u ≤ B := by dsimp [u, B, t]; linarith
  have hprod : 0 ≤ (B - 2 * u) * (B + 2 * u) :=
    mul_nonneg (by linarith) (by dsimp [B]; positivity)
  have hslack : 0 ≤ (t - 1) * (31 * t + 19) :=
    mul_nonneg (by dsimp [t]; linarith) (by positivity)
  have hmain : 4 * (u ^ 2 + t ^ 2 + 1) ≤ (t + 1) ^ 4 + 41 * t ^ 2 := by
    dsimp [B] at hprod
    nlinarith [hprod, hslack]
  simpa only [Qc, Nat.cast_add, Nat.cast_pow, Nat.cast_one, u, t] using hmain

/-- The uniform `O(m⁻¹)` estimate needed for the necessary direction,
expressed as an explicit eventual inequality. -/
theorem phi_family_upper_eventually {A : ℝ} (hA : 2 < A) :
    ∃ M : ℕ, ∀ c m : ℕ, c ≤ 4 → 0 < m → M ≤ m →
      Phi (Qc c m + 1) < 2 * (m : ℝ) + A := by
  let δ : ℝ := A / 2 - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (41 / δ)
  refine ⟨M, ?_⟩
  intro c m hc hm hmM
  let t : ℝ := m
  have ht : 1 ≤ t := by dsimp [t]; exact_mod_cast hm
  have hmMReal : (M : ℝ) ≤ t := by dsimp [t]; exact_mod_cast hmM
  have hMt : 41 / δ < t := lt_of_lt_of_le hM hmMReal
  have hδt : 41 < δ * t := by
    have h := (div_lt_iff₀ hδ).mp hMt
    nlinarith
  have ht2 : 0 < t ^ 2 := by positivity
  have hδcube : 41 * t ^ 2 < δ * t ^ 3 := by
    have hprod : 0 < (δ * t - 41) * t ^ 2 :=
      mul_pos (by linarith) ht2
    nlinarith [hprod]
  have hcub : t ^ 3 ≤ (t + 1) ^ 3 := by nlinarith [sq_nonneg t]
  have hquart : (t + 1) ^ 4 + 4 * δ * t ^ 3 ≤ (t + 1 + δ) ^ 4 := by
    have h1 : 0 ≤ 4 * δ * ((t + 1) ^ 3 - t ^ 3) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hcub)
    have h2 : 0 ≤ δ ^ 2 * (6 * (t + 1) ^ 2 + 4 * δ * (t + 1) + δ ^ 2) := by
      positivity
    nlinarith [h1, h2]
  have hQ := qc_quartic_upper hc hm
  change 4 * ((Qc c m + 1 : ℕ) : ℝ) ≤ (t + 1) ^ 4 + 41 * t ^ 2 at hQ
  have hF : 4 * ((Qc c m + 1 : ℕ) : ℝ) < (t + 1 + δ) ^ 4 := by
    nlinarith [hQ, hδcube, hquart]
  have hfour := phi_pow_four (Qc c m + 1)
  have htarget : 2 * t + A = 2 * (t + 1 + δ) := by dsimp [δ]; ring
  have hfourlt : Phi (Qc c m + 1) ^ 4 < (2 * t + A) ^ 4 := by
    rw [hfour, htarget]
    nlinarith [hF]
  have hnonneg : 0 ≤ 2 * t + A := by linarith
  exact lt_of_pow_lt_pow_left₀ 4 hnonneg hfourlt

/-- When `m` and `c` have the same parity, `u_c(m)` is exactly the
half-integer expression in the paper. -/
theorem uc_exact_of_parity {c m : ℕ} (hpar : m % 2 = c % 2) :
    2 * Uc c m = m ^ 2 + 2 * m + c := by
  have hsqmod : m ^ 2 % 2 = m % 2 := by
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;>
      simp [pow_two, Nat.mul_mod, h]
  have hnumMod : (m ^ 2 + 2 * m + c) % 2 = 0 := by omega
  unfold Uc
  omega

/-- Every admissible exceptional-family point lies strictly beyond the
fourth-power comparison threshold used in the sufficient direction. -/
theorem phi_family_lower {c m : ℕ} (hpar : m % 2 = c % 2) :
    2 * (m : ℝ) + 2 < Phi (Qc c m + 1) := by
  have huNat := uc_exact_of_parity hpar
  have hu : 2 * (Uc c m : ℝ) =
      (m : ℝ) ^ 2 + 2 * (m : ℝ) + (c : ℝ) := by
    exact_mod_cast huNat
  have hu2 := congrArg (fun x : ℝ => x ^ 2) hu
  let t : ℝ := m
  let v : ℝ := Uc c m
  let d : ℝ := c
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hpos : 0 ≤ 2 * (t - 1) ^ 2 + 2 * d * (t ^ 2 + 2 * t) + d ^ 2 := by
    positivity
  have hF : (t + 1) ^ 4 < 4 * (v ^ 2 + t ^ 2 + 1) := by
    dsimp [t, v, d] at hu2 hpos ⊢
    nlinarith [hu2, hpos]
  have hfour := phi_pow_four (Qc c m + 1)
  have hpow : (2 * t + 2) ^ 4 < Phi (Qc c m + 1) ^ 4 := by
    dsimp [t, v] at hF ⊢
    rw [hfour]
    dsimp [Qc]
    push_cast
    nlinarith [hF]
  have hPhiNonneg : 0 ≤ Phi (Qc c m + 1) := by
    unfold Phi
    positivity
  exact lt_of_pow_lt_pow_left₀ 4 hPhiNonneg hpow

/-- The necessary implication of Theorem 2. It needs only `A > 2`; the
upper restriction `A ≤ 8/3` is used in the converse implication. -/
theorem globalBound_implies_fiveFamilyCondition {A : ℝ}
    (hA : 2 < A) (hGlobal : GlobalBound A) : FiveFamilyCondition := by
  obtain ⟨N, hN⟩ := (globalBound_iff_eventuallyNextBound A).mp hGlobal
  obtain ⟨Mphi, hphi⟩ := phi_family_upper_eventually hA
  refine ⟨max N Mphi, ?_⟩
  intro c m hc hm _hpar hmMax
  have hmN : N ≤ m := (le_max_left N Mphi).trans hmMax
  have hmPhi : Mphi ≤ m := (le_max_right N Mphi).trans hmMax
  have hm2 : m ≤ m ^ 2 := by
    calc
      m = m * 1 := by omega
      _ ≤ m * m := Nat.mul_le_mul_left m (by omega)
      _ = m ^ 2 := by ring
  have hmq : m ≤ Qc c m := by
    unfold Qc
    omega
  have hqN : N ≤ Qc c m := hmN.trans hmq
  have hgap := hN (Qc c m) hqN (qc_isSumTwoSquares c m)
  have hphibound := hphi c m hc hm hmPhi
  have hgapReal : ((nextSum (Qc c m) - Qc c m : ℕ) : ℝ) <
      2 * (m : ℝ) + 1 := by linarith
  have hgapNat : nextSum (Qc c m) - Qc c m ≤ 2 * m := by
    have hlt : nextSum (Qc c m) - Qc c m < 2 * m + 1 := by
      exact_mod_cast hgapReal
    omega
  exact (shortInterval_iff_gap_le c m).2 hgapNat

/-- The finitely many exceptional-family points with `m < M` have a
common numerical upper bound. -/
theorem small_family_bound (M : ℕ) :
    ∃ N : ℕ, ∀ c m : ℕ, c ≤ 4 → m < M → Qc c m < N := by
  let F : Finset ℕ :=
    (Finset.range 5).biUnion (fun c => (Finset.range M).image (Qc c))
  refine ⟨F.sup id + 1, ?_⟩
  intro c m hc hm
  have hmem : Qc c m ∈ F := by
    simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨c, by omega, m, hm, rfl⟩
  have hle : Qc c m ≤ F.sup id := Finset.le_sup (f := id) hmem
  omega

/-- The sufficient implication, with the off-family estimate from the
geometric case analysis stated as an explicit hypothesis. -/
theorem fiveFamilyCondition_implies_globalBound_of_offFamily {A : ℝ}
    (hAupper : A ≤ (8 : ℝ) / 3)
    (hOff : ∃ N : ℕ, ∀ q ≥ N, IsSumTwoSquares q →
      (∀ c m : ℕ, c ≤ 4 → 0 < m → m % 2 = c % 2 → q ≠ Qc c m) →
      ((nextSum q - q : ℕ) : ℝ) < Phi (q + 1) - (5 : ℝ) / 3)
    (hFamily : FiveFamilyCondition) : GlobalBound A := by
  obtain ⟨M, hFamily⟩ := hFamily
  obtain ⟨Noff, hOff⟩ := hOff
  obtain ⟨Nsmall, hSmall⟩ := small_family_bound M
  apply (globalBound_iff_eventuallyNextBound A).mpr
  refine ⟨max Noff Nsmall, ?_⟩
  intro q hq hqsum
  by_cases hex : ∃ c m : ℕ,
      c ≤ 4 ∧ 0 < m ∧ m % 2 = c % 2 ∧ q = Qc c m
  · obtain ⟨c, m, hc, hm, hpar, rfl⟩ := hex
    have hmM : M ≤ m := by
      by_contra hnot
      have hlt : m < M := by omega
      have hQlt := hSmall c m hc hlt
      have hNsmall : Nsmall ≤ Qc c m := (le_max_right Noff Nsmall).trans hq
      omega
    have hgap := (shortInterval_iff_gap_le c m).mp
      (hFamily c m hc hm hpar hmM)
    have hgapReal : ((nextSum (Qc c m) - Qc c m : ℕ) : ℝ) ≤
        2 * (m : ℝ) := by exact_mod_cast hgap
    have hphi := phi_family_lower hpar
    linarith
  · have hne : ∀ c m : ℕ, c ≤ 4 → 0 < m →
        m % 2 = c % 2 → q ≠ Qc c m := by
      intro c m hc hm hpar heq
      exact hex ⟨c, m, hc, hm, hpar, heq⟩
    have hoff := hOff q ((le_max_left Noff Nsmall).trans hq) hqsum hne
    linarith

theorem qc_zero_eq_q0 (m : ℕ) : Qc 0 m = Q0 m := by
  have hu : Uc 0 m = U0 m := by
    simp only [Uc, U0]
    congr 1
    ring
  simp [Qc, Q0, hu]

/-- Theorem 1 settles the `c = 0` short-interval condition for every
admissible parameter `m ≥ 4`, with the stronger `m` bound. -/
theorem theorem1_czero_shortInterval (m : ℕ) (hm : Even m) (hm4 : 4 ≤ m) :
    ShortInterval 0 m := by
  obtain ⟨s, hlo, hhi, hs⟩ := theorem1_strong m hm hm4
  refine ⟨s, hs, ?_, ?_⟩
  · simpa only [qc_zero_eq_q0] using hlo
  · rw [qc_zero_eq_q0]
    omega

/-- The exact two-way reduction in Theorem 2, conditional only on the
separately stated off-family geometric estimate. -/
theorem theorem2_equivalence_of_offFamily {A : ℝ}
    (hAlower : 2 < A) (hAupper : A ≤ (8 : ℝ) / 3)
    (hOff : ∃ N : ℕ, ∀ q ≥ N, IsSumTwoSquares q →
      (∀ c m : ℕ, c ≤ 4 → 0 < m → m % 2 = c % 2 → q ≠ Qc c m) →
      ((nextSum q - q : ℕ) : ℝ) < Phi (q + 1) - (5 : ℝ) / 3) :
    GlobalBound A ↔ FiveFamilyCondition := by
  constructor
  · exact globalBound_implies_fiveFamilyCondition hAlower
  · exact fiveFamilyCondition_implies_globalBound_of_offFamily hAupper hOff

/-- Theorem 2: for every fixed real `2 < A ≤ 8/3`, the eventual global
gap bound is equivalent to one common short-interval threshold for all five
families. -/
theorem theorem2_equivalence {A : ℝ}
    (hAlower : 2 < A) (hAupper : A ≤ (8 : ℝ) / 3) :
    GlobalBound A ↔ FiveFamilyCondition :=
  theorem2_equivalence_of_offFamily hAlower hAupper offFamily_gap_bound

end Erdos222
