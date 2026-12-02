import Erdos222.Theorem2Base
import Erdos222.Theorem1
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

set_option linter.style.header false

namespace Erdos222

/-! Algebraic and numerical checks from Section 3 of the paper. -/

private theorem u0_even (k : ℕ) : U0 (2 * k) = 2 * k * (k + 1) := by
  unfold U0
  have h : 2 * (2 * k * (k + 1)) = (2 * k) * (2 * k + 2) := by ring
  omega

/-- Exact quartic expansion of the first family, with `m = 2k`. -/
theorem q0_quartic_identity (k : ℕ) :
    4 * Q0 (2 * k) = (2 * k) ^ 4 + 4 * (2 * k) ^ 3 + 8 * (2 * k) ^ 2 := by
  unfold Q0
  rw [u0_even]
  ring

private theorem q0_explicit_k (k : ℕ) :
    Q0 (2 * k) = 4 * k ^ 4 + 8 * k ^ 3 + 8 * k ^ 2 := by
  unfold Q0
  rw [u0_even]
  ring

theorem q0_ratio_formula (k : ℕ) (hk : 0 < k) :
    ((Q0 (2 * k) : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) ^ 4) =
      (1 / 4 : ℝ) + (1 / 2 : ℝ) * (k : ℝ)⁻¹ +
        (1 / 2 : ℝ) * ((k : ℝ)⁻¹) ^ 2 := by
  have hq : ((Q0 (2 * k) : ℕ) : ℝ) =
      4 * (k : ℝ) ^ 4 + 8 * (k : ℝ) ^ 3 + 8 * (k : ℝ) ^ 2 := by
    exact_mod_cast q0_explicit_k k
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  rw [hq]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

/-- Along even parameters, `Q₀(m) / m⁴ → 1/4`. -/
theorem q0_ratio_tendsto :
    Filter.Tendsto
      (fun k : ℕ => ((Q0 (2 * k) : ℕ) : ℝ) / (((2 * k : ℕ) : ℝ) ^ 4))
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have hinv : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hterm1 : Filter.Tendsto
      (fun k : ℕ => (1 / 2 : ℝ) * (k : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using hinv.const_mul (1 / 2 : ℝ)
  have hterm2 : Filter.Tendsto
      (fun k : ℕ => (1 / 2 : ℝ) * ((k : ℝ)⁻¹) ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (hinv.pow 2).const_mul (1 / 2 : ℝ)
  have hsum : Filter.Tendsto
      (fun k : ℕ => (1 / 4 : ℝ) + (1 / 2 : ℝ) * (k : ℝ)⁻¹ +
        (1 / 2 : ℝ) * ((k : ℝ)⁻¹) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
    convert ((tendsto_const_nhds (x := (1 / 4 : ℝ))).add hterm1).add hterm2 using 1;
      norm_num
  apply hsum.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  exact (q0_ratio_formula k (by omega)).symm

/-- The corresponding fourth-root ratio has the expected limit. -/
theorem q0_root_ratio_tendsto :
    Filter.Tendsto
      (fun k : ℕ => ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) /
        ((2 * k : ℕ) : ℝ))
      Filter.atTop (nhds ((1 / 4 : ℝ) ^ ((1 : ℝ) / 4))) := by
  have hlim := q0_ratio_tendsto.rpow_const
    (p := (1 : ℝ) / 4) (Or.inl (by norm_num : (1 / 4 : ℝ) ≠ 0))
  convert hlim using 1
  ext k
  have hden : ((((2 * k : ℕ) : ℝ) ^ 4) ^ ((1 : ℝ) / 4)) =
      ((2 * k : ℕ) : ℝ) := by
    simpa [one_div] using
      (Real.pow_rpow_inv_natCast (x := ((2 * k : ℕ) : ℝ)) (n := 4)
        (by positivity) (by norm_num))
  rw [Real.div_rpow (by positivity) (by positivity), hden]

private theorem quarter_root_eq_inv_sqrt_two :
    (1 / 4 : ℝ) ^ ((1 : ℝ) / 4) = 1 / Real.sqrt 2 := by
  have hs : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
  have hp : (1 / Real.sqrt (2 : ℝ)) ^ 4 = (1 / 4 : ℝ) := by
    field_simp
    nlinarith [hs]
  calc
    (1 / 4 : ℝ) ^ ((1 : ℝ) / 4) =
        ((1 / Real.sqrt 2) ^ 4) ^ ((1 : ℝ) / 4) := by rw [hp]
    _ = 1 / Real.sqrt 2 := by
      simpa [one_div] using
        (Real.pow_rpow_inv_natCast (x := 1 / Real.sqrt (2 : ℝ)) (n := 4)
          (by positivity) (by norm_num))

theorem q0_root_ratio_tendsto_sqrt :
    Filter.Tendsto
      (fun k : ℕ => ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) /
        ((2 * k : ℕ) : ℝ))
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
  simpa only [quarter_root_eq_inv_sqrt_two] using q0_root_ratio_tendsto

/-- The new gap bound `m` has normalized size `√2` along this family. -/
theorem m_over_root_q0_tendsto :
    Filter.Tendsto
      (fun k : ℕ => ((2 * k : ℕ) : ℝ) /
        ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4))
      Filter.atTop (nhds (Real.sqrt 2)) := by
  have h0 : (1 / Real.sqrt (2 : ℝ)) ≠ 0 := by positivity
  have h := q0_root_ratio_tendsto_sqrt.inv₀ h0
  simpa only [inv_div, one_div, inv_inv] using h

/-- The classical candidate gap `2m+1` has normalized size `2√2`. -/
theorem classical_gap_ratio_tendsto :
    Filter.Tendsto
      (fun k : ℕ => (2 * ((2 * k : ℕ) : ℝ) + 1) /
        ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4))
      Filter.atTop (nhds (2 * Real.sqrt 2)) := by
  have hinv : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hcoef : Filter.Tendsto
      (fun k : ℕ => (2 : ℝ) + (((2 * k : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (2 : ℝ)) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).add
      (hinv.const_mul (1 / 2 : ℝ))
    convert h using 1
    · ext k
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
      ring
    · norm_num
  have hmul := hcoef.mul m_over_root_q0_tendsto
  apply hmul.congr'
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with k hk
  let m : ℝ := ((2 * k : ℕ) : ℝ)
  let r : ℝ := ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4)
  have hm0 : m ≠ 0 := by
    have h : 0 < 2 * k := by omega
    dsimp [m]
    exact_mod_cast (Nat.ne_of_gt h)
  have hmul : ((2 : ℝ) + m⁻¹) * m = 2 * m + 1 := by
    calc
      ((2 : ℝ) + m⁻¹) * m = 2 * m + m⁻¹ * m := by ring
      _ = 2 * m + 1 := by rw [inv_mul_cancel₀ hm0]
  change ((2 : ℝ) + m⁻¹) * (m / r) = (2 * m + 1) / r
  rw [← hmul]
  ring

private theorem q0_plus_one_le_mpow (k : ℕ) (hk : 2 ≤ k) :
    Q0 (2 * k) + 1 ≤ (2 * k) ^ 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 + j := ⟨k - 2, by omega⟩
  rw [q0_explicit_k]
  ring_nf
  omega

private theorem q0_plus_one_root_le_m (k : ℕ) (hk : 2 ≤ k) :
    (((Q0 (2 * k) + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤
      ((2 * k : ℕ) : ℝ) := by
  have hnat := q0_plus_one_le_mpow k hk
  have hreal : (((Q0 (2 * k) + 1 : ℕ) : ℝ)) ≤
      (((2 * k : ℕ) : ℝ) ^ 4) := by exact_mod_cast hnat
  have hroot := Real.rpow_le_rpow (by positivity :
    (0 : ℝ) ≤ ((Q0 (2 * k) + 1 : ℕ) : ℝ)) hreal
    (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
  have hden : ((((2 * k : ℕ) : ℝ) ^ 4) ^ ((1 : ℝ) / 4)) =
      ((2 * k : ℕ) : ℝ) := by
    simpa [one_div] using
      (Real.pow_rpow_inv_natCast (x := ((2 * k : ℕ) : ℝ)) (n := 4)
        (by positivity) (by norm_num))
  simpa only [hden] using hroot

/-- The precise conclusion of Shiu's Theorem 1 (2019), conditional on his
Hypothesis H. This is an explicit premise only for the conditional corollary below. -/
def ShiuTheorem1Bound : Prop :=
  ∀ α : ℝ, 0 < α → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ x y : ℤ, (n : ℤ) ≤ x ^ 2 + y ^ 2 ∧
      (((x ^ 2 + y ^ 2 : ℤ) : ℝ)) <
        (n : ℝ) + α * (n : ℝ) ^ ((1 : ℝ) / 4)

private theorem shiu_nat_instance (H : ShiuTheorem1Bound) (α : ℝ) (hα : 0 < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ s : ℕ, n ≤ s ∧ IsSumTwoSquares s ∧
        (s : ℝ) < (n : ℝ) + α * (n : ℝ) ^ ((1 : ℝ) / 4) := by
  obtain ⟨N, hN⟩ := H α hα
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨x, y, hxy1, hxy2⟩ := hN n hn
  let s : ℕ := (x ^ 2 + y ^ 2).toNat
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hsZ : (s : ℤ) = x ^ 2 + y ^ 2 := by
    simpa [s] using Int.toNat_of_nonneg hnonneg
  have hnZ : (n : ℤ) ≤ (s : ℤ) := by simpa only [hsZ] using hxy1
  have hnS : n ≤ s := by exact_mod_cast hnZ
  have hsR : (s : ℝ) = (((x ^ 2 + y ^ 2 : ℤ) : ℝ)) := by exact_mod_cast hsZ
  exact ⟨s, hnS, isSumTwoSquares_of_int hsZ, by simpa only [hsR] using hxy2⟩

private theorem shiu_gap_bound (H : ShiuTheorem1Bound) (α : ℝ) (hα : 0 < α) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      (((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ)) <
        1 + α * (((Q0 (2 * k) + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨N, hN⟩ := shiu_nat_instance H α hα
  refine ⟨max N 2, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := (le_max_right N 2).trans hk
  have hNk : N ≤ k := (le_max_left N 2).trans hk
  have hq : k ≤ Q0 (2 * k) + 1 := by
    unfold Q0
    nlinarith
  have hn : N ≤ Q0 (2 * k) + 1 := hNk.trans hq
  obtain ⟨s, hns, hs, hreal⟩ := hN (Q0 (2 * k) + 1) hn
  have hqs : Q0 (2 * k) < s := by omega
  have hnext := nextSum_le hqs hs
  have hnextspec := (nextSum_spec (Q0 (2 * k))).1
  have hsub : (((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ)) =
      (nextSum (Q0 (2 * k)) : ℝ) - (Q0 (2 * k) : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hnextspec)]
  have hleR : (nextSum (Q0 (2 * k)) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hnext
  rw [hsub]
  push_cast at hreal ⊢
  linarith

private theorem inv_even_tendsto :
    Filter.Tendsto (fun k : ℕ => (((2 * k : ℕ) : ℝ)⁻¹))
      Filter.atTop (nhds (0 : ℝ)) := by
  have h : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_nhds_zero_nat
  convert h.const_mul (1 / 2 : ℝ) using 1
  · ext k
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
    ring
  · norm_num

/-- Conditional on Shiu's Theorem 1 (and hence Hypothesis H), the true
successor gap is `o(m)` along the first family. -/
theorem shiu_conditional_gap_over_m_tendsto_zero (H : ShiuTheorem1Bound) :
    Filter.Tendsto
      (fun k : ℕ => (((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ)) /
        ((2 * k : ℕ) : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun k => by
      have hnonneg : (0 : ℝ) ≤
          (((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ)) /
            ((2 * k : ℕ) : ℝ) := by positivity
      linarith)
  · intro ε hε
    let α : ℝ := ε / 2
    have hα : 0 < α := by dsimp [α]; linarith
    obtain ⟨K, hK⟩ := shiu_gap_bound H α hα
    have hsmall : ∀ᶠ k : ℕ in Filter.atTop,
        (((2 * k : ℕ) : ℝ)⁻¹) < ε / 2 :=
      inv_even_tendsto.eventually (eventually_lt_nhds (by linarith))
    obtain ⟨K', hK'⟩ := Filter.eventually_atTop.1 hsmall
    refine Filter.eventually_atTop.2 ⟨max K (max K' 2), ?_⟩
    intro k hk
    have hkK : K ≤ k := (le_max_left K (max K' 2)).trans hk
    have hkK' : K' ≤ k := (le_max_left K' 2).trans
      ((le_max_right K (max K' 2)).trans hk)
    have hk2 : 2 ≤ k := (le_max_right K' 2).trans
      ((le_max_right K (max K' 2)).trans hk)
    have hgap := hK k hkK
    have hroot := q0_plus_one_root_le_m k hk2
    have hinv := hK' k hkK'
    let m : ℝ := ((2 * k : ℕ) : ℝ)
    let b : ℝ := ((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ)
    have hm : 0 < m := by dsimp [m]; positivity
    have hmul : α * (((Q0 (2 * k) + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ≤
        α * m := mul_le_mul_of_nonneg_left hroot hα.le
    have hb : b < 1 + α * m := by dsimp [b]; linarith
    have hone : m⁻¹ * m = 1 := inv_mul_cancel₀ hm.ne'
    have hsmallmul : 1 < (ε / 2) * m := by
      have h := mul_lt_mul_of_pos_right hinv hm
      dsimp [m] at h ⊢
      nlinarith [hone]
    have hbm : b < ε * m := by dsimp [α] at hb; linarith
    exact (div_lt_iff₀ hm).2 hbm

/-- The polynomial identity behind `Φ(Q₀(m)+1) > 2m+2`. -/
theorem q0_fourth_comparison_identity (k : ℕ) :
    4 * (Q0 (2 * k) + 1) + 4 * (2 * k) =
      (2 * k + 1) ^ 4 + 2 * (2 * k) ^ 2 + 3 := by
  unfold Q0
  rw [u0_even]
  ring

theorem q0_fourth_strict (k : ℕ) :
    (2 * k + 1) ^ 4 < 4 * (Q0 (2 * k) + 1) := by
  have h := q0_fourth_comparison_identity k
  have hgap : 4 * (2 * k) < 2 * (2 * k) ^ 2 + 3 := by
    cases k with
    | zero => norm_num
    | succ k => nlinarith
  omega

private theorem phi_pow_four_section3 (n : ℕ) : Phi n ^ 4 = 64 * (n : ℝ) := by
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

/-- The fourth-root comparison for the first Shiu family. -/
theorem phi_q0_gt (k : ℕ) :
    2 * ((2 * k : ℕ) : ℝ) + 2 < Phi (Q0 (2 * k) + 1) := by
  have hnat := q0_fourth_strict k
  have hreal : (((2 * k + 1 : ℕ) : ℝ) ^ 4) <
      4 * (((Q0 (2 * k) + 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
  have hpow : (2 * ((2 * k : ℕ) : ℝ) + 2) ^ 4 <
      Phi (Q0 (2 * k) + 1) ^ 4 := by
    rw [phi_pow_four_section3]
    norm_num at hreal ⊢
    nlinarith [hreal]
  have hphi : 0 ≤ Phi (Q0 (2 * k) + 1) := by
    unfold Phi
    positivity
  exact lt_of_pow_lt_pow_left₀ 4 hphi hpow

/-- On the first family, the weak form of Theorem 1 already gives the
paper's `A = 3` comparison. -/
theorem family_gap_lt_phi_sub_two (k : ℕ) (hk : 2 ≤ k) :
    ((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ) <
      Phi (Q0 (2 * k) + 1) - 2 := by
  have heven : Even (2 * k) := ⟨k, by omega⟩
  have hm4 : 4 ≤ 2 * k := by omega
  have hgap := theorem1_gap_le_two_m (2 * k) heven hm4
  have hgapR :
      ((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ) ≤
        2 * ((2 * k : ℕ) : ℝ) := by exact_mod_cast hgap
  have hphi := phi_q0_gt k
  linarith

/-- The same family therefore satisfies the displayed `A = 8/3` comparison. -/
theorem family_gap_lt_phi_sub_five_thirds (k : ℕ) (hk : 2 ≤ k) :
    ((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ) <
      Phi (Q0 (2 * k) + 1) - (5 : ℝ) / 3 := by
  have h := family_gap_lt_phi_sub_two k hk
  linarith

/-- The stronger comparison in TeX lines 162–164. -/
theorem m_lt_sqrt2_root_q0 (k : ℕ) (hk : 0 < k) :
    ((2 * k : ℕ) : ℝ) < Real.sqrt 2 *
      ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have hid := q0_quartic_identity k
  have hpos : 0 < 4 * (2 * k) ^ 3 + 8 * (2 * k) ^ 2 := by positivity
  have hnat : (2 * k) ^ 4 < 4 * Q0 (2 * k) := by omega
  have hreal : (((2 * k : ℕ) : ℝ) ^ 4) <
      4 * ((Q0 (2 * k) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hroot : (((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 =
      ((Q0 (2 * k) : ℕ) : ℝ) := by
    simpa [one_div] using
      (Real.rpow_inv_natCast_pow (x := ((Q0 (2 * k) : ℕ) : ℝ)) (n := 4)
        (by positivity) (by norm_num))
  have hs : (Real.sqrt (2 : ℝ)) ^ 4 = 4 := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [sq_nonneg (Real.sqrt (2 : ℝ))]
  have hpow : (((2 * k : ℕ) : ℝ) ^ 4) <
      (Real.sqrt 2 * ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
    rw [mul_pow, hs, hroot]
    exact hreal
  exact lt_of_pow_lt_pow_left₀ 4 (by positivity) hpow

theorem theorem1_gap_lt_sqrt2_root (k : ℕ) (hk : 2 ≤ k) :
    (((nextSum (Q0 (2 * k)) - Q0 (2 * k) : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ)) ∧
      ((2 * k : ℕ) : ℝ) < Real.sqrt 2 *
        ((Q0 (2 * k) : ℕ) : ℝ) ^ ((1 : ℝ) / 4) := by
  have heven : Even (2 * k) := ⟨k, by omega⟩
  have hm4 : 4 ≤ 2 * k := by omega
  constructor
  · exact_mod_cast theorem1_gap_le_m (2 * k) heven hm4
  · exact m_lt_sqrt2_root_q0 k (by omega)

/-- The numerical lattice identity for the paper's `m = 2862` example. -/
theorem example_2862_identity :
    4095470 ^ 2 + 154548 ^ 2 = Q0 2862 + 2704 := by
  norm_num [Q0, U0]

/-- The displayed point lies within `m` of the starting value. -/
theorem example_2862_interval :
    ∃ s : ℕ, Q0 2862 < s ∧ s ≤ Q0 2862 + 2862 ∧ IsSumTwoSquares s := by
  refine ⟨Q0 2862 + 2704, by omega, by omega, ?_⟩
  exact ⟨4095470, 154548, example_2862_identity.symm⟩

end Erdos222
