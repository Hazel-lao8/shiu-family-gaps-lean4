import Erdos222.Theorem2Base

set_option linter.style.header false

namespace Erdos222

private theorem off_phi_pow_four (n : ℕ) : Phi n ^ 4 = 64 * (n : ℝ) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hr : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) := by
    calc
      ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = (n : ℝ) ^ (((1 : ℝ) / 4) * 4) :=
        (Real.rpow_mul_natCast hn _ 4).symm
      _ = (n : ℝ) := by norm_num
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc
      (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hs]; norm_num
  unfold Phi
  calc
    (2 * Real.sqrt 2 * (n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 =
        16 * (Real.sqrt 2) ^ 4 * (((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 4) := by ring
    _ = 64 * (n : ℝ) := by rw [hs4, hr]; ring

private theorem off_phi_nonneg (n : ℕ) : 0 ≤ Phi n := by
  unfold Phi
  positivity

private theorem off_lt_phi_of_pow_four {n : ℕ} {t : ℝ}
    (h : t ^ 4 < 64 * (n : ℝ)) : t < Phi n := by
  by_contra hnot
  have hle : Phi n ≤ t := le_of_not_gt hnot
  have hpow := pow_le_pow_left₀ (off_phi_nonneg n) hle 4
  rw [off_phi_pow_four] at hpow
  linarith

private theorem off_vertex_polynomial (m d h : ℝ)
    (hh : 0 ≤ h) (hhm : h ≤ 2 * m) (hhd : h ≤ d) :
    (h + 2) ^ 4 < 16 * (m ^ 2 + d) ^ 2 + 64 * m ^ 2 + 64 := by
  have h1 : h ^ 2 ≤ 4 * m ^ 2 := by
    nlinarith [pow_le_pow_left₀ hh hhm 2]
  have h2 : 0 ≤ h ^ 2 + 4 * h := by positivity
  have h3 : h ^ 2 + 4 * h ≤ 4 * (m ^ 2 + d) := by nlinarith
  have h4 : (h ^ 2 + 4 * h) ^ 2 ≤ (4 * (m ^ 2 + d)) ^ 2 :=
    pow_le_pow_left₀ h2 h3 2
  nlinarith [sq_nonneg (h - 2)]

private theorem off_vertex_fourth (u m d : ℕ) (hu : 2 * u = m ^ 2 + d) :
    64 * ((u ^ 2 + m ^ 2 + 1 : ℕ) : ℝ) =
      16 * ((m : ℝ) ^ 2 + d) ^ 2 + 64 * (m : ℝ) ^ 2 + 64 := by
  have huR : 2 * (u : ℝ) = (m : ℝ) ^ 2 + (d : ℝ) := by exact_mod_cast hu
  calc
    64 * ((u ^ 2 + m ^ 2 + 1 : ℕ) : ℝ) =
        64 * ((u : ℝ) ^ 2 + (m : ℝ) ^ 2 + 1) := by push_cast; ring
    _ = 16 * (2 * (u : ℝ)) ^ 2 + 64 * (m : ℝ) ^ 2 + 64 := by ring
    _ = 16 * ((m : ℝ) ^ 2 + d) ^ 2 + 64 * (m : ℝ) ^ 2 + 64 := by rw [huR]

/-- At a staircase vertex, the smaller classical excess is strictly below `Φ(n)-2`. -/
theorem off_vertex_base (u m d h : ℕ)
    (hu : 2 * u = m ^ 2 + d) (hhm : h ≤ 2 * m) (hhd : h ≤ d) :
    (h : ℝ) + 2 < Phi (u ^ 2 + m ^ 2 + 1) := by
  have h64 := off_vertex_fourth u m d hu
  apply off_lt_phi_of_pow_four
  rw [h64]
  apply off_vertex_polynomial
  · positivity
  · exact_mod_cast hhm
  · exact_mod_cast hhd

/-- The first off-family vertex range, `d ≤ 2m-1`, for `m ≥ 22`. -/
theorem off_vertex_case_one (u m d : ℕ)
    (hm : 22 ≤ m) (hd : 1 ≤ d) (hdhi : d + 1 ≤ 2 * m)
    (hu : 2 * u = m ^ 2 + d) :
    (d : ℝ) + (8 : ℝ) / 3 < Phi (u ^ 2 + m ^ 2 + 1) := by
  let D : ℝ := 2 * (m : ℝ) - 1
  have hmR : (22 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdhiR : (d : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast hdhi
  have hD : 0 ≤ D - (d : ℝ) := by dsimp [D]; linarith
  have hD2 : 0 ≤ D + (d : ℝ) + (4 : ℝ) / 3 := by
    dsimp [D]
    linarith
  have hend : 0 < 4 * ((m : ℝ) ^ 2 + D) - (D + (8 : ℝ) / 3) ^ 2 := by
    dsimp [D]
    nlinarith
  have hdiff : 0 ≤
      (4 * ((m : ℝ) ^ 2 + (d : ℝ)) - ((d : ℝ) + (8 : ℝ) / 3) ^ 2) -
        (4 * ((m : ℝ) ^ 2 + D) - (D + (8 : ℝ) / 3) ^ 2) := by
    calc
      _ = (D - (d : ℝ)) * (D + (d : ℝ) + (4 : ℝ) / 3) := by ring
      _ ≥ 0 := mul_nonneg hD hD2
  have hsq : ((d : ℝ) + (8 : ℝ) / 3) ^ 2 <
      4 * ((m : ℝ) ^ 2 + (d : ℝ)) := by linarith
  have hsq2 : (((d : ℝ) + (8 : ℝ) / 3) ^ 2) ^ 2 <
      (4 * ((m : ℝ) ^ 2 + (d : ℝ))) ^ 2 :=
    pow_lt_pow_left₀ hsq (by positivity) (by decide)
  have hpow : ((d : ℝ) + (8 : ℝ) / 3) ^ 4 <
      16 * ((m : ℝ) ^ 2 + (d : ℝ)) ^ 2 := by nlinarith
  apply off_lt_phi_of_pow_four
  rw [off_vertex_fourth u m d hu]
  nlinarith [sq_nonneg (m : ℝ)]

/-- The third off-family vertex range, `d ≥ 8m/3`, for `m ≥ 22`. -/
theorem off_vertex_case_three (u m d : ℕ)
    (hm : 22 ≤ m) (hd : 8 * m ≤ 3 * d)
    (hu : 2 * u = m ^ 2 + d) :
    2 * (m : ℝ) + (8 : ℝ) / 3 < Phi (u ^ 2 + m ^ 2 + 1) := by
  have hmR : (22 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hdR : (8 : ℝ) * (m : ℝ) ≤ 3 * (d : ℝ) := by exact_mod_cast hd
  have hM : 0 ≤ (m : ℝ) := by positivity
  have hp : 0 < 9 * (m : ℝ) ^ 2 - 192 * (m : ℝ) + 17 := by
    nlinarith [mul_nonneg hM (by linarith : 0 ≤ (m : ℝ) - 22)]
  have hpoly : (2 * (m : ℝ) + (8 : ℝ) / 3) ^ 4 <
      16 * ((m : ℝ) ^ 2 + (8 : ℝ) * (m : ℝ) / 3) ^ 2 +
        64 * (m : ℝ) ^ 2 + 64 := by nlinarith
  have hbase : 0 ≤ (m : ℝ) ^ 2 + (8 : ℝ) * (m : ℝ) / 3 := by positivity
  have hle : (m : ℝ) ^ 2 + (8 : ℝ) * (m : ℝ) / 3 ≤
      (m : ℝ) ^ 2 + (d : ℝ) := by linarith
  have hsq := pow_le_pow_left₀ hbase hle 2
  apply off_lt_phi_of_pow_four
  rw [off_vertex_fourth u m d hu]
  nlinarith

/-- The shifted lattice point in the middle vertex range. -/
theorem off_vertex_shifted (u m d : ℕ)
    (hdlo : 2 * m + 5 ≤ d) (hdhi : 3 * d ≤ 8 * m)
    (hu : 2 * u = m ^ 2 + d) :
    ∃ s : ℕ, IsSumTwoSquares s ∧ u ^ 2 + m ^ 2 < s ∧
      s + 2 ≤ u ^ 2 + m ^ 2 + 2 * m := by
  let t := 8 * m - 3 * d + 13
  have htd : t + 3 * d = 8 * m + 13 := by dsimp [t]; omega
  have htpos : 0 < t := by omega
  have ht2 : t + 2 ≤ 2 * m := by omega
  have huZ : 2 * (u : ℤ) = (m : ℤ) ^ 2 + (d : ℤ) := by exact_mod_cast hu
  have htZ : (t : ℤ) + 3 * (d : ℤ) = 8 * (m : ℤ) + 13 := by
    exact_mod_cast htd
  have hZ : ((u ^ 2 + m ^ 2 + t : ℕ) : ℤ) =
      ((u : ℤ) - 3) ^ 2 + (2 * (m : ℤ) + 2) ^ 2 := by
    push_cast
    linear_combination 3 * huZ + htZ
  refine ⟨u ^ 2 + m ^ 2 + t, isSumTwoSquares_of_int hZ, ?_, ?_⟩
  · omega
  · omega

/-- Every large vertex outside the five exceptional values has the claimed gap bound. -/
theorem off_vertex_gap_bound (u m d : ℕ)
    (hm : 22 ≤ m) (hd : 1 ≤ d) (hu : 2 * u = m ^ 2 + d)
    (hout : d + 1 ≤ 2 * m ∨ 2 * m + 5 ≤ d) :
    ((nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) : ℕ) : ℝ) <
      Phi (u ^ 2 + m ^ 2 + 1) - (5 : ℝ) / 3 := by
  rcases hout with hlo | hhi
  · have hsval : (u + 1) ^ 2 = u ^ 2 + m ^ 2 + d + 1 := by nlinarith [hu]
    have hs : IsSumTwoSquares ((u + 1) ^ 2) := ⟨u + 1, 0, by simp⟩
    have hlt : u ^ 2 + m ^ 2 < (u + 1) ^ 2 := by omega
    have hle := nextSum_le hlt hs
    have hgap : nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) ≤ d + 1 := by
      omega
    have hgapR :
        ((nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) : ℕ) : ℝ) ≤
          (d : ℝ) + 1 := by exact_mod_cast hgap
    have hphi := off_vertex_case_one u m d hm hd hlo hu
    linarith
  · by_cases hmid : 3 * d ≤ 8 * m
    · obtain ⟨s, hs, hlt, hs2⟩ := off_vertex_shifted u m d hhi hmid hu
      have hle := nextSum_le hlt hs
      have hgap : nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) + 2 ≤
          2 * m := by omega
      have hgapR :
          ((nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) : ℕ) : ℝ) + 2 ≤
            2 * (m : ℝ) := by exact_mod_cast hgap
      have hphi := off_vertex_base u m d (2 * m) hu (by omega) (by omega)
      push_cast at hphi
      linarith
    · have hbig : 8 * m ≤ 3 * d := by omega
      have hsval : u ^ 2 + (m + 1) ^ 2 = u ^ 2 + m ^ 2 + 2 * m + 1 := by ring
      have hs : IsSumTwoSquares (u ^ 2 + (m + 1) ^ 2) :=
        ⟨u, m + 1, rfl⟩
      have hlt : u ^ 2 + m ^ 2 < u ^ 2 + (m + 1) ^ 2 := by omega
      have hle := nextSum_le hlt hs
      have hgap : nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) ≤
          2 * m + 1 := by omega
      have hgapR :
          ((nextSum (u ^ 2 + m ^ 2) - (u ^ 2 + m ^ 2) : ℕ) : ℝ) ≤
            2 * (m : ℝ) + 1 := by exact_mod_cast hgap
      have hphi := off_vertex_case_three u m d hm hbig hu
      linarith

/-- The two nested integer-square-root decomposition in the paper. -/
theorem off_staircase_decomposition (n : ℕ) :
    ∃ u m ℓ d : ℕ, n = u ^ 2 + m ^ 2 + ℓ ∧
      ℓ ≤ 2 * m ∧ ℓ ≤ d ∧ 2 * u = m ^ 2 + d := by
  let u := Nat.sqrt n
  let v := n - u ^ 2
  let m := Nat.sqrt v
  let ℓ := v - m ^ 2
  let d := 2 * u - m ^ 2
  have hu1 : u ^ 2 ≤ n := by simpa [u] using Nat.sqrt_le' n
  have hu2 : n < (u + 1) ^ 2 := by
    simpa [u, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n
  have hm1 : m ^ 2 ≤ v := by simpa [m] using Nat.sqrt_le' v
  have hm2 : v < (m + 1) ^ 2 := by
    simpa [m, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' v
  have hnu : n = u ^ 2 + v := by dsimp [v]; omega
  have hvm : v = m ^ 2 + ℓ := by dsimp [ℓ]; omega
  have hmsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
  have husq : (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 := by ring
  have hℓm : ℓ ≤ 2 * m := by omega
  have hℓu : m ^ 2 + ℓ ≤ 2 * u := by omega
  have hdu : 2 * u = m ^ 2 + d := by dsimp [d]; omega
  refine ⟨u, m, ℓ, d, ?_, hℓm, ?_, hdu⟩
  · omega
  · omega

/-- The smaller of the two classical candidates bounds every staircase gap. -/
theorem off_staircase_gap (q u m ℓ d : ℕ)
    (hq : q + 1 = u ^ 2 + m ^ 2 + ℓ)
    (hℓm : ℓ ≤ 2 * m) (hℓd : ℓ ≤ d)
    (hu : 2 * u = m ^ 2 + d) :
    nextSum q - q + ℓ ≤ min (2 * m) d + 2 := by
  by_cases hmd : 2 * m ≤ d
  · have hsval : u ^ 2 + (m + 1) ^ 2 = u ^ 2 + m ^ 2 + 2 * m + 1 := by ring
    have hs : IsSumTwoSquares (u ^ 2 + (m + 1) ^ 2) :=
      ⟨u, m + 1, rfl⟩
    have hlt : q < u ^ 2 + (m + 1) ^ 2 := by omega
    have hle := nextSum_le hlt hs
    rw [min_eq_left hmd]
    omega
  · have hdm : d ≤ 2 * m := by omega
    have hsval : (u + 1) ^ 2 = u ^ 2 + m ^ 2 + d + 1 := by nlinarith [hu]
    have hs : IsSumTwoSquares ((u + 1) ^ 2) := ⟨u + 1, 0, by simp⟩
    have hlt : q < (u + 1) ^ 2 := by omega
    have hle := nextSum_le hlt hs
    rw [min_eq_right hdm]
    omega

private theorem off_phi_large (n : ℕ) (hn : 65536 ≤ n) :
    (134 : ℝ) / 3 < Phi n := by
  have hnR : (65536 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnum : ((134 : ℝ) / 3) ^ 4 < 64 * (65536 : ℝ) := by norm_num
  apply off_lt_phi_of_pow_four
  linarith

private theorem off_vertex_later (u m d h n : ℕ)
    (hu : 2 * u = m ^ 2 + d) (hhm : h ≤ 2 * m) (hhd : h ≤ d)
    (hn : u ^ 2 + m ^ 2 + 1 ≤ n) :
    (h : ℝ) + 2 < Phi n := by
  have hhmR : (h : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hhm
  have hhdR : (h : ℝ) ≤ (d : ℝ) := by exact_mod_cast hhd
  have hnum : (u ^ 2 + m ^ 2 + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp := off_vertex_polynomial (m : ℝ) (d : ℝ) (h : ℝ)
    (by positivity) hhmR hhdR
  have hvertex : ((h : ℝ) + 2) ^ 4 <
      64 * ((u ^ 2 + m ^ 2 + 1 : ℕ) : ℝ) := by
    rw [off_vertex_fourth u m d hu]
    exact hp
  push_cast at hvertex
  apply off_lt_phi_of_pow_four
  nlinarith

/-- The five unhandled vertex values are exactly the five `Q_c` families. -/
theorem off_exceptional_family (q u m d : ℕ)
    (hq : q = u ^ 2 + m ^ 2) (hu : 2 * u = m ^ 2 + d)
    (hlo : 2 * m ≤ d) (hhi : d ≤ 2 * m + 4) :
    ∃ c : ℕ, c ≤ 4 ∧ m % 2 = c % 2 ∧ q = Qc c m := by
  let c := d - 2 * m
  have hdc : d = 2 * m + c := by dsimp [c]; omega
  have hc : c ≤ 4 := by omega
  have hpar : (m ^ 2 + c) % 2 = 0 := by omega
  have hsquare : m ^ 2 % 2 = m % 2 := by
    have hrem : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · simp [Nat.pow_mod, h0]
    · simp [Nat.pow_mod, h1]
  have hmc : m % 2 = c % 2 := by omega
  have huval : u = Uc c m := by
    simp only [Uc]
    omega
  refine ⟨c, hc, hmc, ?_⟩
  simpa [Qc, ← huval] using hq

/-- The paper's uniform bound for every large integer `q+1` outside the five
exceptional Shiu families; `q` itself need not be a sum of two squares. -/
theorem offFamily_gap_bound_all :
    ∃ N : ℕ, ∀ q ≥ N,
      (∀ c m : ℕ, c ≤ 4 → 0 < m → m % 2 = c % 2 → q ≠ Qc c m) →
        ((nextSum q - q : ℕ) : ℝ) < Phi (q + 1) - (5 : ℝ) / 3 := by
  refine ⟨65535, ?_⟩
  intro q hqbig haway
  have hnlarge : 65536 ≤ q + 1 := by omega
  obtain ⟨u, m, ℓ, d, hn, hℓm, hℓd, hu⟩ :=
    off_staircase_decomposition (q + 1)
  by_cases hzero : ℓ = 0
  · have hsum : IsSumTwoSquares (q + 1) := by
      rw [hn, hzero]
      exact ⟨u, m, by simp⟩
    have hle := nextSum_le (by omega : q < q + 1) hsum
    have hgt := (nextSum_spec q).1
    have hgap : nextSum q - q = 1 := by omega
    have hgapR : ((nextSum q - q : ℕ) : ℝ) = 1 := by exact_mod_cast hgap
    have hphi := off_phi_large (q + 1) hnlarge
    rw [hgapR]
    linarith
  · have hℓpos : 1 ≤ ℓ := by omega
    let h := min (2 * m) d
    have hgap : nextSum q - q + ℓ ≤ h + 2 :=
      off_staircase_gap q u m ℓ d hn hℓm hℓd hu
    by_cases hnonvertex : 2 ≤ ℓ
    · have hgap0 : nextSum q - q ≤ h := by omega
      have hgapR : ((nextSum q - q : ℕ) : ℝ) ≤ (h : ℝ) := by
        exact_mod_cast hgap0
      have hn0 : u ^ 2 + m ^ 2 + 1 ≤ q + 1 := by omega
      have hphi := off_vertex_later u m d h (q + 1) hu
        (min_le_left (2 * m) d) (min_le_right (2 * m) d) hn0
      linarith
    · have hℓone : ℓ = 1 := by omega
      by_cases hsmall : m ≤ 21
      · have hgap43 : nextSum q - q ≤ 43 := by
          have hhm : h ≤ 2 * m := min_le_left (2 * m) d
          omega
        have hgapR : ((nextSum q - q : ℕ) : ℝ) ≤ 43 := by
          exact_mod_cast hgap43
        have hphi := off_phi_large (q + 1) hnlarge
        linarith
      · have hm22 : 22 ≤ m := by omega
        have hq : q = u ^ 2 + m ^ 2 := by omega
        have hdpos : 1 ≤ d := by omega
        by_cases hleft : d + 1 ≤ 2 * m
        · simpa [hq] using off_vertex_gap_bound u m d hm22 hdpos hu (Or.inl hleft)
        · by_cases hright : 2 * m + 5 ≤ d
          · simpa [hq] using off_vertex_gap_bound u m d hm22 hdpos hu
              (Or.inr hright)
          · have hdlo : 2 * m ≤ d := by omega
            have hdhi : d ≤ 2 * m + 4 := by omega
            obtain ⟨c, hc, hpar, hqc⟩ :=
              off_exceptional_family q u m d hq hu hdlo hdhi
            exact False.elim ((haway c m hc (by omega) hpar) hqc)

/-- The special case used in the global-gap equivalence. -/
theorem offFamily_gap_bound :
    ∃ N : ℕ, ∀ q ≥ N, IsSumTwoSquares q →
      (∀ c m : ℕ, c ≤ 4 → 0 < m → m % 2 = c % 2 → q ≠ Qc c m) →
        ((nextSum q - q : ℕ) : ℝ) < Phi (q + 1) - (5 : ℝ) / 3 := by
  obtain ⟨N, hN⟩ := offFamily_gap_bound_all
  exact ⟨N, fun q hq _ haway => hN q hq haway⟩

end Erdos222
