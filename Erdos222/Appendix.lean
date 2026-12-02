import Erdos222.Defs

set_option linter.style.header false

namespace Erdos222

/-! The arithmetic progressions in the note following Section 4. -/

private def appendixBaseM : ℕ → ℕ
  | 0 => 248
  | 1 => 153
  | 2 => 308
  | 3 => 213
  | 4 => 368
  | _ => 0

private def appendixBaseH : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 2
  | _ => 0

private def appendixBaseU : ℕ → ℕ
  | 0 => 31000
  | 1 => 11858
  | 2 => 47741
  | 3 => 22899
  | 4 => 68082
  | _ => 0

private def appendixULin : ℕ → ℕ
  | 0 => 62250
  | 1 => 38500
  | 2 => 77250
  | 3 => 53500
  | 4 => 92250
  | _ => 0

private def appendixBaseX : ℕ → ℕ
  | 0 => 8728
  | 1 => 3350
  | 2 => 13427
  | 3 => 6453
  | 4 => 19134
  | _ => 0

private def appendixXLin : ℕ → ℕ
  | 0 => 17478
  | 1 => 10828
  | 2 => 21678
  | 3 => 15028
  | 4 => 25878
  | _ => 0

private def appendixBaseY : ℕ → ℕ
  | 0 => 29747
  | 1 => 11376
  | 2 => 45815
  | 3 => 21972
  | 4 => 65339
  | _ => 0

private def appendixYLin : ℕ → ℕ
  | 0 => 59746
  | 1 => 36946
  | 2 => 74146
  | 3 => 51346
  | 4 => 88546
  | _ => 0

/-- The parameters in the note, listed by residue class. -/
def appendixM (c k : ℕ) : ℕ := appendixBaseM c + 250 * k
def appendixH (c k : ℕ) : ℕ := appendixBaseH c + 2 * k

/-- Explicit integer coordinates obtained by rotating the rational coordinates
in the paper by the Gaussian integer `7 + 24i` and dividing by `25²`. -/
def appendixX (c k : ℕ) : ℕ := appendixBaseX c + appendixXLin c * k + 8750 * k ^ 2
def appendixY (c k : ℕ) : ℕ := appendixBaseY c + appendixYLin c * k + 30000 * k ^ 2

private theorem appendix_uc (c k : ℕ) (hc : c ≤ 4) :
    Uc c (appendixM c k) =
      appendixBaseU c + appendixULin c * k + 31250 * k ^ 2 := by
  interval_cases c
  · change ((248 + 250 * k) ^ 2 + 2 * (248 + 250 * k) + 0) / 2 =
      31000 + 62250 * k + 31250 * k ^ 2
    have h : 2 * (31000 + 62250 * k + 31250 * k ^ 2) =
        (248 + 250 * k) ^ 2 + 2 * (248 + 250 * k) + 0 := by ring
    omega
  · change ((153 + 250 * k) ^ 2 + 2 * (153 + 250 * k) + 1) / 2 =
      11858 + 38500 * k + 31250 * k ^ 2
    have h : 2 * (11858 + 38500 * k + 31250 * k ^ 2) =
        (153 + 250 * k) ^ 2 + 2 * (153 + 250 * k) + 1 := by ring
    omega
  · change ((308 + 250 * k) ^ 2 + 2 * (308 + 250 * k) + 2) / 2 =
      47741 + 77250 * k + 31250 * k ^ 2
    have h : 2 * (47741 + 77250 * k + 31250 * k ^ 2) =
        (308 + 250 * k) ^ 2 + 2 * (308 + 250 * k) + 2 := by ring
    omega
  · change ((213 + 250 * k) ^ 2 + 2 * (213 + 250 * k) + 3) / 2 =
      22899 + 53500 * k + 31250 * k ^ 2
    have h : 2 * (22899 + 53500 * k + 31250 * k ^ 2) =
        (213 + 250 * k) ^ 2 + 2 * (213 + 250 * k) + 3 := by ring
    omega
  · change ((368 + 250 * k) ^ 2 + 2 * (368 + 250 * k) + 4) / 2 =
      68082 + 92250 * k + 31250 * k ^ 2
    have h : 2 * (68082 + 92250 * k + 31250 * k ^ 2) =
        (368 + 250 * k) ^ 2 + 2 * (368 + 250 * k) + 4 := by ring
    omega

theorem appendix_square_identity (c k : ℕ) (hc : c ≤ 4) :
    Qc c (appendixM c k) + 2 * appendixM c k + 1 =
      appendixX c k ^ 2 + appendixY c k ^ 2 + 4 * appendixH c k := by
  unfold Qc
  rw [appendix_uc c k hc]
  interval_cases c <;>
    simp only [appendixM, appendixH, appendixX, appendixY,
      appendixBaseM, appendixBaseH, appendixBaseU, appendixULin,
      appendixBaseX, appendixXLin, appendixBaseY, appendixYLin] <;>
    ring

/-- For every one of the five residue classes, the note gives an infinite
arithmetic progression of parameters of step `250` satisfying the short interval condition. -/
theorem appendix_interval (c k : ℕ) (hc : c ≤ 4) :
    ∃ s : ℕ, Qc c (appendixM c k) < s ∧
      s ≤ Qc c (appendixM c k) + 2 * appendixM c k ∧ IsSumTwoSquares s := by
  let m := appendixM c k
  let h := appendixH c k
  let x := appendixX c k
  let y := appendixY c k
  have heq : Qc c m + 2 * m + 1 = x ^ 2 + y ^ 2 + 4 * h :=
    appendix_square_identity c k hc
  have hlow : 1 ≤ 4 * h := by
    dsimp [h, appendixH]
    interval_cases c <;> simp [appendixBaseH] <;> omega
  have hhigh : 4 * h < 2 * m + 1 := by
    dsimp [h, m, appendixH, appendixM]
    interval_cases c <;> simp [appendixBaseH, appendixBaseM] <;> omega
  refine ⟨x ^ 2 + y ^ 2, ?_, ?_, ⟨x, y, rfl⟩⟩
  all_goals dsimp [m, h, x, y] at heq hlow hhigh ⊢
  all_goals omega

/-- The appendix statement in the paper's original `m = 125h + 30c - 2` form. -/
theorem appendix_progression (c h : ℕ) (hc : c ≤ 4) (hh : 1 ≤ h)
    (hpar : h % 2 = c % 2) :
    ∃ s : ℕ, Qc c (125 * h + 30 * c - 2) < s ∧
      s ≤ Qc c (125 * h + 30 * c - 2) + 2 * (125 * h + 30 * c - 2) ∧
      IsSumTwoSquares s := by
  have hk : ∃ k : ℕ, h = appendixH c k := by
    interval_cases c
    · refine ⟨h / 2 - 1, ?_⟩
      simp [appendixH, appendixBaseH]
      omega
    · refine ⟨h / 2, ?_⟩
      simp [appendixH, appendixBaseH]
      omega
    · refine ⟨h / 2 - 1, ?_⟩
      simp [appendixH, appendixBaseH]
      omega
    · refine ⟨h / 2, ?_⟩
      simp [appendixH, appendixBaseH]
      omega
    · refine ⟨h / 2 - 1, ?_⟩
      simp [appendixH, appendixBaseH]
      omega
  obtain ⟨k, hk⟩ := hk
  have hm : 125 * h + 30 * c - 2 = appendixM c k := by
    rw [hk]
    interval_cases c <;> simp [appendixH, appendixM, appendixBaseH, appendixBaseM] <;>
      omega
  simpa only [hm] using appendix_interval c k hc

end Erdos222
