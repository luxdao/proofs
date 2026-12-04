import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Theorem C's large-modulus condition at the standardized ML-DSA dimensions.
The comparison gives the condition every advantage by allowing every
weight and ideal-count factor at least one.

Maps to `lux.network/pulsar/pkg/pulsar/params.go` and the HasLargeModulus
definition in Anthropic's `lattices/PaperDefs/P01/PartTwo.lean`.
-/
namespace Crypto.MLWE2026

noncomputable def theoremCThreshold : ℝ := 10 * (Real.log 256 + 2)

def hasLargeModulus (q : ℝ) (d m : ℕ) (omega theta : ℝ) : Prop :=
  theta * theoremCThreshold ^ (d + m) ≤
    (q / omega) ^ ((d : ℝ) * m / ((d + m : ℕ) : ℝ))

private theorem logTwoLowerBound : (7 / 12 : ℝ) ≤ Real.log 2 := by
  have a : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (4 / 3 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have b : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (3 / 2 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  calc
    (7 / 12 : ℝ) = 1 / 4 + 1 / 3 := by norm_num
    _ ≤ Real.log (4 / 3) + Real.log (3 / 2) := add_le_add a b
    _ = Real.log 2 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

theorem theoremCThresholdGt64 : (64 : ℝ) < theoremCThreshold := by
  have h : Real.log 256 = 8 * Real.log 2 := by
    calc
      Real.log 256 = Real.log ((2 : ℝ) ^ (8 : ℕ)) := by norm_num
      _ = 8 * Real.log 2 := by rw [Real.log_pow]; norm_num
  unfold theoremCThreshold
  rw [h]
  linarith [logTwoLowerBound]

/-- At degree 256, Theorem C needs a modulus greater than 2^24.
    The bound uses d m / (d + m) ≤ (d + m) / 4. -/
theorem largeModulusFailsAtOrBelowTwoPow24 (q : ℝ) (d m : ℕ) (omega theta : ℝ)
    (hq : 0 < q) (hqUpper : q ≤ (2 : ℝ) ^ (24 : ℕ))
    (hd : 0 < d) (hm : 0 < m)
    (weightLower : 1 ≤ omega) (idealFactorLower : 1 ≤ theta) :
    ¬hasLargeModulus q d m omega theta := by
  let k := d + m
  let exponent := (d : ℝ) * m / (k : ℝ)
  have kPos : 0 < (k : ℝ) := by positivity
  have exponentPos : 0 < exponent := by positivity
  have omegaPos : 0 < omega := lt_of_lt_of_le (by norm_num) weightLower
  have thresholdPos : 0 < theoremCThreshold := lt_trans (by norm_num) theoremCThresholdGt64
  intro large
  have powerBound : theoremCThreshold ^ k ≤ q ^ exponent := calc
    theoremCThreshold ^ k ≤ theta * theoremCThreshold ^ k :=
      le_mul_of_one_le_left (by positivity) idealFactorLower
    _ ≤ (q / omega) ^ exponent := large
    _ ≤ q ^ exponent := Real.rpow_le_rpow (by positivity)
      (div_le_self hq.le weightLower) exponentPos.le
  have logBound := (Real.log_le_log_iff (pow_pos thresholdPos _) (Real.rpow_pos_of_pos hq _)).2
    powerBound
  rw [Real.log_pow, Real.log_rpow hq] at logBound
  have logThreshold : 6 * Real.log 2 < Real.log theoremCThreshold := by
    calc
      6 * Real.log 2 = Real.log ((2 : ℝ) ^ (6 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ < Real.log theoremCThreshold :=
        Real.log_lt_log (by positivity) (by norm_num; exact theoremCThresholdGt64)
  have logQ : Real.log q ≤ 24 * Real.log 2 := calc
    Real.log q ≤ Real.log ((2 : ℝ) ^ (24 : ℕ)) :=
      (Real.log_le_log_iff hq (by positivity)).2 hqUpper
    _ = 24 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have exponentBound : exponent ≤ (k : ℝ) / 4 := by
    dsimp [exponent]
    apply (div_le_iff₀ kPos).2
    have sum : (k : ℝ) = (d : ℝ) + m := by simp [k]
    rw [sum]
    nlinarith [sq_nonneg ((d : ℝ) - m)]
  have dim : 24 * exponent ≤ 6 * (k : ℝ) := by linarith
  have logTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have contradiction : (k : ℝ) * Real.log theoremCThreshold <
      (k : ℝ) * Real.log theoremCThreshold := calc
    (k : ℝ) * Real.log theoremCThreshold ≤ exponent * Real.log q := logBound
    _ ≤ exponent * (24 * Real.log 2) := mul_le_mul_of_nonneg_left logQ exponentPos.le
    _ = (24 * exponent) * Real.log 2 := by ac_rfl
    _ ≤ (6 * (k : ℝ)) * Real.log 2 := mul_le_mul_of_nonneg_right dim logTwoPos.le
    _ = (k : ℝ) * (6 * Real.log 2) := by ac_rfl
    _ < (k : ℝ) * Real.log theoremCThreshold := mul_lt_mul_of_pos_left logThreshold kPos
  exact (lt_irrefl _) contradiction

theorem pulsar44FailsLargeModulus (omega theta : ℝ)
    (weightLower : 1 ≤ omega) (idealFactorLower : 1 ≤ theta) :
    ¬hasLargeModulus 8380417 4 4 omega theta :=
  largeModulusFailsAtOrBelowTwoPow24 8380417 4 4 omega theta
    (by norm_num) (by norm_num) (by decide) (by decide) weightLower idealFactorLower

theorem pulsar65FailsLargeModulus (omega theta : ℝ)
    (weightLower : 1 ≤ omega) (idealFactorLower : 1 ≤ theta) :
    ¬hasLargeModulus 8380417 5 6 omega theta :=
  largeModulusFailsAtOrBelowTwoPow24 8380417 5 6 omega theta
    (by norm_num) (by norm_num) (by decide) (by decide) weightLower idealFactorLower

theorem pulsar87FailsLargeModulus (omega theta : ℝ)
    (weightLower : 1 ≤ omega) (idealFactorLower : 1 ≤ theta) :
    ¬hasLargeModulus 8380417 7 8 omega theta :=
  largeModulusFailsAtOrBelowTwoPow24 8380417 7 8 omega theta
    (by norm_num) (by norm_num) (by decide) (by decide) weightLower idealFactorLower

end Crypto.MLWE2026
