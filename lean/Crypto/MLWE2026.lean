import Init
import Init.Omega

/-!
Arithmetic for the initial filtration query in Anthropic Paper 1
(Theorem 11.14(b), Corollary 12.2, and Remark 23.9). The paper supplies
the sampler-rank bound. This file checks its concrete exponent.

Maps to `lux.network/pulsar/pkg/pulsar/params.go` and
`lux.network/corona/sign/config.go`.
-/
namespace Crypto.MLWE2026

/-- The search lattice has module rank `d + m`. Its first list-decoding
    filtration query uses an embedding with one extra coordinate. -/
def initialFiltrationRank (d m : Nat) : Nat := d + m + 1

/-- Base-two exponent of the sampler-rank threshold at ring degree 256. -/
def samplerRankExponent (d m : Nat) : Nat :=
  8 * (52 * initialFiltrationRank d m ^ 2)

theorem samplerRankThreshold (d m : Nat) :
    256 ^ (52 * initialFiltrationRank d m ^ 2) = 2 ^ samplerRankExponent d m := by
  exact (Nat.pow_mul 2 8 (52 * initialFiltrationRank d m ^ 2)).symm

/-- Cross-check against the ML-KEM-512 calculation in Paper 1 §12.5. -/
theorem mlKem512SamplerRankExponent : samplerRankExponent 2 2 = 10400 := rfl

theorem pulsar44SamplerRankExponent : samplerRankExponent 4 4 = 33696 := rfl
theorem pulsar65SamplerRankExponent : samplerRankExponent 5 6 = 59904 := rfl
theorem pulsar87SamplerRankExponent : samplerRankExponent 7 8 = 106496 := rfl
theorem coronaSamplerRankExponent : samplerRankExponent 7 8 = 106496 := rfl

/-- Prefix list encoding, following Anthropic's `BinaryTree.list` and
    `prefixCode`. Each input item is an already encoded coordinate entry. -/
def encodeCoordinateList : List (List Bool) → List Bool
  | [] => [false]
  | item :: rest => true :: (item ++ encodeCoordinateList rest)

theorem coordinateCountLeEncodedBits (items : List (List Bool)) :
    items.length ≤ (encodeCoordinateList items).length := by
  induction items with
  | nil => decide
  | cons item rest ih =>
    simp only [encodeCoordinateList, List.length_cons, List.length_append]
    omega

/-- Explicitly representing the sampler reply requires more than the
    available 64-bit words. The rank premise is the paper's bound on the
    second-stage call when the stated construction reaches it. -/
theorem samplerReplyExceedsWordBudget (d m words budgetExponent : Nat)
    (items : List (List Bool))
    (rankBound : 2 ^ samplerRankExponent d m < items.length)
    (wordBudget : words ≤ 2 ^ budgetExponent)
    (exponentBound : 6 + budgetExponent ≤ samplerRankExponent d m) :
    64 * words < (encodeCoordinateList items).length := by
  have capacity : 64 * words ≤ 2 ^ samplerRankExponent d m := calc
    64 * words ≤ 64 * 2 ^ budgetExponent := Nat.mul_le_mul_left 64 wordBudget
    _ = 2 ^ (6 + budgetExponent) := (Nat.pow_add 2 6 budgetExponent).symm
    _ ≤ 2 ^ samplerRankExponent d m :=
      Nat.pow_le_pow_right (by decide) exponentBound
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt capacity rankBound)
    (coordinateCountLeEncodedBits items)

theorem pulsar65ReplyExceedsWordBudget (words : Nat) (items : List (List Bool))
    (rankBound : 2 ^ samplerRankExponent 5 6 < items.length)
    (wordBudget : words ≤ 2 ^ 59898) :
    64 * words < (encodeCoordinateList items).length :=
  samplerReplyExceedsWordBudget 5 6 words 59898 items rankBound wordBudget
    (by
      rw [pulsar65SamplerRankExponent]
      decide)

theorem coronaReplyExceedsWordBudget (words : Nat) (items : List (List Bool))
    (rankBound : 2 ^ samplerRankExponent 7 8 < items.length)
    (wordBudget : words ≤ 2 ^ 106490) :
    64 * words < (encodeCoordinateList items).length :=
  samplerReplyExceedsWordBudget 7 8 words 106490 items rankBound wordBudget
    (by
      rw [coronaSamplerRankExponent]
      decide)

/-- Compare the explicit sample against a common reference capacity.
    The dimensions (7, 8) apply to both Pulsar-87 and Corona. -/
theorem luxSamplerReplyExceedsReferenceBudget (d m words : Nat)
    (items : List (List Bool))
    (dimensions : (d, m) = (4, 4) ∨ (d, m) = (5, 6) ∨ (d, m) = (7, 8))
    (rankBound : 2 ^ samplerRankExponent d m < items.length)
    (wordBudget : words ≤ 2 ^ 1000) :
    64 * words < (encodeCoordinateList items).length := by
  apply samplerReplyExceedsWordBudget d m words 1000 items rankBound wordBudget
  rcases dimensions with h | h | h <;>
    cases h <;> decide

end Crypto.MLWE2026
