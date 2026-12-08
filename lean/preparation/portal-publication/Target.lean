import Mathlib.NumberTheory.Divisors

open scoped BigOperators

/-- A positive integer with a set of proper divisors summing to itself. -/
def q39Pseudoperfect (n : ℕ) : Prop :=
  0 < n ∧ ∃ S₀ : Finset ℕ, S₀ ⊆ n.properDivisors ∧ (∑ d ∈ S₀, d) = n

/-- A divisor sum of twice n that is closed under taking complementary divisors. -/
def q39StrongDivisorSum (n : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ n.divisors ∧ (∀ d ∈ n.divisors, d ∈ S ↔ n / d ∈ S) ∧
    (∑ d ∈ S, d) = 2 * n

def q39StronglyPseudoperfect (n : ℕ) : Prop :=
  q39Pseudoperfect n ∧ ∃ S : Finset ℕ, q39StrongDivisorSum n S

def q39ExtremelyStronglyPseudoperfect (n : ℕ) : Prop :=
  q39Pseudoperfect n ∧ ∃ T : Finset ℕ, q39StrongDivisorSum n T ∧ n ∈ T

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, q39StronglyPseudoperfect n → q39ExtremelyStronglyPseudoperfect n
