import Target
import Mathlib.Tactic.NormNum.Prime

-- The nontrivial pairs are indexed by the divisors of 240 other than 1.
def Q39.small : List ℕ :=
  [240, 120, 80, 60, 48, 40, 30, 24, 20, 16, 15, 12, 10, 8, 6, 5, 4, 3, 2]

def Q39.pairs (l : List ℕ) : List ℕ :=
  l.flatMap fun d => [d, 683 * (240 / d)]

theorem Q39.divs : Nat.divisors 163920 = (Q39.pairs (1 :: Q39.small)).toFinset := by
  apply Finset.Subset.antisymm
  · intro d hd
    have h : d ∣ 683 * 240 := (Nat.mem_divisors.mp hd).1
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
    have hap : a ∈ Nat.divisors 683 := Nat.mem_divisors.mpr ⟨ha, by decide⟩
    rw [(show Nat.Prime 683 by norm_num).divisors] at hap
    have hb' : b ∈ Nat.divisors 240 := Nat.mem_divisors.mpr ⟨hb, by decide⟩
    have hfull : ∀ u ∈ ({1,683} : Finset ℕ), ∀ v ∈ Nat.divisors 240,
        u * v ∈ (Q39.pairs (1 :: Q39.small)).toFinset := by decide +kernel
    exact hfull a hap b hb'
  · have hf : ∀ d ∈ (Q39.pairs (1 :: Q39.small)).toFinset, d ∣ 163920 := by decide
    exact fun d hd => Nat.mem_divisors.mpr ⟨hf d hd, by decide⟩

theorem Q39.strong : q39StronglyPseudoperfect 163920 := by
  constructor
  · refine ⟨by decide, {81960, 54640, 27320}, ?_, by decide⟩
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> rw [Nat.mem_properDivisors] <;> decide
  · refine ⟨{2, 3, 4, 5, 6, 8, 10, 15, 16, 20, 24, 30, 40, 60, 80,
        120, 240, 683, 1366, 2049, 2732, 4098, 5464, 6830, 8196,
        10245, 10928, 16392, 20490, 27320, 32784, 40980, 54640, 81960}, ?_⟩
    unfold q39StrongDivisorSum
    rw [Q39.divs]
    decide

-- Record the two sums separately to prune the search by both coordinates.
def Q39.possible : List ℕ → ℕ → ℕ → Bool
  | [], a, b => a == 0 && b == 0
  | d :: l, a, b =>
    Q39.possible l a b ||
      (decide (d ≤ a) && decide (240 / d ≤ b) && Q39.possible l (a - d) (b - 240 / d))

theorem Q39.split (T : Finset ℕ) (l : List ℕ)
    (hc : ∀ d ∈ l, d ∈ T ↔ 683 * (240 / d) ∈ T) :
    ∃ a b : ℕ, a ≤ l.sum ∧
      ((Q39.pairs l).map (fun d => if d ∈ T then 0 else d)).sum = a + 683 * b ∧
      Q39.possible l a b = true := by
  induction l with
  | nil => exact ⟨0, 0, by decide, rfl, rfl⟩
  | cons d l ih =>
    obtain ⟨a, b, ha, hs, hp⟩ := ih (fun x hx => hc x (List.mem_cons_of_mem d hx))
    have he := hc d (by simp)
    change ((l.flatMap fun x => [x, 683 * (240 / x)]).map _).sum = _ at hs
    by_cases hd : d ∈ T
    · refine ⟨a, b, ?_, ?_, ?_⟩
      · rw [List.sum_cons]
        omega
      · simp [Q39.pairs, hd, he.mp hd, hs]
      · simp [Q39.possible, hp]
    · refine ⟨d + a, 240 / d + b, ?_, ?_, ?_⟩
      · rw [List.sum_cons]
        omega
      · have hn := mt he.mpr hd
        simp [Q39.pairs, hd, hn, hs]
        omega
      · simp [Q39.possible, hp]

theorem Q39.impossible : Q39.possible Q39.small 61 265 = false := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨_, T, ⟨ht, hc, hs⟩, hn⟩ := h 163920 Q39.strong
  have hone : 1 ∈ T := (hc 1 (by rw [Q39.divs]; decide)).mpr hn
  have hpair : ∀ d ∈ Q39.small, d ∈ T ↔ 683 * (240 / d) ∈ T := by
    have hcalc : ∀ d ∈ Q39.small, d ∈ (Q39.pairs (1 :: Q39.small)).toFinset ∧
        163920 / d = 683 * (240 / d) := by decide
    intro d hd
    obtain ⟨hm, he⟩ := hcalc d hd
    rw [← he]
    exact hc d (by rw [Q39.divs]; exact hm)
  -- Omitted pairs sum to 181056. Their small coordinates total at most 743.
  obtain ⟨a, b, ha, hab, hp⟩ := Q39.split T Q39.small hpair
  have htotal : (∑ d ∈ Nat.divisors 163920, d) = 508896 := by rw [Q39.divs]; decide
  have hsum := Finset.sum_sdiff (f := fun d => d) ht
  rw [hs, htotal, Q39.divs, Finset.sdiff_eq_filter, Finset.sum_filter,
    List.sum_toFinset _ (by decide : (Q39.pairs (1 :: Q39.small)).Nodup)] at hsum
  simp only [ite_not] at hsum
  change ((1 :: 163920 :: Q39.pairs Q39.small).map
    (fun d => if d ∈ T then 0 else d)).sum + _ = _ at hsum
  simp only [List.map_cons, List.sum_cons, hone, hn, ite_true, zero_add, hab] at hsum
  have hbound : Q39.small.sum = 743 := by decide
  have ea : a = 61 := by omega
  have eb : b = 265 := by omega
  rw [ea, eb, Q39.impossible] at hp
  exact Bool.noConfusion hp
