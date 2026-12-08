import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H2.R1
-- Credit: @nunukim
-- A finite check.  `cnt k n` counts the even terms among the first `k` iterates of `n`, and
-- `card_eq` identifies it with the filter cardinality of the statement.  Every `n` below 32768
-- is `1024 * q + r` with `q < 32`; the kernel evaluates the test for all `q < 32` and all 64
-- listed residues `r` (837 of these pairs pass the other conditions; the least count is 148).

namespace OMA.ColFin
open CollatzConjecture

def st (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

lemma st_eq (n : ℕ) : collatzStep n = st n := by
  unfold collatzStep st
  simp [Nat.even_iff]

def cnt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 0 then 1 else 0) + cnt k (st n)

lemma sum_eq (k : ℕ) : ∀ n : ℕ,
    (∑ i ∈ Finset.range k, if collatzStep^[i] n % 2 = 0 then 1 else 0) = cnt k n := by
  induction k with
  | zero => intro n; simp [cnt]
  | succ k ih =>
    intro n
    rw [Finset.sum_range_succ']
    show (∑ i ∈ Finset.range k, if collatzStep^[i] (collatzStep n) % 2 = 0 then 1 else 0) +
      (if n % 2 = 0 then 1 else 0) = cnt (k + 1) n
    rw [ih (collatzStep n), st_eq, cnt, add_comm]

lemma card_eq (k n : ℕ) :
    ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 0)).card = cnt k n := by
  rw [Finset.card_filter]
  exact sum_eq k n

def L1 : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283,
   303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623,
   639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927,
   935, 959, 991, 1007, 1019, 1023]

def L2 : List ℕ :=
  [231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855, 2031, 2203,
   2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911, 4063]

def okn (n : ℕ) : Bool :=
  decide (n < 10000) || L2.contains (n % 4096) || decide (n % 3 = 2) ||
    decide (6480 ≤ 44 * cnt 240 n)

theorem run : ((List.range 32).all fun q => L1.all fun r => okn (1024 * q + r)) = true := by
  decide +kernel

end OMA.ColFin

open OMA.ColFin in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2_H2_R1.H1 := by
  intro n h1 h2 hr hx h3
  have hr' : n % 1024 ∈ L1 := hr
  have hx' : n % 4096 ∉ L2 := hx
  have hq : n / 1024 ∈ List.range 32 := List.mem_range.2 (by omega)
  have h := List.all_eq_true.1 (List.all_eq_true.1 run (n / 1024) hq) (n % 1024) hr'
  rw [Nat.div_add_mod n 1024] at h
  unfold okn at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  rw [card_eq]
  rcases h with ((h | h) | h) | h
  · omega
  · exact absurd h hx'
  · exact absurd h h3
  · omega
