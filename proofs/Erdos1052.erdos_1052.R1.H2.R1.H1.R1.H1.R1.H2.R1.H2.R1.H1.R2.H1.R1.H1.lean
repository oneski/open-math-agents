import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.lean (already imported).
-- A step can only be proved: there is no disproof form.

/-!
3 the only repeated odd prime of the unitary perfect number n, exponent 13, and a = padicValNat 2 n an odd multiple
of 401 (a mod 802 = 401): there is no such n, so any bound works.

Hypotheses of the step that are used: n unitary perfect, 3 the only repeated odd prime, exponent of 3 equal to 13,
and a mod 802 = 401.  The others are not needed.

Argument (the forced-root method of the reduction, with a prime beyond its range 4.3 * 10^7).  As a is an odd
multiple of 401, 2^401 + 1 divides 2^a + 1.  The prime q = 18885983617 divides 2^401 + 1 (kernel arithmetic), so q
is a simple prime of n.  Odd primes other than 3 of p + 1 for a simple prime p are simple again:
  q + 1 = 2 * 31 * 304612639,  304612639 + 1 = 2^5 * 5 * 47 * 40507,  40507 + 1 = 2^2 * 13 * 19 * 41,
so 304612639, 40507, 13 and 41 are simple primes of n.  But 7 divides both 13 + 1 and 41 + 1: the prime 7 would
have two sources in the balance equation (2^a + 1)(1 + 3^13) prod (p + 1) = 2^(a+1) 3^13 prod p, which has 7 at
most once on the right.  Contradiction.

q and 304612639 are certified prime by Lucas certificates (q - 1 = 2^7 * 3^2 * 401 * 40883, primitive root 15;
304612639 - 1 = 2 * 3 * 11 * 37 * 124739, primitive root 7).

Lemmas used from the import chain: `facts`, `prime_dvd_prime_pow`, `kernel_balance_one` (reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1, by @adammcarter) and `two_pow_add_one_dvd_of_odd_mul` (reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1).  The derivation of the balance equation in `OMA.solution` follows the
lines of `main` of the reductions of this family.  `powMod` and `powMod_eq` (modular power, eight bits of the
exponent at a time) are copied from the team's file
swarm/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.lean (engine of @aroth01).
-/

namespace S47c401

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime_q : Nat.Prime 18885983617 :=
  lc 15 [2, 2, 2, 2, 2, 2, 2, 3, 3, 401, 40883]

theorem prime_r : Nat.Prime 304612639 :=
  lc 7 [2, 3, 11, 37, 124739]

/-- The class a = 401 mod 802 is impossible for the exponent 13. -/
theorem kill {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (h : m % (2 * 401) = 401) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, -, -, -, -, -⟩ := facts hP hK E
  have hd : 2 ^ 401 + 1 ∣ 2 ^ m + 1 := two_pow_add_one_dvd_of_odd_mul (d := 401) h
  have hq : 18885983617 ∣ 2 ^ 401 + 1 := by decide +kernel
  have gq : 18885983617 ∈ P :=
    S2 18885983617 prime_q (by norm_num) (hnz (by norm_num)) (hq.trans hd)
  have gr : 304612639 ∈ P :=
    S1 304612639 prime_r (by norm_num) (hnz (by norm_num)) 18885983617 gq (by norm_num)
  have gs : 40507 ∈ P :=
    S1 40507 (by norm_num) (by norm_num) (hnz (by norm_num)) 304612639 gr (by norm_num)
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 40507 gs (by norm_num)
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 40507 gs (by norm_num)
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41
    (by norm_num) (by norm_num)) (by norm_num)

end S47c401

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1.H1 := by
  refine ⟨0, fun n h hiff he b2 b3 hf hc hK b5 b6 => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, ha] at E
  exact S47c401.kill hP E (by omega)
