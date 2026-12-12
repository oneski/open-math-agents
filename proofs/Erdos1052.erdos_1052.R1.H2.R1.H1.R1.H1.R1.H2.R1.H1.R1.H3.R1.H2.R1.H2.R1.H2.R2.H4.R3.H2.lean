import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic.ReduceModChar

/-!
Every odd prime other than 3 occurs at most once in the unitary balance.
For each exponent class, divisors of the power of two plus one force primes
whose successors together contribute at least two factors of 5.
-/

namespace OMA.Erdos1052FourClasses

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem prime54447460513 : Nat.Prime 54447460513 :=
  lc 11 [2, 2, 2, 2, 2, 3, 373, 1520539]

theorem prime878184847 : Nat.Prime 878184847 :=
  lc 3 [2, 3, 3, 7, 11, 11, 57601]

theorem prime24403009 : Nat.Prime 24403009 := by norm_num

theorem prime63134083 : Nat.Prime 63134083 :=
  lc 5 [2, 3, 3, 11, 419, 761]

theorem prime1894022491 : Nat.Prime 1894022491 :=
  lc 2 [2, 3, 5, 63134083] (by simp [prime63134083] <;> norm_num)

theorem prime731920514270015831393 : Nat.Prime 731920514270015831393 :=
  lc 3 [2, 2, 2, 2, 2, 17, 271, 2621263, 1894022491] (by simp [prime1894022491] <;> norm_num)

theorem prime95096321 : Nat.Prime 95096321 :=
  lc 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 11, 307]

theorem prime2289009015169 : Nat.Prime 2289009015169 :=
  lc 13 [2, 2, 2, 2, 2, 2, 2, 3, 307, 1117, 17383]

theorem prime91121281 : Nat.Prime 91121281 :=
  lc 23 [2, 2, 2, 2, 2, 2, 2, 3, 5, 47459]

theorem prime59741803560483780592286849 : Nat.Prime 59741803560483780592286849 :=
  lc 3 [2, 2, 2, 2, 2, 2, 2, 11, 67, 337, 17989, 1146421, 91121281] (by simp [prime91121281] <;> norm_num)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

lemma impossibleClass {a e k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hk : k ∈ ({373, 271, 307, 337} : Finset ℕ)) (ha : a % (16 * k) = 8 * k) : False := by
  have hd : 2 ^ (8 * k) + 1 ∣ 2 ^ a + 1 :=
    two_pow_add_one_dvd_of_odd_mul (by simpa only [← Nat.mul_assoc] using ha)
  obtain ⟨nextPrime, powerPrime, uniqueSource, _, _, noSquare, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := e) Nat.prime_three) balance
  have outside {q : ℕ} (hq : 3 < q) : q ∉ ({3} : Finset ℕ) := by
    simpa only [Finset.mem_singleton] using (show q ≠ 3 by omega)
  have seed {q : ℕ} (hp : q.Prime) (hq : 3 < q) (hdiv : q ∣ 2 ^ (8 * k) + 1) : q ∈ P :=
    powerPrime q hp (by omega) (outside hq) (hdiv.trans hd)
  have step {p q : ℕ} (hmem : p ∈ P) (hp : q.Prime) (hq : 3 < q) (hdiv : q ∣ p + 1) : q ∈ P :=
    nextPrime q hp (by omega) (outside hq) p hmem hdiv
  have oneSource := uniqueSource 5 (by norm_num) (by decide) (outside (by decide))
  have no25 := noSquare 5 (by norm_num) (by decide) (outside (by decide))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · have h₁ := seed prime54447460513 (by decide) (by decide +kernel)
    have h₂ := step h₁ prime878184847 (by decide) (by decide)
    have h₃ := step h₂ (show Nat.Prime 1167799 by norm_num) (by decide) (by decide)
    exact no25 _ h₃ (by decide)
  · have h₁ := seed prime24403009 (by decide) (by decide +kernel)
    have h₂ := seed prime731920514270015831393 (by decide) (by decide +kernel)
    have h₃ := step h₂ (show Nat.Prime 29 by norm_num) (by decide) (by decide)
    exact (by decide : (24403009 : ℕ) ≠ 29) (oneSource _ h₁ _ h₃ (by decide) (by decide))
  · have h₁ := seed prime95096321 (by decide) (by decide +kernel)
    have h₂ := seed prime2289009015169 (by decide) (by decide +kernel)
    have h₃ := step h₁ (show Nat.Prime 89 by norm_num) (by decide) (by decide)
    exact (by decide : (89 : ℕ) ≠ 2289009015169) (oneSource _ h₃ _ h₂ (by decide) (by decide))
  · have h₁ := seed prime59741803560483780592286849 (by decide) (by decide +kernel)
    exact no25 _ h₁ (by decide)

end OMA.Erdos1052FourClasses

open OMA.Erdos1052FourClasses
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3.H2 := by
  refine ⟨0, ?_⟩
  rintro n hn hrepeated ⟨k, hk, ha⟩
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3 : 3 ∣ n := (by decide : 3 ∣ 3 ^ 2).trans ((hrepeated 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  have simple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrepeated p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3mem (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact impossibleClass hP balance hk ha
