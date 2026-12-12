import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H2.R1
-- Credit: @tsik2011-dev

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

namespace OMA.Helpers69113H3

private theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem prime_1910094191 : Nat.Prime 1910094191 :=
  lc 11 [2, 5, 9349, 20431]

private theorem prime_126066216607 : Nat.Prime 126066216607 :=
  lc 3 [2, 3, 11, 1910094191] (by simp [prime_1910094191] <;> norm_num)

private theorem prime_15884343292483 : Nat.Prime 15884343292483 :=
  lc 2 [2, 3, 3, 7, 126066216607] (by simp [prime_126066216607] <;> norm_num)

private theorem prime_125960554963956072449 : Nat.Prime 125960554963956072449 :=
  lc 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 11, 15884343292483] (by simp [prime_15884343292483] <;> norm_num)

private def sq5Mod (p : ℕ) : ℕ → ℕ
  | 0 => 5 % p
  | k + 1 => (sq5Mod p k * sq5Mod p k) % p

private theorem sq5Mod_eq (p v : ℕ) : sq5Mod p v = 5 ^ (2 ^ v) % p := by
  induction v with
  | zero => simp [sq5Mod]
  | succ k ih =>
    simp [sq5Mod, ih, pow_succ, pow_mul, Nat.mul_mod]

private theorem dvd_one_add_five_pow_two_pow {p v : ℕ} (h : (1 + sq5Mod p v) % p = 0) :
    p ∣ 1 + 5 ^ (2 ^ v) := by
  rw [sq5Mod_eq, Nat.add_mod_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem five_pow_two_pow_dvd {e v : ℕ} (hev : e % 2 ^ (v + 1) = 2 ^ v) :
    1 + 5 ^ (2 ^ v) ∣ 1 + 5 ^ e := by
  let q := e / 2 ^ (v + 1)
  have he_eq : e = 2 ^ v * (2 * q + 1) := by
    have hdiv : e = 2 ^ (v + 1) * q + e % 2 ^ (v + 1) := (Nat.div_add_mod e (2 ^ (v + 1))).symm
    have h2 : 2 ^ (v + 1) = 2 ^ v * 2 := pow_succ 2 v
    rw [hev, h2] at hdiv
    linarith
  have hodd : Odd (2 * q + 1) := ⟨q, rfl⟩
  have hpow : (5 ^ (2 ^ v)) ^ (2 * q + 1) + 1 ^ (2 * q + 1) = 5 ^ e + 1 := by
    rw [one_pow, ← pow_mul, ← he_eq]
  rw [add_comm (1 : ℕ) (5 ^ (2 ^ v)), add_comm (1 : ℕ) (5 ^ e), ← hpow]
  exact hodd.nat_add_dvd_pow_add_pow (5 ^ (2 ^ v)) 1

private theorem obs_e_mod3 {e v p : ℕ} {P : Finset ℕ}
    (s7 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({5} : Finset ℕ) → c ∣ 1 + 5 ^ e → c ∈ P)
    (cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hdiv : (1 + sq5Mod p v) % p = 0) (h3p : 3 ∣ p + 1) : e % 2 ^ (v + 1) ≠ 2 ^ v := by
  intro hev
  have hpe : p ∣ 1 + 5 ^ e := (dvd_one_add_five_pow_two_pow hdiv).trans (five_pow_two_pow_dvd hev)
  have hpP : p ∈ P := s7 p hp hp2 (fun h => hp5 (Finset.mem_singleton.mp h)) hpe
  exact cleanP p hpP h3p

end OMA.Helpers69113H3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H2_R1.H3 := by
  refine ⟨0, fun n hn hrepeat _ _ _ _ _ _ clean _ he12 => ?_⟩
  exfalso
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  obtain ⟨_, _, _, _, _, _, s7, _⟩ := facts hp (hK5 (n.factorization 5)) balance
  have cleanP : ∀ q ∈ P, ¬ 3 ∣ q + 1 := by
    intro q hq
    exact clean q ((memP q).mp hq).1 ((memP q).mp hq).2.1 ((memP q).mp hq).2.2
  have hne := OMA.Helpers69113H3.obs_e_mod3 (v := 12) (p := 125960554963956072449) s7 cleanP
    OMA.Helpers69113H3.prime_125960554963956072449 (by decide) (by decide) (by decide) (by decide)
  exact hne (by simpa using he12)
