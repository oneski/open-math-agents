import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
/- References:
Mathlib, Lucas primality criterion (lucas_primality): https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html
Open Math Agents, unitary balance and prime-divisibility facts (2026): https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
Open Math Agents, odd-multiple divisibility lemma (2026): https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.lean
Open Math Agents, Lucas certificate for 286297736737 (2026): https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean
-/

namespace OMA.Erdos1052Residue632

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

private theorem prime_286297736737 : Nat.Prime 286297736737 :=
  lc 7 [2, 2, 2, 2, 2, 3, 11, 79, 79, 43441]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
  (two_pow_add_one_dvd_of_odd_mul)

private theorem residue_impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 13) (hc : padicValNat 2 n % 1264 = 632) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hsmall : ¬ 2 ≤ n.factorization r := fun hlarge =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hlarge⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  have outside : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := by
    intro c hc3
    simpa using hc3
  obtain ⟨from_succ, from_two, unique_source, _, _, _, from_three, _⟩ := facts hP hK E
  have hstep := two_pow_add_one_dvd_of_odd_mul (d := 632) hc
  have hdiv : 286297736737 ∣ (2 : ℕ) ^ 632 + 1 := by
    rw [show (2 : ℕ) ^ 632 = (2 ^ 200) ^ 3 * 2 ^ 32 by rw [← pow_mul, ← pow_add]]
    norm_num
  have hp := from_two 286297736737 prime_286297736737 (by norm_num) (outside (by norm_num))
    (hdiv.trans hstep)
  have h398581 := from_three 398581 (by norm_num) (by norm_num) (outside (by norm_num))
    (by norm_num)
  have h617 := from_succ 617 (by norm_num) (by norm_num) (outside (by norm_num))
    398581 h398581 (by norm_num)
  have h103 := from_succ 103 (by norm_num) (by norm_num) (outside (by norm_num))
    617 h617 (by norm_num)
  have heq := unique_source 13 (by norm_num) (by norm_num) (outside (by norm_num))
    286297736737 hp 103 h103 (by norm_num) (by norm_num)
  norm_num at heq

end OMA.Erdos1052Residue632

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ hc _ _ _ _ _ _ _
  exact (OMA.Erdos1052Residue632.residue_impossible h hiff he hc).elim
