import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1

/-!
# Pre-verified proof of PR #39474 H1 (`Erdos1052...R1.H2.R1.H4.R1.H2.R1.H2.R1.H1`)
Credit: @DPS0340 (Pratt certificate verifier adapted from merged `OMA.Helpers` by @aroth01)
-/

namespace Scratch39474H1

theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem p212601841 : Nat.Prime 212601841 :=
  lc 34 [2, 2, 2, 2, 3, 5, 11, 11, 7321]

theorem p55527473 : Nat.Prime 55527473 :=
  lc 3 [2, 2, 2, 2, 7, 11, 13, 3467]

theorem p2649263870814793 : Nat.Prime 2649263870814793 :=
  lc 5 [2, 2, 2, 3, 7, 11, 724573, 1978523]

theorem p1484344427 : Nat.Prime 1484344427 :=
  lc 2 [2, 17, 1597, 27337]

theorem p20780821979 : Nat.Prime 20780821979 :=
  lc 2 [2, 7, 1484344427] (by simp [p1484344427] <;> norm_num)

theorem p9768997162071483134919121 : Nat.Prime 9768997162071483134919121 :=
  lc 47 [2, 2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 19, 37, 1117, 7321, 10657, 20113]

theorem p59719399 : Nat.Prime 59719399 :=
  lc 11 [2, 3, 859, 11587]

theorem p641625222857 : Nat.Prime 641625222857 :=
  lc 3 [2, 2, 2, 17, 79, 59719399] (by simp [p59719399] <;> norm_num)

theorem p1990415149 : Nat.Prime 1990415149 :=
  lc 2 [2, 2, 3, 17, 19, 37, 13879]

theorem p2004414397 : Nat.Prime 2004414397 :=
  lc 2 [2, 2, 3, 23, 41, 177131]

theorem p78946537 : Nat.Prime 78946537 :=
  lc 5 [2, 2, 2, 3, 3289439]

theorem p1190114624268929 : Nat.Prime 1190114624268929 :=
  lc 3 [2, 2, 2, 2, 2, 2, 2, 117773, 78946537] (by simp [p78946537] <;> norm_num)

theorem p656943272596448809 : Nat.Prime 656943272596448809 :=
  lc 7 [2, 2, 2, 3, 23, 1190114624268929] (by simp [p1190114624268929] <;> norm_num)

private lemma odd_mul_mod {e k : ℕ} (he4 : e % 4 = 2) (hk_odd : k % 2 = 1) (hk : k ∣ e / 2) :
    e % (2 * (2 * k)) = 2 * k := by
  obtain ⟨q, hq⟩ := hk
  have he : e = 2 * (e / 2) := by omega
  rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
  · exfalso
    have : (e / 2) % 2 = 0 := by rw [hq, Nat.mul_mod, hq0]; simp
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
    have he' : e = (2 * (2 * k)) * t + 2 * k := by rw [he, hq]; ring
    rw [he', Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 2000000 in
theorem no_small_odd_div_half_exp {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he4 : n.factorization 11 % 4 = 2) (hn13 : ¬ 13 ∣ n) :
    ∀ k ∈ ([3, 5, 7, 11, 13, 17, 19, 23] : List ℕ), ¬ k ∣ n.factorization 11 / 2 := by
  have hn0 : n ≠ 0 := h.2.ne'
  have he_pos : n.factorization 11 ≠ 0 := by omega
  have h11_mem : 11 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 11 → n.factorization r = 1 := by
    intro r hr hr2 hr11
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt2 : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr11 ((hiff r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h11_mem (by decide) hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  set e := n.factorization 11
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ e → c ∈ ({11} : Finset ℕ) :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, -, S3, -, -, S6, S7, -⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP hK E
  have hK2 : 1 + 11 ^ 2 ∣ 1 + 11 ^ e :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (by omega)
  have h61 : 61 ∈ P :=
    S7 61 (by norm_num) (by decide) (by simp) (dvd_trans (⟨2, by decide +kernel⟩ : 61 ∣ 1 + 11 ^ 2) hK2)
  intro k hk_mem hk_dvd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk_mem
  rcases hk_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have h13P : 13 ∈ P := S7 13 (by norm_num) (by decide) (by simp)
      (dvd_trans (⟨136274, by decide +kernel⟩ : 13 ∣ 1 + 11 ^ 6) hd)
    exact hn13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h13P).1))
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have hp1 : 212601841 ∈ P := S7 212601841 p212601841 (by decide) (by simp)
      (dvd_trans (⟨122, by decide +kernel⟩ : 212601841 ∣ 1 + 11 ^ 10) hd)
    have h29 : 29 ∈ P := S1 29 (by norm_num) (by decide) (by simp) 212601841 hp1 ⟨7331098, by decide +kernel⟩
    have h149 : 149 ∈ P := S1 149 (by norm_num) (by decide) (by simp) 212601841 hp1 ⟨1426858, by decide +kernel⟩
    exact (by decide : 29 ≠ 149) (S3 3 (by norm_num) (by decide) (by simp) 29 h29 149 h149 (by norm_num) (by norm_num))
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have h29 : 29 ∈ P := S7 29 (by norm_num) (by decide) (by simp)
      (dvd_trans (⟨13094821847698, by decide +kernel⟩ : 29 ∣ 1 + 11 ^ 14) hd)
    have hp1 : 55527473 ∈ P := S7 55527473 p55527473 (by decide) (by simp)
      (dvd_trans (⟨6838954, by decide +kernel⟩ : 55527473 ∣ 1 + 11 ^ 14) hd)
    exact (by decide : 29 ≠ 55527473) (S3 3 (by norm_num) (by decide) (by simp) 29 h29 55527473 hp1 (by norm_num) ⟨18509158, by decide +kernel⟩)
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have hp1 : 2649263870814793 ∈ P := S7 2649263870814793 p2649263870814793 (by decide) (by simp)
      (dvd_trans (⟨30726554, by decide +kernel⟩ : 2649263870814793 ∣ 1 + 11 ^ 22) hd)
    have hp2 : 20780821979 ∈ P := S1 20780821979 p20780821979 (by decide) (by simp)
      2649263870814793 hp1 ⟨127486, by decide +kernel⟩
    exact S6 3 (by norm_num) (by decide) (by simp) 20780821979 hp2 ⟨2308980220, by decide +kernel⟩
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have hp1 : 9768997162071483134919121 ∈ P := S7 9768997162071483134919121 p9768997162071483134919121 (by decide) (by simp)
      (dvd_trans (⟨122, by decide +kernel⟩ : 9768997162071483134919121 ∣ 1 + 11 ^ 26) hd)
    have h929 : 929 ∈ P := S1 929 (by norm_num) (by decide) (by simp)
      9768997162071483134919121 hp1 ⟨10515605126018819305618, by decide +kernel⟩
    exact (by decide : 61 ≠ 929) (S3 31 (by norm_num) (by decide) (by simp) 61 h61 929 h929 (by norm_num) (by norm_num))
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have h137 : 137 ∈ P := S7 137 (by norm_num) (by decide) (by simp)
      (dvd_trans (⟨1864793420574933500372404713572266, by decide +kernel⟩ : 137 ∣ 1 + 11 ^ 34) hd)
    have hp1 : 641625222857 ∈ P := S7 641625222857 p641625222857 (by decide) (by simp)
      (dvd_trans (⟨398171221326354207556906, by decide +kernel⟩ : 641625222857 ∣ 1 + 11 ^ 34) hd)
    exact (by decide : 137 ≠ 641625222857) (S3 3 (by norm_num) (by decide) (by simp) 137 h137 641625222857 hp1 (by norm_num) ⟨213875074286, by decide +kernel⟩)
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have hp1 : 1990415149 ∈ P := S7 1990415149 p1990415149 (by decide) (by simp)
      (dvd_trans (⟨1879223209467921603382288016018, by decide +kernel⟩ : 1990415149 ∣ 1 + 11 ^ 38) hd)
    exact S6 5 (by norm_num) (by decide) (by simp) 1990415149 hp1 ⟨79616606, by decide +kernel⟩
  · have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 11)
      (odd_mul_mod he4 (by decide) hk_dvd)
    have hp1 : 2004414397 ∈ P := S7 2004414397 p2004414397 (by decide) (by simp)
      (dvd_trans (⟨400014748315606702146398290246056456146, by decide +kernel⟩ : 2004414397 ∣ 1 + 11 ^ 46) hd)
    have hp2 : 656943272596448809 ∈ P := S7 656943272596448809 p656943272596448809 (by decide) (by simp)
      (dvd_trans (⟨1220493996943120200953299130618, by decide +kernel⟩ : 656943272596448809 ∣ 1 + 11 ^ 46) hd)
    exact (by decide : 2004414397 ≠ 656943272596448809) (S3 7 (by norm_num) (by decide) (by simp)
      2004414397 hp1 656943272596448809 hp2 ⟨286344914, by decide +kernel⟩ ⟨93849038942349830, by decide +kernel⟩)

end Scratch39474H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := Scratch39474H1.no_small_odd_div_half_exp
