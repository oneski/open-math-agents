import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! For the four-repeated-prime branch of Erdős 1052, exclude three odd multipliers of the binary
exponent by forcing more than four repeated primes. Then a finite multiplicative-order test excludes
all seed primes below 46337 and the exceptional seed 137089. The factors for multipliers 31, 55,
and 157 can be found in FactorDB. The order test and the observation about a simple prime congruent
to 2 modulo 3 use the method from the sibling reduction attributed to Pixelstorm44. -/
namespace Seed72Pratt
theorem lc {p : ℕ} (a : ZMod p) (L : List ℕ) (hL : ∀ q ∈ L, q.Prime := by norm_num) (h : p - 1 = L.prod := by norm_num)
    (h1 : a ^ (p - 1) = 1 := by reduce_mod_char)
    (h2 : ∀ q ∈ L, a ^ ((p - 1) / q) ≠ 1 := by simp; reduce_mod_char; decide) : p.Prime := by
  refine lucas_primality p a h1 fun q hq hd => ?_
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp (h ▸ hd)
  rw [(Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx]
  exact h2 x hx

theorem pr_14081 : Nat.Prime 14081 := by norm_num

theorem pr_40193 : Nat.Prime 40193 := by norm_num

theorem pr_286721 : Nat.Prime 286721 := by norm_num

theorem pr_4829441 : Nat.Prime 4829441 := by norm_num

theorem pr_2533457791 : Nat.Prime 2533457791 :=
  lc 3 [2, 3, 3, 3, 5, 9383177]

theorem pr_43609206983 : Nat.Prime 43609206983 :=
  lc 5 [2, 11, 29, 68352989]

theorem pr_122103273541 : Nat.Prime 122103273541 :=
  lc 2 [2, 2, 3, 5, 23, 88480633]

theorem pr_34921536232727 : Nat.Prime 34921536232727 :=
  lc 5 [2, 11, 13, 122103273541] (by simp [pr_122103273541] <;> norm_num)

theorem pr_10346106141738378659 : Nat.Prime 10346106141738378659 :=
  lc 2 [2, 317, 6441307, 2533457791] (by simp [pr_2533457791] <;> norm_num)

theorem pr_20692212283476757319 : Nat.Prime 20692212283476757319 :=
  lc 7 [2, 10346106141738378659] (by simp [pr_10346106141738378659] <;> norm_num)

theorem pr_320045417639432209714433 : Nat.Prime 320045417639432209714433 :=
  lc 3 [2, 2, 2, 2, 2, 2, 2, 2, 157, 228023, 34921536232727] (by simp [pr_34921536232727] <;> norm_num)

theorem pr_87529799048005908903783316481 : Nat.Prime 87529799048005908903783316481 :=
  lc 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 157, 239, 7211, 131711, 43609206983] (by simp [pr_43609206983] <;> norm_num)

theorem pr_12336233736216589035035405211169537 : Nat.Prime 12336233736216589035035405211169537 :=
  lc 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 569, 44008897, 20692212283476757319] (by simp [pr_20692212283476757319] <;> norm_num)

end Seed72Pratt

namespace Seed72

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- The 540-digit cofactor of 2^1984+1 after 7937, 274177, 67280421310721 and P35. -/
def C : ℕ := 969957499188798600717129978942623736188172070655950832162592549784719981235369758584952838974449532091384258019810063797480170406639759666032700981648527052479943140916967971710471338313256728238597749113733156483161435911027890970076252231021383793767227412047459740656846747842622071888391374509849750953482348320338755938103895649486525523767824470910367347328413967182178795314549517558949956939017685419500500363457779463964880541500831782702314786691670451485673529119258246953429911454971402038875199917791414040348170180182070947329

private theorem src {n q c : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hc : c ∣ 1 + q ^ n.factorization q) : c ∣ 2 * n := by
  rw [← prod_eq_two_mul h]
  exact hc.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq)

private theorem two_src {n q1 q2 c : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq1 : q1 ∈ n.primeFactors) (hq2 : q2 ∈ n.primeFactors) (hne : q1 ≠ q2)
    (h1 : c ∣ 1 + q1 ^ n.factorization q1) (h2 : c ∣ 1 + q2 ^ n.factorization q2) :
    c * c ∣ 2 * n := by
  rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ hq1,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hq2⟩), ← mul_assoc]
  exact Dvd.dvd.mul_right (mul_dvd_mul h1 h2) _

private theorem simple {n q : ℕ} (hn0 : n ≠ 0) (pr : q.Prime) (hq : q ∣ n) (h1 : ¬ q^2 ∣ n) :
    n.factorization q = 1 := by
  have a := (pr.pow_dvd_iff_le_factorization hn0).not.mp h1
  have b := (pr.dvd_iff_one_le_factorization hn0).mp hq
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem no31 (n a : ℕ) (ha : a = padicValNat 2 n) (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hz : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (h11 : ¬ 11 ∣ n) (h64 : a % 128 = 64) (_m1 : 67280421310721 ∈ S)
    (_m2 : 137089 ∈ S) (_prod : 2501/2500 < ∏ z ∈ S, (1 + 5/(z:ℚ))) (card : S.card = 4)
    (_n3 : ¬ 3 ∣ a) (_n13 : ¬ 13 ∣ a) (_n23 : ¬ 23 ∣ a)
    (hP : Nat.Prime 12336233736216589035035405211169537) : ¬ 31 ∣ a := by
  intro h31
  have hn0 : n ≠ 0 := hn.2.ne'
  have mem (q : ℕ) (pr : q.Prime) (d : q ∣ n) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr, d, hn0⟩
  have no9 : ¬ 9 ∣ 2 * n := by
    intro d
    have d' : 3^2 ∣ n := (by decide : Nat.Coprime 9 2).dvd_of_dvd_mul_left d
    have := hz 3 ((hs 3).mpr ⟨by norm_num, by decide, d'⟩)
    omega
  have e2 : n.factorization 2 = a := by rw [ha, Nat.factorization_def n Nat.prime_two]
  have two : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨c, hc⟩ := h31
  obtain ⟨m, hm, odd⟩ : ∃ m, a = 1984 * m ∧ m % 2 = 1 := ⟨c / 64, by omega, by omega⟩
  have hF : 2^1984 + 1 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [e2, hm, pow_mul, add_comm 1]
    have := Odd.nat_add_dvd_pow_add_pow (x := 2^1984) (y := 1) (Nat.odd_iff.mpr odd)
    rwa [one_pow] at this
  have fromF (q : ℕ) (pr : q.Prime) (q2 : q ≠ 2) (dF : q ∣ 2^1984+1) : q ∣ n :=
    Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes pr Nat.prime_two).mpr q2)
      (src hn (mem 2 Nat.prime_two two) (dF.trans hF))
  have s1 : 7937 ∈ S := by
    have pr : Nat.Prime 7937 := by norm_num
    have d := fromF 7937 pr (by decide) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    refine (hs _).mpr ⟨pr, by decide, ?_⟩
    by_contra h1
    have e := simple hn0 pr d h1
    exact no9 (src hn (mem _ pr d) (c := 9) (by rw [e]; norm_num))
  have s2 : 12336233736216589035035405211169537 ∈ S := by
    have d := fromF _ hP (by decide) (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    refine (hs _).mpr ⟨hP, by decide, ?_⟩
    by_contra h1
    have e := simple hn0 hP d h1
    have := src hn (mem _ hP d) (c := 11) (by rw [e]; norm_num)
    exact h11 ((by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left this)
  have sub : ({7937, 12336233736216589035035405211169537, 67280421310721, 137089} :
      Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have eqS := Finset.eq_of_subset_of_card_le sub (by rw [card]; decide)
  obtain ⟨Q, pr, dC, q3⟩ := exists_prime_mod3 C (by decide)
  have Q2 : Q ≠ 2 := by rintro rfl; exact absurd dC (by decide)
  have Q5 : Q ≠ 5 := by rintro rfl; exact absurd dC (by decide)
  have d := fromF Q pr Q2 (dC.trans (Nat.dvd_of_mod_eq_zero (by decide +kernel)))
  have sQ : Q ∈ S := by
    refine (hs _).mpr ⟨pr, Q2, ?_⟩
    by_contra h1
    have e := simple hn0 pr d h1
    have v5 : n.factorization 5 = 1 := simple hn0 Nat.prime_five h5 fun h =>
      absurd (hz 5 ((hs 5).mpr ⟨Nat.prime_five, by decide, h⟩)) (by decide)
    have := two_src hn (mem Q pr d) (mem 5 Nat.prime_five h5) Q5 (c := 3)
      (by rw [e, pow_one]; omega) (by rw [v5]; norm_num)
    exact no9 this
  rw [← eqS] at sQ
  simp only [Finset.mem_insert, Finset.mem_singleton] at sQ
  rcases sQ with rfl | rfl | rfl | rfl <;> exact absurd dC (by decide)

end Seed72

namespace Seed72

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

-- Copied from upstream reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H2.R3.lean
private theorem repeated {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hz : ∀ p ∈ S, 128 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (pr : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5)
    (qd : q ∣ 2 ^ padicValNat 2 n + 1) (qm : q % 3 = 2) : q ∈ S := by
  obtain ⟨K,K',P,hP,hK,_,_,eqn,mem⟩ := setup7 hn hs h2
  obtain ⟨_,seed,uniqueParent,_⟩ := facts hP hK eqn
  have small {p : ℕ} (h : p < 128) : p ∉ S := fun z ↦ (not_le.mpr h) (hz p z)
  have five := (mem 5).mpr ⟨by decide, by decide, h5, small (by decide)⟩
  by_contra out
  exact q5 (uniqueParent 3 (by decide) (by decide) (small (by decide))
    q (seed q pr q2 out qd) 5 five (by omega) (by decide))

private theorem lift {a m q : ℕ} (ha : a % 128 = 64) (hm : m % 128 = 64) (hd : m ∣ a)
    (hq : q ∣ 2 ^ m + 1) : q ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have h1 := Nat.mul_mod m k 128
  rw [hm] at h1
  have hk : Odd k := by rw [Nat.odd_iff]; omega
  rw [pow_mul]
  exact hq.trans (by simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ m) 1 hk)

theorem no55_no157 (n a : ℕ) (ha : a = padicValNat 2 n) (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h128 : ∀ p ∈ S, 128 ≤ p)
    (five : 5 ∣ n) (_no11 : ¬ 11 ∣ n) (h64 : a % 128 = 64)
    (bm : 67280421310721 ∈ S) (qm : 137089 ∈ S)
    (_cap : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) (card : S.card = 4)
    (no3 : ¬ 3 ∣ a) (no13 : ¬ 13 ∣ a) (no23 : ¬ 23 ∣ a)
    (p1 : Nat.Prime 14081) (p2 : Nat.Prime 286721) (p3 : Nat.Prime 4829441)
    (p4 : Nat.Prime 40193) (p5 : Nat.Prime 320045417639432209714433)
    (p6 : Nat.Prime 87529799048005908903783316481) :
    ¬ 55 ∣ a ∧ ¬ 157 ∣ a := by
  subst ha
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have mem : ∀ q, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ 2 ^ padicValNat 2 n + 1 → q ∈ S :=
    fun q pr q2 q5 qm qd => repeated hn hS h128 h2 five pr q2 q5 qd qm
  have five_card : ∀ x y z : ℕ, x ∈ S → y ∈ S → z ∈ S →
      ({x, y, z, 67280421310721, 137089} : Finset ℕ).card = 5 → False := by
    intro x y z hx hy hz hc
    have hsub : ({x, y, z, 67280421310721, 137089} : Finset ℕ) ⊆ S := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    omega
  constructor
  · intro h55
    have hd : 3520 ∣ padicValNat 2 n := by omega
    have hm : ∀ q, q ∣ 2 ^ 3520 + 1 → q ∣ 2 ^ padicValNat 2 n + 1 :=
      fun q hq => lift h64 (by norm_num) hd hq
    exact five_card 14081 286721 4829441
      (mem _ p1 (by norm_num) (by norm_num) (by norm_num) (hm _ (by decide +kernel)))
      (mem _ p2 (by norm_num) (by norm_num) (by norm_num) (hm _ (by decide +kernel)))
      (mem _ p3 (by norm_num) (by norm_num) (by norm_num) (hm _ (by decide +kernel)))
      (by decide +kernel)
  · intro h157
    have hd : 10048 ∣ padicValNat 2 n := by omega
    have hm : ∀ q, q ∣ 2 ^ 10048 + 1 → q ∣ 2 ^ padicValNat 2 n + 1 :=
      fun q hq => lift h64 (by norm_num) hd hq
    exact five_card 40193 320045417639432209714433 87529799048005908903783316481
      (mem _ p4 (by norm_num) (by norm_num) (by norm_num) (hm _ (by decide +kernel)))
      (mem _ p5 (by norm_num) (by norm_num) (by norm_num) (hm _ (by decide +kernel)))
      (mem _ p6 (by norm_num) (by norm_num) (by norm_num) (hm _ (by decide +kernel)))
      (by decide +kernel)

end Seed72
namespace Seed72
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

private def cell (k t : ℕ) : Bool :=
  let r := 128*k*t+1
  t == 0 || k % 2 != 1 || k % 3 == 0 || k % 13 == 0 || k % 23 == 0 ||
    k % 31 == 0 || k % 55 == 0 || k % 157 == 0 ||
    (46337 ≤ r && r != 137089) || (2^(64*k)+1) % r != 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem sweep : (List.range 1072).all (fun k => (List.range (1071/k+1)).all (cell k)) = true := by decide +kernel

/-- The order is 128k, so the prime has the form 128kt+1. The finite test checks the half-period. -/
theorem narrow {a r : ℕ} (ha : a%128=64) (pr : r.Prime) (dv : r ∣ 2^a+1)
    (h3 : ¬3∣a) (h13 : ¬13∣a) (h23 : ¬23∣a) (h31 : ¬31∣a) (h55 : ¬55∣a) (h157 : ¬157∣a) :
    46337 ≤ r ∧ r ≠ 137089 := by
  have hi : 2 < r := by
    have := pr.two_le
    by_contra! le
    have eq : r=2 := by omega
    subst r
    have dd := dvd_pow_self 2 (show a≠0 by omega)
    omega
  have ax : a = 2^6 * (a/64) := by omega
  have od : Odd (a/64) := by exact Nat.odd_iff.mpr (by omega)
  obtain ⟨h128,h256,_⟩ := orderOf_two_bounds pr hi od ax dv
  change 128 ∣ orderOf (2 : ZMod r) at h128
  change ¬256 ∣ orderOf (2 : ZMod r) at h256
  let _ : Fact r.Prime := ⟨pr⟩
  have nz : (2 : ZMod r) ≠ 0 := by
    intro ez
    have le := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using ez))
    omega
  obtain ⟨k,ok⟩ := h128
  have ft := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ok] at ft
  obtain ⟨t,ht⟩ := ft
  have rk : r = 128*k*t+1 := by omega
  have ktp : 0 < k ∧ 0 < t := by
    constructor <;> by_contra! zero
    · have : k=0 := by omega
      rw [this] at rk
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at rk
      omega
    · have : t=0 := by omega
      rw [this] at rk
      simp only [Nat.mul_zero, Nat.zero_add] at rk
      omega
  have ko : k%2=1 := by rw [ok] at h256; omega
  have neg : (2 : ZMod r)^a = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr dv
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have big : (2 : ZMod r)^(a*2) = 1 := by rw [pow_mul,neg]; norm_num
  obtain ⟨u,hu⟩ := ok ▸ orderOf_dvd_of_pow_eq_one big
  have kd : k ∣ a := ⟨64*u, by nlinarith only [hu]⟩
  have rest (m : ℕ) (no : ¬m∣a) : k%m≠0 := fun z => no ((Nat.dvd_of_mod_eq_zero z).trans kd)
  have half : (2 : ZMod r)^(64*k) = -1 := by
    have sq : ((2 : ZMod r)^(64*k))^2=1 := by
      rw [←pow_mul,show 64*k*2=128*k by omega,←ok,pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp sq with h|h
    · have dd := orderOf_dvd_of_pow_eq_one h
      rw [ok] at dd
      have := Nat.le_of_dvd (by omega : 0<64*k) dd
      omega
    · exact h
  have sd : r ∣ 2^(64*k)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [half]; simp
  by_contra! fail
  have lim : r≤137089 := by omega
  have kt : k*t≤1071 := by rw [Nat.mul_assoc] at rk; omega
  have kl : k<1072 := by have := Nat.le_mul_of_pos_right k ktp.2; omega
  have tl : t<1071/k+1 := by
    have := (Nat.le_div_iff_mul_le ktp.1).mpr (by simpa [Nat.mul_comm] using kt)
    omega
  have row := List.all_eq_true.mp sweep k (List.mem_range.mpr kl)
  have checked := List.all_eq_true.mp row t (List.mem_range.mpr tl)
  simp only [cell, ←rk, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.and_eq_true, decide_eq_true_eq] at checked
  have := Nat.mod_eq_zero_of_dvd sd
  have t0 : t ≠ 0 := ktp.2.ne'
  simp only [t0, ko, rest _ h3, rest _ h13, rest _ h23, rest _ h31, rest _ h55, rest _ h157, this, ne_eq, not_true_eq_false, or_false, false_or] at checked
  omega

end Seed72

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n a ha hn S hs hz five eleven ha64 base qbase weight card three thirteen twentythree
  have m31 := Seed72.no31 n a ha hn S hs hz five eleven ha64 base qbase weight card three thirteen twentythree
    Seed72Pratt.pr_12336233736216589035035405211169537
  obtain ⟨m55,m157⟩ := Seed72.no55_no157 n a ha hn S hs hz five eleven ha64 base qbase weight card three thirteen twentythree
    Seed72Pratt.pr_14081 Seed72Pratt.pr_286721 Seed72Pratt.pr_4829441 Seed72Pratt.pr_40193
    Seed72Pratt.pr_320045417639432209714433 Seed72Pratt.pr_87529799048005908903783316481
  have bounds := fun {p} (hp : Nat.Prime p) (hdiv : p ∣ 2^a+1) =>
    Seed72.narrow ha64 hp hdiv three thirteen twentythree m31 m55 m157
  refine ⟨m31,fun bad => ?_,fun p hp hd => (bounds hp hd).1⟩
  exact (bounds OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1.prime_137089 bad).2 rfl
