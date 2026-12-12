import OMAReductions.R_OeisA234694_conjecture_1_R1

-- Step OeisA234694.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA234694.conjecture_1.R1

theorem OMA.A234694c1.sP (k k' v : ℕ) (e : k' = k + 1) (h : k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v + 1 := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_pos h, Finset.card_insert_of_notMem (Nat.notMem_primesLE k)]

theorem OMA.A234694c1.sN (k k' v : ℕ) (e : k' = k + 1) (h : ¬ k'.Prime) (hv : Nat.primeCounting k = v) :
    Nat.primeCounting k' = v := by
  subst e
  rw [← hv, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_succ, if_neg h]


/-- Trial division, exact for `q < 2025`. -/
def OMA.A234694c1.tq (q : ℕ) : Bool :=
  2 ≤ q && (List.range 45).all fun d => d < 2 || q < d * d || q % d != 0

theorem OMA.A234694c1.tq_iff (q : ℕ) (hq : q < 2025) : OMA.A234694c1.tq q = true ↔ q.Prime := by
  simp only [OMA.A234694c1.tq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h1, h3⟩
    by_contra hp
    have hm := Nat.minFac_sq_le_self (by omega) hp
    have hp' := Nat.minFac_prime (show q ≠ 1 by omega)
    have h4 : q.minFac < 45 := by nlinarith [hp'.two_le]
    rcases h3 _ h4 with (h5 | h5) | h5
    · exact absurd hp'.two_le (by omega)
    · nlinarith
    · exact h5 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q))
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra h
    simp only [not_or, not_lt, not_not] at h
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2) with rfl | rfl
    · omega
    · nlinarith [hp.two_le]

/-- `π n` computed with `tq`. -/
def OMA.A234694c1.pcB : ℕ → ℕ
  | 0 => 0
  | n + 1 => OMA.A234694c1.pcB n + if OMA.A234694c1.tq (n + 1) then 1 else 0

theorem OMA.A234694c1.pcE : ∀ n, n < 2025 → Nat.primeCounting n = OMA.A234694c1.pcB n
  | 0, _ => Nat.primeCounting_zero
  | n + 1, h => by
    have ih := OMA.A234694c1.pcE n (by omega)
    by_cases ht : OMA.A234694c1.tq (n + 1) = true
    · rw [OMA.A234694c1.pcB, if_pos ht]
      exact OMA.A234694c1.sP n _ _ rfl ((OMA.A234694c1.tq_iff _ h).1 ht) ih
    · rw [OMA.A234694c1.pcB, if_neg ht, Nat.add_zero]
      exact OMA.A234694c1.sN n _ _ rfl (fun hp => ht ((OMA.A234694c1.tq_iff _ h).2 hp)) ih

theorem OMA.A234694c1.pc (n v : ℕ) (h : OMA.A234694c1.pcB n = v := by decide +kernel)
    (hn : n < 2025 := by norm_num) : Nat.primeCounting n = v :=
  (OMA.A234694c1.pcE n hn).trans h

theorem OMA.A234694c1.nthP (q i : ℕ) (hq : q.Prime) (h : Nat.primeCounting (q - 1) = i) :
    Nat.nth Nat.Prime i = q := by
  rw [← h, Nat.primeCounting_sub_one]
  exact Nat.nth_count hq

theorem OMA.A234694c1.w (n k q r : ℕ) (a : 0 < k ∧ k < n ∧ q < 2025 ∧ r < 2025 := by norm_num)
    (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num) (c : (k + q).Prime := by norm_num)
    (d : (r - (k + q) + 1).Prime := by norm_num) (h1 : OMA.A234694c1.pcB (q - 1) = n - k - 1 := by decide +kernel)
    (h2 : OMA.A234694c1.pcB (r - 1) = k + q - 1 := by decide +kernel) : 0 < OeisA234694.a n := by
  have e0 := OMA.A234694c1.nthP q _ hq (OMA.A234694c1.pc _ _ h1 (by omega))
  have e1 := OMA.A234694c1.nthP r _ hr (OMA.A234694c1.pc _ _ h2 (by omega))
  unfold OeisA234694.a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨k, Finset.mem_Ico.2 ⟨a.1, a.2.1⟩, ?_⟩
  simp only [e0, e1, c, d, and_self, if_true, Nat.lt_irrefl, zero_lt_one]

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA234694_conjecture_1_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact OMA.A234694c1.w _ 4 13 59
  · exact OMA.A234694c1.w _ 6 11 59
  · exact OMA.A234694c1.w _ 2 29 127
  · exact OMA.A234694c1.w _ 6 17 83
  · exact OMA.A234694c1.w _ 10 7 59
  · exact OMA.A234694c1.w _ 2 41 191
  · exact OMA.A234694c1.w _ 4 37 179
  · exact OMA.A234694c1.w _ 8 23 127
  · exact OMA.A234694c1.w _ 6 37 191
  · exact OMA.A234694c1.w _ 2 59 283
  · exact OMA.A234694c1.w _ 12 19 127
  · exact OMA.A234694c1.w _ 10 31 179
  · exact OMA.A234694c1.w _ 12 29 179
  · exact OMA.A234694c1.w _ 4 67 353
  · exact OMA.A234694c1.w _ 8 53 283
  · exact OMA.A234694c1.w _ 20 11 127
  · exact OMA.A234694c1.w _ 4 79 431
  · exact OMA.A234694c1.w _ 18 23 179
  · exact OMA.A234694c1.w _ 2 101 563
  · exact OMA.A234694c1.w _ 6 83 461
  · exact OMA.A234694c1.w _ 2 107 599
  · exact OMA.A234694c1.w _ 6 97 563
  · exact OMA.A234694c1.w _ 10 79 461
  · exact OMA.A234694c1.w _ 6 103 599
  · exact OMA.A234694c1.w _ 8 101 599
  · exact OMA.A234694c1.w _ 2 137 797
  · exact OMA.A234694c1.w _ 24 37 283
  · exact OMA.A234694c1.w _ 2 149 877
  · exact OMA.A234694c1.w _ 14 89 563
  · exact OMA.A234694c1.w _ 24 47 353
  · exact OMA.A234694c1.w _ 8 131 797
  · exact OMA.A234694c1.w _ 22 67 461
  · exact OMA.A234694c1.w _ 28 43 353
  · exact OMA.A234694c1.w _ 2 179 1087
  · exact OMA.A234694c1.w _ 20 89 599
  · exact OMA.A234694c1.w _ 6 167 1031
  · exact OMA.A234694c1.w _ 12 139 877
  · exact OMA.A234694c1.w _ 2 197 1217
  · exact OMA.A234694c1.w _ 8 173 1087
  · exact OMA.A234694c1.w _ 26 83 599
  · exact OMA.A234694c1.w _ 6 193 1217
  · exact OMA.A234694c1.w _ 8 191 1217
  · exact OMA.A234694c1.w _ 20 131 877
  · exact OMA.A234694c1.w _ 14 167 1087
  · exact OMA.A234694c1.w _ 2 239 1523
  · exact OMA.A234694c1.w _ 24 127 877
  · exact OMA.A234694c1.w _ 18 163 1087
  · exact OMA.A234694c1.w _ 36 73 599
  · exact OMA.A234694c1.w _ 12 199 1297
  · exact OMA.A234694c1.w _ 2 269 1741
  · exact OMA.A234694c1.w _ 18 181 1217
