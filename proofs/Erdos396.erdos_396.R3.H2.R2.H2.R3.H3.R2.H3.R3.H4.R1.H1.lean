import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1

-- Credit: @Aranduil
open Finset

def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1%p
  | s+1,n =>
    let v := residue p a s (n/2)
    (v*v*(if n%2=1 then a else 1))%p

private theorem residue_cast (p a s n : ℕ) (hs : n<2^s) :
    (residue p a s n : ZMod p) = (a:ZMod p)^n := by
  induction s generalizing n with
  | zero =>
    have : n=0 := by simpa using hs
    simp [this,residue,ZMod.natCast_mod]
  | succ s ih =>
    have small : n/2<2^s := by rw [pow_succ] at hs; omega
    rw [residue,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ small]
    by_cases h : n%2=1
    · simp only [if_pos h]
      conv_rhs => rw [show n=(n/2+n/2)+1 by omega,pow_succ,pow_add]
    · simp only [if_neg h,Nat.cast_one,mul_one]
      conv_rhs => rw [show n=n/2+n/2 by omega,pow_add]

private theorem residue_lt (p a s n : ℕ) (hp : 0<p) : residue p a s n<p := by
  cases s <;> exact Nat.mod_lt _ hp

theorem mem_of_dvd_product {p : ℕ} (hp : p.Prime) (fs : List ℕ)
    (prime : ∀ q∈fs,q.Prime) (dvd : p∣fs.prod) : p∈fs := by
  induction fs with
  | nil => simp [hp.not_dvd_one] at dvd
  | cons q qs ih =>
    rw [List.prod_cons] at dvd
    rcases hp.dvd_mul.mp dvd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (prime q (by simp))).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => prime r (by simp [hr])) h))

theorem lucas_data (p a s : ℕ) (fs : List ℕ) (hp : 1<p) (bound : p<2^s)
    (factor : fs.prod=p-1) (pr : ∀ q∈fs,q.Prime)
    (full : residue p a s (p-1)=1)
    (small : fs.all (fun q => decide (residue p a s ((p-1)/q)≠1))=true) : p.Prime := by
  apply lucas_primality p (a:ZMod p)
  · rw [← residue_cast p a s (p-1) (by omega),full,Nat.cast_one]
  · intro q qp qd eq
    have mem := mem_of_dvd_product qp fs pr (factor ▸ qd)
    have no := of_decide_eq_true (List.all_eq_true.mp small q mem)
    have hbound : (p-1)/q<2^s := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [← residue_cast p a s _ hbound] at eq
    have val := congrArg ZMod.val eq
    rw [ZMod.val_natCast,ZMod.val_one'' (by omega : p≠1),Nat.mod_eq_of_lt (residue_lt _ _ _ _ (by omega))] at val
    exact no val

def tests (n k i : ℕ) (fs : List ℕ) : Bool :=
  fs.all (fun p => decide (p≤k+1 ∨ padicValNat p (n-i)≤
    ((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card))

theorem offset (n k i : ℕ) (fs : List ℕ) (prod : fs.prod=n-i) (pr : ∀ q∈fs,q.Prime)
    (ok : tests n k i fs=true) :
    ∀ p : ℕ,p.Prime → k+1<p → p∣n-i →
      padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card := by
  intro p pp large dvd
  have mem := mem_of_dvd_product pp fs pr (prod ▸ dvd)
  exact (of_decide_eq_true (List.all_eq_true.mp ok p mem)).resolve_left (by omega)

theorem lc {p : ℕ} (a : ℕ) (fs : List ℕ) (pr : ∀ q∈fs,q.Prime := by simp <;> norm_num) (hp : 1<p := by decide)
    (b : p<2^64 := by decide) (f : fs.prod=p-1 := by decide) (u : residue p a 64 (p-1)=1 := by decide +kernel)
    (v : fs.all (fun q => decide (residue p a 64 ((p-1)/q)≠1))=true := by decide +kernel) : p.Prime :=
  lucas_data p a 64 fs hp b f pr u v

theorem of {p : ℕ} (n k i : ℕ) (fs : List ℕ) (hp : p.Prime) (l : k+1<p) (d : p∣n-i) (h : fs.prod=n-i := by decide)
    (pr : ∀ q∈fs,q.Prime := by simp <;> norm_num) (ok : tests n k i fs=true := by decide +kernel) :
    padicValNat p (n-i)≤((Icc 1 (Nat.log p (2*n))).filter (fun j => p^j≤2*(n%p^j))).card :=
  offset n k i fs h pr ok p hp l d
@[simp] theorem c1 : Nat.Prime 1237 := lc 2 [2,2,3,103]
@[simp] theorem c2 : Nat.Prime 4793 := lc 3 [2,2,2,599]
@[simp] theorem c3 : Nat.Prime 9587 := lc 2 [2,4793]
@[simp] theorem c4 : Nat.Prime 25243 := lc 2 [2,3,7,601]
@[simp] theorem c5 : Nat.Prime 26297 := lc 3 [2,2,2,19,173]
@[simp] theorem c6 : Nat.Prime 47351 := lc 13 [2,5,5,947]
@[simp] theorem c7 : Nat.Prime 3079 := lc 6 [2,3,3,3,3,19]
@[simp] theorem c8 : Nat.Prime 26891987 := lc 2 [2,11,397,3079]
@[simp] theorem c9 : Nat.Prime 4721 := lc 6 [2,2,2,2,5,59]
@[simp] theorem c10 : Nat.Prime 2216377 := lc 10 [2,2,2,3,3,3,31,331]
@[simp] theorem c11 : Nat.Prime 8161 := lc 7 [2,2,2,2,2,3,5,17]
@[simp] theorem c12 : Nat.Prime 26049913 := lc 5 [2,2,2,3,7,19,8161]
@[simp] theorem c13 : Nat.Prime 39929 := lc 3 [2,2,2,7,23,31]
@[simp] theorem c14 : Nat.Prime 319433 := lc 3 [2,2,2,39929]
@[simp] theorem c15 : Nat.Prime 42804023 := lc 5 [2,67,319433]
@[simp] theorem c16 : Nat.Prime 2347 := lc 3 [2,3,17,23]
@[simp] theorem c17 : Nat.Prime 4153 := lc 5 [2,2,2,3,173]
@[simp] theorem c18 : Nat.Prime 1280567 := lc 5 [2,7,7,73,179]
@[simp] theorem c19 : Nat.Prime 1303 := lc 6 [2,3,7,31]
@[simp] theorem c20 : Nat.Prime 2111 := lc 7 [2,5,211]
@[simp] theorem c21 : Nat.Prime 8269 := lc 2 [2,2,3,13,53]
@[simp] theorem c22 : Nat.Prime 181919 := lc 11 [2,11,8269]
@[simp] theorem c23 : Nat.Prime 158329 := lc 13 [2,2,2,3,3,3,733]
@[simp] theorem c24 : Nat.Prime 3967 := lc 6 [2,3,661]
@[simp] theorem c25 : Nat.Prime 277691 := lc 6 [2,5,7,3967]
@[simp] theorem c26 : Nat.Prime 555383 := lc 5 [2,277691]
@[simp] theorem c27 : Nat.Prime 67121 := lc 6 [2,2,2,2,5,839]
@[simp] theorem c28 : Nat.Prime 134243 := lc 2 [2,67121]
@[simp] theorem c29 : Nat.Prime 4027291 := lc 2 [2,3,5,134243]
@[simp] theorem c30 : Nat.Prime 483274921 := lc 7 [2,2,2,3,5,4027291]
@[simp] theorem c31 : Nat.Prime 4099 := lc 2 [2,3,683]
@[simp] theorem c32 : Nat.Prime 97849 := lc 13 [2,2,2,3,3,3,3,151]
@[simp] theorem c33 : Nat.Prime 12589 := lc 2 [2,2,3,1049]
@[simp] theorem c34 : Nat.Prime 8017 := lc 5 [2,2,2,2,3,167]
@[simp] theorem c35 : Nat.Prime 673429 := lc 2 [2,2,3,7,8017]
@[simp] theorem c36 : Nat.Prime 101733572173 := lc 2 [2,2,3,12589,673429]
@[simp] theorem c37 : Nat.Prime 1531 := lc 2 [2,3,3,5,17]
@[simp] theorem c38 : Nat.Prime 17783 := lc 5 [2,17,523]
@[simp] theorem c39 : Nat.Prime 6295183 := lc 13 [2,3,59,17783]
@[simp] theorem c40 : Nat.Prime 110015537 := lc 3 [2,2,2,2,103,241,277]
@[simp] theorem c41 : Nat.Prime 1613 := lc 3 [2,2,13,31]
@[simp] theorem c42 : Nat.Prime 32261 := lc 2 [2,2,5,1613]
@[simp] theorem c43 : Nat.Prime 8323339 := lc 2 [2,3,43,32261]
@[simp] theorem c44 : Nat.Prime 7309 := lc 6 [2,2,3,3,7,29]
@[simp] theorem c45 : Nat.Prime 13097729 := lc 3 [2,2,2,2,2,2,2,2,7,7309]
@[simp] theorem c46 : Nat.Prime 21147229 := lc 2 [2,2,3,3,19,43,719]
@[simp] theorem c47 : Nat.Prime 22543 := lc 3 [2,3,13,17,17]
@[simp] theorem c48 : Nat.Prime 17889223081 := lc 23 [2,2,2,3,5,17,389,22543]
@[simp] theorem c49 : Nat.Prime 61949 := lc 2 [2,2,17,911]
@[simp] theorem c50 : Nat.Prime 118873 := lc 5 [2,2,2,3,3,13,127]
@[simp] theorem c51 : Nat.Prime 103096888679 := lc 7 [2,7,61949,118873]
@[simp] theorem c52 : Nat.Prime 13931 := lc 2 [2,5,7,199]
@[simp] theorem c53 : Nat.Prime 167173 := lc 5 [2,2,3,13931]
@[simp] theorem c54 : Nat.Prime 1003039 := lc 3 [2,3,167173]
@[simp] theorem c55 : Nat.Prime 4012157 := lc 2 [2,2,1003039]
@[simp] theorem c56 : Nat.Prime 6131 := lc 2 [2,5,613]
@[simp] theorem c57 : Nat.Prime 343337 := lc 3 [2,2,2,7,6131]
@[simp] theorem c58 : Nat.Prime 6114831971 := lc 2 [2,5,13,137,343337]
@[simp] theorem c59 : Nat.Prime 36688991827 := lc 3 [2,3,6114831971]
@[simp] theorem c60 : Nat.Prime 2609413 := lc 2 [2,2,3,13,43,389]
@[simp] theorem c61 : Nat.Prime 5657 := lc 3 [2,2,2,7,101]
@[simp] theorem c62 : Nat.Prime 17423561 := lc 3 [2,2,2,5,7,11,5657]
@[simp] theorem c63 : Nat.Prime 34847123 := lc 2 [2,17423561]
@[simp] theorem c64 : Nat.Prime 3191 := lc 11 [2,5,11,29]
@[simp] theorem c65 : Nat.Prime 42061 := lc 6 [2,2,3,5,701]
@[simp] theorem c66 : Nat.Prime 805299907 := lc 2 [2,3,3191,42061]
@[simp] theorem c67 : Nat.Prime 3221199629 := lc 2 [2,2,805299907]
@[simp] theorem c68 : Nat.Prime 29055220653581 := lc 3 [2,2,5,11,41,3221199629]
@[simp] theorem c69 : Nat.Prime 2039 := lc 7 [2,1019]
@[simp] theorem c70 : Nat.Prime 4079 := lc 11 [2,2039]
@[simp] theorem c71 : Nat.Prime 35729 := lc 3 [2,2,2,2,7,11,29]
@[simp] theorem c72 : Nat.Prime 7818451 := lc 7 [2,3,5,5,47,1109]
@[simp] theorem c73 : Nat.Prime 1801 := lc 11 [2,2,2,3,3,5,5]
@[simp] theorem c74 : Nat.Prime 4873507 := lc 2 [2,3,11,41,1801]
@[simp] theorem c75 : Nat.Prime 19494029 := lc 2 [2,2,4873507]
@[simp] theorem c76 : Nat.Prime 350892523 := lc 2 [2,3,3,19494029]
@[simp] theorem c77 : Nat.Prime 10973743989367493 := lc 2 [2,2,7818451,350892523]
@[simp] theorem c78 : Nat.Prime 5197 := lc 7 [2,2,3,433]
@[simp] theorem c79 : Nat.Prime 280639 := lc 6 [2,3,3,3,5197]
@[simp] theorem c80 : Nat.Prime 102897411907 := lc 2 [2,3,53,1153,280639]
@[simp] theorem c81 : Nat.Prime 14199842843167 := lc 3 [2,3,23,102897411907]
@[simp] theorem c82 : Nat.Prime 4457 := lc 3 [2,2,2,557]
@[simp] theorem c83 : Nat.Prime 3469 := lc 2 [2,2,3,17,17]
@[simp] theorem c84 : Nat.Prime 416281 := lc 11 [2,2,2,3,5,3469]
@[simp] theorem c85 : Nat.Prime 177335707 := lc 3 [2,3,71,416281]
@[simp] theorem c86 : Nat.Prime 11566497691412767 := lc 3 [2,3,3,3,271,4457,177335707]
@[simp] theorem c87 : Nat.Prime 14897 := lc 3 [2,2,2,2,7,7,19]
@[simp] theorem c88 : Nat.Prime 22807 := lc 3 [2,3,3,7,181]
@[simp] theorem c89 : Nat.Prime 6294733 := lc 2 [2,2,3,23,22807]
@[simp] theorem c90 : Nat.Prime 12715360661 := lc 2 [2,2,5,101,6294733]
@[simp] theorem c91 : Nat.Prime 3853 := lc 2 [2,2,3,3,107]
@[simp] theorem c92 : Nat.Prime 3264721 := lc 7 [2,2,2,2,3,5,61,223]
@[simp] theorem c93 : Nat.Prime 35397221616583 := lc 3 [2,3,7,67,3853,3264721]
@[simp] theorem c94 : Nat.Prime 36209 := lc 3 [2,2,2,2,31,73]
@[simp] theorem c95 : Nat.Prime 2549 := lc 2 [2,2,7,7,13]
@[simp] theorem c96 : Nat.Prime 20393 := lc 3 [2,2,2,2549]
@[simp] theorem c97 : Nat.Prime 3466811 := lc 2 [2,5,17,20393]
@[simp] theorem c98 : Nat.Prime 47951 := lc 7 [2,5,5,7,137]
@[simp] theorem c99 : Nat.Prime 863119 := lc 6 [2,3,3,47951]
@[simp] theorem c100 : Nat.Prime 8631191 := lc 14 [2,5,863119]
@[simp] theorem c101 : Nat.Prime 51787147 := lc 2 [2,3,8631191]
@[simp] theorem c102 : Nat.Prime 11677 := lc 2 [2,2,3,7,139]
@[simp] theorem c103 : Nat.Prime 21013 := lc 2 [2,2,3,17,103]
@[simp] theorem c104 : Nat.Prime 2453688011 := lc 2 [2,5,11677,21013]
@[simp] theorem c105 : Nat.Prime 1447675926491 := lc 2 [2,5,59,2453688011]
@[simp] theorem c106 : Nat.Prime 2895351852983 := lc 5 [2,1447675926491]
@[simp] theorem c107 : Nat.Prime 7716743 := lc 5 [2,11,17,47,439]
@[simp] theorem c108 : Nat.Prime 46300459 := lc 2 [2,3,7716743]
@[simp] theorem c109 : Nat.Prime 106775971 := lc 7 [2,3,5,7,29,89,197]
@[simp] theorem c110 : Nat.Prime 18973 := lc 2 [2,2,3,3,17,31]
@[simp] theorem c111 : Nat.Prime 1188724969339 := lc 2 [2,3,37,367,769,18973]
@[simp] theorem c112 : Nat.Prime 1741 := lc 2 [2,2,3,5,29]
@[simp] theorem c113 : Nat.Prime 14713 := lc 5 [2,2,2,3,613]
@[simp] theorem c114 : Nat.Prime 570079 := lc 3 [2,3,3,3,3,3,3,17,23]
@[simp] theorem c115 : Nat.Prime 4751 := lc 19 [2,5,5,5,19]
@[simp] theorem c116 : Nat.Prime 123527 := lc 5 [2,13,4751]
@[simp] theorem c117 : Nat.Prime 16552619 := lc 2 [2,67,123527]
@[simp] theorem c118 : Nat.Prime 1489735711 := lc 6 [2,3,3,5,16552619]
@[simp] theorem c119 : Nat.Prime 8938414267 := lc 2 [2,3,1489735711]
@[simp] theorem c120 : Nat.Prime 287352141855517 := lc 2 [2,2,3,3,19,47,8938414267]
@[simp] theorem c121 : Nat.Prime 10344677106798613 := lc 5 [2,2,3,3,287352141855517]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3_H4_R1.H1 := by
  intro k hk
  interval_cases k
  · refine ⟨2,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 1 0 0 [] hp l d]
  · refine ⟨400,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 1599 1 0 [3,13,41] hp l d, of 1599 1 1 [2,17,47] hp l d]
  · refine ⟨5137,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 1109591 2 0 [7,293,541] hp l d, of 1109591 2 1 [2,5,17,61,107] hp l d, of 1109591 2 2 [3,13,23,1237] hp l d]
  · refine ⟨1661,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 551079935 3 0 [5,7,47,521,643] hp l d, of 551079935 3 1 [2,41,701,9587] hp l d, of 551079935 3 2 [3,19,383,25243] hp l d, of 551079935 3 3 [2,2,13,13,31,26297] hp l d]
  · refine ⟨134433,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 3345123225599999 4 0 [37,71,47351,26891987] hp l d, of 3345123225599999 4 1 [2,19,47,179,4721,2216377] hp l d, of 3345123225599999 4 2 [3,26049913,42804023] hp l d, of 3345123225599999 4 3 [2,2,67,2347,4153,1280567] hp l d, of 3345123225599999 4 4 [5,7,191,1303,2111,181919] hp l d]
  · refine ⟨66193,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 9221616202678271999999 5 0 [7,31,158329,555383,483274921] hp l d, of 9221616202678271999999 5 1 [2,113,4099,97849,101733572173] hp l d, of 9221616202678271999999 5 2 [3,13,223,1531,6295183,110015537] hp l d, of 9221616202678271999999 5 3 [2,2,8323339,13097729,21147229] hp l d, of 9221616202678271999999 5 4 [5,17889223081,103096888679] hp l d, of 9221616202678271999999 5 5 [2,3,53,197,4012157,36688991827] hp l d]
  · refine ⟨1139269,by decide,by decide,?_⟩
    intro p hp l i h d
    interval_cases i
    exacts [of 94110923542823413701672959999999 6 0 [179,199,2609413,34847123,29055220653581] hp l d, of 94110923542823413701672959999999 6 1 [2,239,307,401,4079,35729,10973743989367493] hp l d, of 94110923542823413701672959999999 6 2 [3,191,14199842843167,11566497691412767] hp l d, of 94110923542823413701672959999999 6 3 [2,2,11,11,29,14897,12715360661,35397221616583] hp l d, of 94110923542823413701672959999999 6 4 [5,36209,3466811,51787147,2895351852983] hp l d, of 94110923542823413701672959999999 6 5 [2,3,17,157,46300459,106775971,1188724969339] hp l d, of 94110923542823413701672959999999 6 6 [7,89,1741,14713,570079,10344677106798613] hp l d]
