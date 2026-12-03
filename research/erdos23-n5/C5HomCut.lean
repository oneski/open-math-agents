import FormalConjectures.ErdosProblems.«23»

/-! Every graph admitting a homomorphism to C₅ satisfies the Erdős 23
bound, with arbitrary fiber sizes and missing edges allowed. -/
namespace C5HomCut
open Finset SimpleGraph
open scoped Classical

lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

lemma cut_subgraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (c : V → Bool) (k : ℕ)
    (cut : (∑ i,∑ j, if G.Adj i j ∧ c i=c j then 1 else 0) ≤ 2 * k) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ k := by
  classical
  let H : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ c i≠c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,Ne.symm h.2⟩⟩
    loopless := ⟨fun v h => h.2 rfl⟩ }
  let M : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  let : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  let : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  let e : Bool ≃ Fin 2 := Fintype.equivFin Bool
  refine ⟨H,fun _ _ h => h.1,⟨SimpleGraph.Coloring.mk (fun i => e (c i))
    (fun h eq => h.2 (e.injective eq))⟩,?_⟩
  have diff : G.edgeFinset \ H.edgeFinset = M.edgeFinset := by
    apply Finset.ext
    intro t
    induction t using Sym2.inductionOn with
    | _ i j =>
      constructor
      · intro h
        obtain ⟨hg,hn⟩ := Finset.mem_sdiff.mp h
        have ge : G.Adj i j := SimpleGraph.mem_edgeFinset.mp hg
        have eq : c i=c j := by
          by_contra ne
          exact hn (SimpleGraph.mem_edgeFinset.mpr (show H.Adj i j from ⟨ge,ne⟩))
        exact SimpleGraph.mem_edgeFinset.mpr (show M.Adj i j from ⟨ge,eq⟩)
      · intro h
        have mh : M.Adj i j := SimpleGraph.mem_edgeFinset.mp h
        apply Finset.mem_sdiff.mpr
        exact ⟨SimpleGraph.mem_edgeFinset.mpr mh.1,fun hh =>
          (show H.Adj i j from SimpleGraph.mem_edgeFinset.mp hh).2 mh.2⟩
  have edges := edge_sum M
  have bound : 2*M.edgeFinset.card ≤ 2 * k := by
    apply edges.symm.le.trans
    apply le_trans _ cut
    apply le_of_eq
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    by_cases h : G.Adj i j ∧ c i=c j
    · simp [h,show M.Adj i j from h]
    · simp [h,show ¬M.Adj i j from h]
  rw [diff]; omega



def cutColor (k v : Fin 5) : Bool := decide ((v - k).val % 2 = 0)

lemma color_block : ∀ k a b : Fin 5, (cycleGraph 5).Adj a b →
    cutColor k a = cutColor k b →
    (a = k ∧ b = k - 1) ∨ (a = k - 1 ∧ b = k) := by
  decide +kernel

lemma small_pair (w : Fin 5 → ℕ) (n : ℕ) (h : ∑ i, w i ≤ 5*n) :
    ∃ k : Fin 5, w k + w (k-1) ≤ 2*n := by
  by_contra! hn
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  have h4 := hn 4
  change w 0 + w 4 > 2*n at h0
  change w 1 + w 0 > 2*n at h1
  change w 2 + w 1 > 2*n at h2
  change w 3 + w 2 > 2*n at h3
  change w 4 + w 3 > 2*n at h4
  simp only [Fin.sum_univ_succ] at h
  change w 0 + (w 1 + (w 2 + (w 3 + (w 4 + 0)))) ≤ 5*n at h
  omega

/-- Stronger than the 25-vertex subcase: any C₅-homomorphic graph on at
most 5n vertices can be made bipartite by deleting at most n² edges. -/
theorem hom_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (f : G →g cycleGraph 5) (n : ℕ)
    (size : Fintype.card V ≤ 5*n) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  classical
  let w : Fin 5 → ℕ := fun i => (univ.filter (fun v => f v = i)).card
  have total : ∑ i, w i = Fintype.card V := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  obtain ⟨k, hk⟩ := small_pair w n (total.le.trans size)
  have prod : w k * w (k-1) ≤ n^2 := by
    have sq := sq_nonneg ((w k : ℤ) - (w (k-1) : ℤ))
    have hk' : (w k : ℤ) + w (k-1) ≤ 2*(n : ℤ) := by exact_mod_cast hk
    have hp : (w k : ℤ) * w (k-1) ≤ (n : ℤ)^2 := by nlinarith
    exact_mod_cast hp
  apply cut_subgraph G (fun v => cutColor k (f v)) (n^2)
  have point (i j : V) :
      (if G.Adj i j ∧ cutColor k (f i) = cutColor k (f j) then 1 else 0 : ℕ) ≤
      (if f i = k ∧ f j = k-1 then 1 else 0) +
      (if f i = k-1 ∧ f j = k then 1 else 0) := by
    by_cases h : G.Adj i j ∧ cutColor k (f i) = cutColor k (f j)
    · rw [if_pos h]
      rcases color_block k (f i) (f j) (f.map_rel h.1) h.2 with h | h <;> simp [h]
    · rw [if_neg h]
      exact Nat.zero_le _
  calc
    _ ≤ ∑ i : V, ∑ j : V,
        ((if f i = k ∧ f j = k-1 then 1 else 0) +
        (if f i = k-1 ∧ f j = k then 1 else 0)) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => point i j
    _ = 2*(w k * w (k-1)) := by
      simp only [sum_add_distrib]
      simp [w, Finset.sum_boole, ite_and, sum_ite_irrel, two_mul]
      simp only [← sum_filter]
      simp [mul_comm]
    _ ≤ 2*n^2 := Nat.mul_le_mul_left 2 prod

/-- The exact n5 upper-bound conclusion under the structural C₅-homomorphism hypothesis. -/
theorem n5 (G : SimpleGraph (Fin 25)) (f : G →g cycleGraph 5) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  simpa using hom_bound G f 5 (by simp)

end C5HomCut

#print axioms C5HomCut.hom_bound
#print axioms C5HomCut.n5
