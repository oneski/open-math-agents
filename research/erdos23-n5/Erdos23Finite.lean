import FormalConjectures.ErdosProblems.«23»

/-! Finite ingredients of Ferudun, arXiv:2606.28041, Sections 2 and 3.
The objective counts ordered monochromatic edges. Thus it is twice the
number of edges deleted. All sampling below is with replacement. -/

namespace Erdos23Finite

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def cost (G : SimpleGraph V) (c : V → Bool) : ℕ :=
  ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0

noncomputable def optimum (G : SimpleGraph V) : ℕ :=
  (univ : Finset (V → Bool)).inf' univ_nonempty (cost G)

lemma optimum_le (G : SimpleGraph V) (c : V → Bool) : optimum G ≤ cost G c :=
  inf'_le _ (mem_univ c)

lemma optimum_attained (G : SimpleGraph V) : ∃ c, cost G c = optimum G := by
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' univ_nonempty (cost G)
  exact ⟨c, hc.symm⟩

def blowup (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) :=
  G.comap Prod.fst

lemma blowup_cost (G : SimpleGraph V) (r : ℕ) (c : V × Fin r → Bool) :
    cost (blowup G r) c = ∑ i, ∑ j, ∑ a, ∑ b,
      if G.Adj i j ∧ c (i,a) = c (j,b) then 1 else 0 := by
  classical
  simp only [cost, Fintype.sum_prod_type, blowup, SimpleGraph.comap_adj]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]

/-- The two specified coordinates of a uniform transversal vary independently.
Splitting the two fibers follows the site's n5.R2 reduction, generalized
from 25 vertices to an arbitrary finite base. -/
private lemma sum_two_coordinates (r : ℕ) {i j : V} (hij : i ≠ j)
    (w : Fin r → Fin r → ℕ) :
    (∑ f : V → Fin r, w (f i) (f j)) =
      r ^ (Fintype.card V - 2) * ∑ a, ∑ b, w a b := by
  classical
  let A := {v : V // v ≠ i}
  let j' : A := ⟨j, hij.symm⟩
  let B := {v : A // v ≠ j'}
  let e : (V → Fin r) ≃ Fin r × (Fin r × (B → Fin r)) :=
    (Equiv.funSplitAt i (Fin r)).trans
      ((Equiv.refl (Fin r)).prodCongr (Equiv.funSplitAt j' (Fin r)))
  have ca : Fintype.card A = Fintype.card V - 1 := by simp [A]
  have cb : Fintype.card B = Fintype.card V - 2 := by
    simp [B, Fintype.card_subtype_compl, ca, Nat.sub_sub]
  calc
    _ = ∑ t : Fin r × (Fin r × (B → Fin r)), w t.1 t.2.1 :=
      e.sum_comp (fun t => w t.1 t.2.1)
    _ = _ := by simp [Fintype.sum_prod_type, cb, mul_sum]

theorem blowup_optimum (G : SimpleGraph V) (r : ℕ) :
    optimum (blowup G r) = r ^ 2 * optimum G := by
  classical
  obtain ⟨c, hc⟩ := optimum_attained G
  have lifted : cost (blowup G r) (fun p => c p.1) = r ^ 2 * cost G c := by
    rw [blowup_cost]
    simp only [cost]
    simp only [mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j ∧ c i = c j <;> simp [h, pow_two]
  refine le_antisymm ((optimum_le _ _).trans (lifted.trans (by rw [hc])).le) ?_
  by_cases hr : r = 0
  · simp [hr]
  by_cases hcard : Fintype.card V < 2
  · have emptyAdj (i j : V) : ¬ G.Adj i j := by
      intro h
      have := Fintype.one_lt_card_iff_nontrivial.mpr
        (⟨⟨i, j, h.ne⟩⟩ : Nontrivial V)
      omega
    have zero : cost G c = 0 := by simp [cost, emptyAdj]
    simp [← hc, zero]
  obtain ⟨d, hd⟩ := optimum_attained (blowup G r)
  let w (f : V → Fin r) (i j : V) : ℕ :=
    if G.Adj i j ∧ d (i,f i) = d (j,f j) then 1 else 0
  have total : (∑ f : V → Fin r, ∑ i, ∑ j, w f i j) =
      r ^ (Fintype.card V - 2) * cost (blowup G r) d := by
    rw [blowup_cost, sum_comm, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j _
    by_cases hij : i = j
    · subst j
      simp [w]
    · exact sum_two_coordinates r hij (fun a b => if G.Adj i j ∧ d (i,a) = d (j,b) then 1 else 0)
  have lower := sum_le_sum (s := (univ : Finset (V → Fin r)))
    (fun f _ => optimum_le G (fun i => d (i,f i)))
  change (∑ _ : V → Fin r, optimum G) ≤ ∑ f : V → Fin r, ∑ i, ∑ j, w f i j at lower
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    total, hd, Nat.cast_id] at lower
  have exp : Fintype.card V = (Fintype.card V - 2) + 2 := by omega
  conv_lhs at lower => rw [exp, pow_add, mul_assoc]
  exact Nat.le_of_mul_le_mul_left lower (pow_pos (Nat.pos_of_ne_zero hr) _)

/-- A rooted profile records adjacency to each entry of the root tuple. -/
noncomputable def profile {k : ℕ} (G : SimpleGraph V) (root : Fin k → V)
    (v : V) : Fin k → Bool := fun j => decide (G.Adj (root j) v)

/-- The finite step-graph version of the envelope inequality. The type and
rule can depend on the whole root tuple. Repeated sampled vertices are allowed. -/
theorem root_envelope {k : ℕ} {T : Type*} (G : SimpleGraph V)
    (rootType : (Fin k → V) → T) (rule : T → (Fin k → Bool) → Bool) :
    Fintype.card V ^ k * optimum G ≤
      ∑ root : Fin k → V, cost G (fun v => rule (rootType root) (profile G root v)) := by
  classical
  simpa using sum_le_sum (s := (univ : Finset (Fin k → V)))
    (fun root _ => optimum_le G (fun v => rule (rootType root) (profile G root v)))

/-- With independent extensions of the same root, a rank-one flag moment
is a sum of squares even when the base graph has only 25 vertices. -/
theorem moment_nonneg {R E : Type*} [Fintype R] [Fintype E]
    (weight : R → ℚ) (hw : ∀ t, 0 ≤ weight t) (value : R → E → ℚ) :
    0 ≤ ∑ t, weight t * ∑ a, ∑ b, value t a * value t b := by
  apply sum_nonneg
  intro t _
  apply mul_nonneg (hw t)
  rw [sum_comm]
  simpa only [sum_mul, mul_sum] using mul_self_nonneg (∑ a, value t a)

/- The following cut-to-subgraph construction is adapted from the project's
n5.R2 reduction, with arbitrary vertex type and deletion budget. -/
lemma edge_sum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i, ∑ j, if G.Adj i j then 1 else 0) = 2*G.edgeFinset.card := by
  classical
  rw [←G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  simp [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.sum_boole]

lemma cut_subgraph [DecidableEq V] (G : SimpleGraph V) (c : V → Bool) (k : ℕ)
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


/-- Each monochromatic edge occurs in both orientations. -/
theorem optimum_even (G : SimpleGraph V) : Even (optimum G) := by
  classical
  obtain ⟨c, hc⟩ := optimum_attained G
  let M : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ c x = c y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let : DecidableRel M.Adj := fun _ _ => Classical.propDecidable _
  have h : cost G c = 2 * M.edgeFinset.card := by
    rw [← edge_sum M]
    unfold cost
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : G.Adj i j ∧ c i = c j
    · simp [h, show M.Adj i j from h]
    · simp [h, show ¬ M.Adj i j from h]
  rw [← hc, h, two_mul]
  exact ⟨_, rfl⟩

/-- For the 25-vertex problem it suffices to certify any strict error below
2/625, since a failed cut bound requires at least 52 ordered bad edges. -/
theorem n5_of_relaxed_bound (G : SimpleGraph (Fin 25))
    (bound : (optimum G : ℚ) / 625 < 2 / 25 + 2 / 625) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  have hr : (optimum G : ℚ) < 52 := by linarith
  have hn : optimum G < 52 := by exact_mod_cast hr
  obtain ⟨d, hd⟩ := optimum_even G
  obtain ⟨c, hc⟩ := optimum_attained G
  apply cut_subgraph G c 25
  change cost G c ≤ 50
  omega

/-- Frozen exact error in the preprint's ancillary v2_cert_complete.pkl. -/
def certificateError : ℚ :=
  21642965260808215764969346692426756225594007 /
    445715542131112582219485585645190814873007000000

theorem certificateError_lt : certificateError < 1 / 20000 := by
  norm_num [certificateError]

/-- The finite conclusion of the paper, conditional only on the quantitative
density estimate. This uses the exact upstream target's spanning subgraph. -/
theorem n5_of_density_bound (G : SimpleGraph (Fin 25))
    (bound : (optimum G : ℚ) / 625 ≤ 2 / 25 + certificateError) :
    ∃ H : SimpleGraph (Fin 25), H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  obtain ⟨c, hc⟩ := optimum_attained G
  have hr : (optimum G : ℚ) < 51 := by linarith [certificateError_lt]
  have hn : optimum G < 51 := by exact_mod_cast hr
  apply cut_subgraph G c 25
  change cost G c ≤ 2 * 25
  omega

omit [Fintype V] in
lemma blowup_triangleFree (G : SimpleGraph V) (hG : G.CliqueFree 3) (r : ℕ) :
    (blowup G r).CliqueFree 3 := by
  classical
  intro S hS
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hS
  exact hG {x.1,y.1,z.1} (is3Clique_triple_iff.mpr ⟨hxy,hxz,hyz⟩)

/-- The oriented edge count, implemented as the cost of a constant coloring. -/
noncomputable def orientedEdges (G : SimpleGraph V) : ℕ := cost G (fun _ => false)

theorem blowup_edges (G : SimpleGraph V) (r : ℕ) :
    orientedEdges (blowup G r) = r ^ 2 * orientedEdges G := by
  classical
  unfold orientedEdges
  rw [blowup_cost]
  simp only [cost, and_true, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : G.Adj i j <;> simp [h, pow_two]

/-- The large-order BCL tail estimate in the units of this file. -/
def largeOrderTails : Prop := ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
  n₀ ≤ Fintype.card W → G.CliqueFree 3 →
  (10000 * orientedEdges G ≤ 2486 * Fintype.card W * (Fintype.card W - 1) ∨
   3197 * Fintype.card W * (Fintype.card W - 1) ≤ 10000 * orientedEdges G) →
  25 * optimum G ≤ 2 * Fintype.card W ^ 2

/-- Transfer the sufficiently-large result to both 25-vertex tails. A factor
of 1000 already puts 77-edge graphs strictly below the finite low threshold. -/
theorem finite_tails (tails : largeOrderTails) (G : SimpleGraph (Fin 25))
    (hG : G.CliqueFree 3) (outside : orientedEdges G ≤ 154 ∨ 200 ≤ orientedEdges G) :
    optimum G ≤ 50 := by
  obtain ⟨n₀, bound⟩ := tails
  let r := n₀ + 1000
  have hr : 1000 ≤ r := by dsimp [r]; omega
  have hrpos : 0 < r := by omega
  have hcard : Fintype.card (Fin 25 × Fin r) = 25 * r := by simp
  have hsize : n₀ ≤ Fintype.card (Fin 25 × Fin r) := by rw [hcard]; dsimp [r]; omega
  have pred : 25 * r - 1 + 1 = 25 * r := by omega
  have tail := bound _ (blowup G r) hsize (blowup_triangleFree G hG r)
  rw [hcard, blowup_edges, blowup_optimum] at tail
  have h := tail (by
    rcases outside with lo | hi
    · left
      calc
        _ ≤ 10000 * (r ^ 2 * 154) := by gcongr
        _ ≤ _ := by
          have hpred : 2486 * 25 * (25*r-1) + 2486*25 = 2486*25*(25*r) := by omega
          have hlin : 10000 * (r*154) ≤ 2486*25*(25*r-1) := by omega
          nlinarith only [Nat.mul_le_mul_right r hlin]
    · right
      calc
        _ ≤ 3197 * (25*r) * (25*r) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ ≤ 10000 * (r^2 * 200) := by nlinarith
        _ ≤ _ := by gcongr)
  have cancel : r^2 * (25 * optimum G) ≤ r^2 * 1250 := by nlinarith only [h]
  have := Nat.le_of_mul_le_mul_left cancel (pow_pos hrpos 2)
  omega

/-- The exact upstream goal follows from the asymptotic tails and the
finite middle band. Both inputs are explicit proof obligations. -/
theorem from_paper_estimates (tails : largeOrderTails)
    (middle : ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
      155 ≤ orientedEdges G → orientedEdges G ≤ 199 →
      (optimum G : ℚ) / 625 ≤ 2 / 25 + certificateError) :
    type_of% @Erdos23.erdos_23.variants.n5 := by
  intro G hG
  by_cases outer : orientedEdges G ≤ 154 ∨ 200 ≤ orientedEdges G
  · have h := finite_tails tails G hG outer
    obtain ⟨c, hc⟩ := optimum_attained G
    apply cut_subgraph G c 25
    change cost G c ≤ 50
    omega
  · exact n5_of_density_bound G (middle G hG (by omega) (by omega))

end Erdos23Finite
