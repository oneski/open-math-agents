import FormalConjectures.ErdosProblems.«23»

/-! Exact, without-replacement cut estimates on a fixed finite graph.
For k roots the local check needs only the roots and two other vertices. -/
namespace FiniteRootCut
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma first_marginal (T : Finset V) (z : V → ℕ) :
    (∑ u ∈ T, ∑ v ∈ T, if u = v then 0 else z u) =
      (T.card - 1) * ∑ u ∈ T, z u := by
  rw [mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [← sum_erase_add T _ hu]
  simp only [if_true, add_zero]
  calc
    _ = ∑ _v ∈ T.erase u, z u := by
      apply sum_congr rfl
      intro v hv
      exact if_neg (Ne.symm (mem_erase.mp hv).1)
    _ = _ := by simp [card_erase_of_mem hu]

/-- Weighted score on the roots and the two sampled outside vertices.
The root-root contribution appears once. Each root-outside contribution
is weighted by q, and the outside edge by q(q-1), where q is the number
of vertices outside the roots. All costs count oriented edges. -/
def sampleScore (R : Finset V) (q : ℕ) (w : V → V → ℕ) (u v : V) : ℕ :=
  (∑ x ∈ R, ∑ y ∈ R, w x y) + q * (∑ x ∈ R, (w x u + w x v)) + q * (q-1) * w u v

/-- Summing the local score over all distinct ordered extensions is exactly
the full cut cost multiplied by the number of extensions. -/
theorem score_identity (R : Finset V) (w : V → V → ℕ)
    (sym : ∀ x y, w x y = w y x) (diag : ∀ x, w x x = 0) :
    (∑ u ∈ Rᶜ, ∑ v ∈ Rᶜ, if u = v then 0 else sampleScore R Rᶜ.card w u v) =
      Rᶜ.card * (Rᶜ.card-1) * ∑ x, ∑ y, w x y := by
  classical
  let T := Rᶜ
  let q := T.card
  let a := ∑ x ∈ R, ∑ y ∈ R, w x y
  let b := fun u => ∑ x ∈ R, w x u
  let d := ∑ x ∈ T, ∑ y ∈ T, w x y
  have split : (∑ x, ∑ y, w x y) = a + 2*(∑ u ∈ T, b u) + d := by
    have row (x : V) := sum_add_sum_compl R (w x)
    have rt : (∑ x ∈ R, ∑ y ∈ T, w x y) = ∑ u ∈ T, b u := sum_comm
    have tr : (∑ x ∈ T, ∑ y ∈ R, w x y) = ∑ u ∈ T, b u := by
      apply sum_congr rfl
      intro x _
      exact sum_congr rfl fun y _ => sym x y
    change (∑ x, ∑ y, w x y) = _
    rw [← sum_add_sum_compl R (fun x => ∑ y, w x y)]
    simp_rw [← row]
    simp only [sum_add_distrib]
    change a + (∑ x ∈ R, ∑ y ∈ T, w x y) + ((∑ x ∈ T, ∑ y ∈ R, w x y) + d) = _
    rw [rt, tr]
    omega
  let marginal (u v : V) := if u = v then 0 else b u
  have first : (∑ u ∈ T, ∑ v ∈ T, marginal u v) = (q-1) * ∑ u ∈ T, b u :=
    first_marginal T b
  have second : (∑ u ∈ T, ∑ v ∈ T, marginal v u) = (q-1) * ∑ u ∈ T, b u := by
    rwa [sum_comm]
  let aa (u v : V) := if u = v then 0 else a
  have const : (∑ u ∈ T, ∑ v ∈ T, aa u v) = (q-1)*(q*a) := by
    simpa [aa, q] using first_marginal T (fun _ => a)
  have expand (u v : V) : (if u = v then 0 else sampleScore R q w u v) =
      aa u v + q * marginal u v + q * marginal v u + q*(q-1)*w u v := by
    by_cases eq : u = v
    · subst v; simp [aa, marginal, diag]
    · simp [aa, marginal, eq, Ne.symm eq, sampleScore, a, b, sum_add_distrib, mul_add]
      ring
  change (∑ u ∈ T, ∑ v ∈ T, if u = v then 0 else sampleScore R q w u v) =
    q*(q-1)*∑ x, ∑ y,w x y
  simp_rw [expand]
  simp only [sum_add_distrib, ← mul_sum]
  rw [const, first, second, split]
  dsimp only [d]
  ring

end FiniteRootCut
