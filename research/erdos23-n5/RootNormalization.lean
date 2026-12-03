import Mathlib

/-! Correct finite root normalization. A label orbit is a set of *distinct*
labeled types, not a list of permutations (which repeats each type once per
automorphism). All averages use rational arithmetic. Empty sample spaces are
allowed in the unnormalized statements; normalization requires nonemptiness.
The generic sample type can encode injections, tuples, or a finite experiment. -/
namespace RootNormalization
open Finset
open scoped Classical

noncomputable def mass {S L : Type*} [Fintype S] (label : S → L) (l : L) : ℚ :=
  ∑ s, if label s = l then 1 else 0

/-- Exact-label masses partition the sample space, with no missing orbit factors. -/
theorem mass_partition {S L : Type*} [Fintype S] [Fintype L] (label : S → L) :
    ∑ l, mass label l = Fintype.card S := by
  classical
  simp only [mass]
  rw [sum_comm]
  simp

/-- Transporting samples by a bijection proves equality of exact-label masses. -/
theorem mass_transport {S L : Type*} [Fintype S] (label : S → L)
    (a b : L) (e : S ≃ S) (h : ∀ s, label (e s) = b ↔ label s = a) :
    mass label a = mass label b := by
  classical
  calc
    mass label a = ∑ s, if label (e s) = b then (1 : ℚ) else 0 := by
      simp only [mass, h]
    _ = mass label b := Equiv.sum_comp e (fun s => if label s = b then (1 : ℚ) else 0)

/-- The multiplicity is the number of distinct labels in the canonical orbit.
This statement is valid for any finite sample, once its exact-label symmetry
has been proved (for example by `mass_transport`). -/
theorem orbit_mass {S L : Type*} [Fintype S] (label : S → L)
    (O : Finset L) (canonical : L)
    (uniform : ∀ l ∈ O, mass label l = mass label canonical) :
    (∑ s, if label s ∈ O then (1 : ℚ) else 0) =
      O.card * mass label canonical := by
  classical
  have split : (∑ s, if label s ∈ O then (1 : ℚ) else 0) =
      ∑ l ∈ O, mass label l := by
    simp only [mass]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    simp
  rw [split]
  simp_rw [sum_congr rfl (fun l hl => uniform l hl)]
  simp

/-- Grouped per-root inequality, in exact unnormalized certificate units.
Every root in the orbit may use its own rule/cost. The canonical exact-label
mass must be multiplied by the entire distinct-label orbit cardinality. -/
theorem grouped_root_inequality {S L : Type*} [Fintype S]
    (label : S → L) (O : Finset L) (canonical : L) (lower : ℚ)
    (cost : S → ℚ)
    (uniform : ∀ l ∈ O, mass label l = mass label canonical)
    (bound : ∀ s, label s ∈ O → lower ≤ cost s) :
    (O.card : ℚ) * mass label canonical * lower ≤
      ∑ s, if label s ∈ O then cost s else 0 := by
  classical
  rw [← orbit_mass label O canonical uniform, sum_mul]
  apply sum_le_sum
  intro s _
  by_cases h : label s ∈ O
  · simpa [h] using bound s h
  · simp [h]

/-- Dividing by the total number of samples gives the probability convention
used in a flag certificate, including its orbit multiplicity. -/
theorem grouped_root_probability {S L : Type*} [Fintype S]
    (label : S → L) (O : Finset L) (canonical : L) (lower : ℚ)
    (cost : S → ℚ)
    (uniform : ∀ l ∈ O, mass label l = mass label canonical)
    (bound : ∀ s, label s ∈ O → lower ≤ cost s) :
    ((O.card : ℚ) * mass label canonical * lower) / Fintype.card S ≤
      (∑ s, if label s ∈ O then cost s else 0) / Fintype.card S := by
  exact div_le_div_of_nonneg_right
    (grouped_root_inequality label O canonical lower cost uniform bound) (by positivity)

theorem probability_partition {S L : Type*} [Fintype S] [Nonempty S]
    [Fintype L] (label : S → L) :
    ∑ l, mass label l / Fintype.card S = 1 := by
  rw [← sum_div, mass_partition]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

/-- Actual induced labeled graph, allowing repeated vertices in the tuple. -/
def pulled {V : Type*} {k : ℕ} (G : SimpleGraph V) (root : Fin k → V) :
    SimpleGraph (Fin k) := G.comap root

theorem pulled_relabel {V : Type*} {k : ℕ} (G : SimpleGraph V)
    (root : Fin k → V) (p : Equiv.Perm (Fin k)) :
    pulled G (root ∘ p) = (pulled G root).comap p := by
  rfl

/-- Ambient graph isomorphisms preserve the pulled-back graph exactly. -/
theorem pulled_iso {V W : Type*} {k : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (root : Fin k → V) :
    pulled H (e ∘ root) = pulled G root := by
  ext i j
  exact e.map_rel_iff

/-- Distinct label orbit. In particular `k = 7` is the seven-root convention. -/
noncomputable def labelOrbit {k : ℕ} (T : SimpleGraph (Fin k)) :
    Finset (SimpleGraph (Fin k)) :=
  Finset.univ.image (fun p : Equiv.Perm (Fin k) => T.comap p)

/-- Uniform tuples give equal mass to every relabeling, without assuming that
roots are distinct or that the ambient graph has sufficiently many vertices. -/
theorem tuple_mass_relabel {V : Type*} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (p : Equiv.Perm (Fin k)) :
    mass (pulled G) (T.comap p) = mass (pulled G) T := by
  classical
  let e : (Fin k → V) ≃ (Fin k → V) :=
    { toFun := fun r => r ∘ p.symm
      invFun := fun r => r ∘ p
      left_inv := by intro r; funext i; simp
      right_inv := by intro r; funext i; simp }
  apply mass_transport (pulled G) _ _ e
  intro r
  change (pulled G (r ∘ p.symm) = T) ↔ pulled G r = T.comap p
  constructor
  · intro h
    ext i j
    have hh := congrArg (fun Q : SimpleGraph (Fin k) => Q.Adj (p i) (p j)) h
    simpa [pulled, SimpleGraph.comap_adj, Function.comp_def] using hh
  · intro h
    ext i j
    have hh := congrArg (fun Q : SimpleGraph (Fin k) => Q.Adj (p.symm i) (p.symm j)) h
    simpa [pulled, SimpleGraph.comap_adj, Function.comp_def] using hh

/-- The same exact-label symmetry for ordered injections (sampling without
replacement). It remains valid when there are no injections. -/
theorem injection_mass_relabel {V : Type*} [Fintype V] {k : ℕ}
    (G : SimpleGraph V) (T : SimpleGraph (Fin k)) (p : Equiv.Perm (Fin k)) :
    mass (fun r : Fin k ↪ V => pulled G r) (T.comap p) =
      mass (fun r : Fin k ↪ V => pulled G r) T := by
  classical
  let e : (Fin k ↪ V) ≃ (Fin k ↪ V) :=
    { toFun := fun r => p.symm.toEmbedding.trans r
      invFun := fun r => p.toEmbedding.trans r
      left_inv := by intro r; ext i; simp
      right_inv := by intro r; ext i; simp }
  apply mass_transport (fun r : Fin k ↪ V => pulled G r) _ _ e
  intro r
  change (pulled G (r ∘ p.symm) = T) ↔ pulled G r = T.comap p
  constructor
  · intro h
    ext i j
    have hh := congrArg (fun Q : SimpleGraph (Fin k) => Q.Adj (p i) (p j)) h
    simpa [pulled, SimpleGraph.comap_adj, Function.comp_def] using hh
  · intro h
    ext i j
    have hh := congrArg (fun Q : SimpleGraph (Fin k) => Q.Adj (p.symm i) (p.symm j)) h
    simpa [pulled, SimpleGraph.comap_adj, Function.comp_def] using hh

/-- Seven-root certificate convention for uniform ordered injections. Divide
both sides by `Fintype.card (Fin 7 ↪ V)` to obtain probabilities. -/
theorem seven_root_injection_inequality {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : SimpleGraph (Fin 7)) (lower : ℚ)
    (cost : (Fin 7 ↪ V) → ℚ)
    (bound : ∀ r : Fin 7 ↪ V, pulled G r ∈ labelOrbit T → lower ≤ cost r) :
    ((labelOrbit T).card : ℚ) * mass (fun r : Fin 7 ↪ V => pulled G r) T * lower ≤
      ∑ r : Fin 7 ↪ V, if pulled G r ∈ labelOrbit T then cost r else 0 := by
  apply grouped_root_inequality _ _ _ _ _ ?_ bound
  intro l hl
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
  exact injection_mass_relabel G T p

/-- Seven-root grouped inequality for an arbitrary finite graph and arbitrary
per-tuple cost bounded below on the canonical orbit. Sampling is with replacement. -/
theorem seven_root_inequality {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : SimpleGraph (Fin 7)) (lower : ℚ) (cost : (Fin 7 → V) → ℚ)
    (bound : ∀ r, pulled G r ∈ labelOrbit T → lower ≤ cost r) :
    ((labelOrbit T).card : ℚ) * mass (pulled G) T * lower ≤
      ∑ r, if pulled G r ∈ labelOrbit T then cost r else 0 := by
  apply grouped_root_inequality _ _ _ _ _ ?_ bound
  intro l hl
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hl
  exact tuple_mass_relabel G T p

/-- Symmetrization averages over *all* permutations, so stabilizer ties receive
identical weight. The observable need not itself respect any labels. -/
noncomputable def symmetrize {V : Type*} {k : ℕ}
    (f : (Fin k → V) → ℚ) (r : Fin k → V) : ℚ :=
  (∑ p : Equiv.Perm (Fin k), f (r ∘ p)) / Fintype.card (Equiv.Perm (Fin k))

theorem symmetrize_invariant {V : Type*} {k : ℕ}
    (f : (Fin k → V) → ℚ) (r : Fin k → V) (q : Equiv.Perm (Fin k)) :
    symmetrize f (r ∘ q) = symmetrize f r := by
  unfold symmetrize
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft q) (fun p : Equiv.Perm (Fin k) => f (r ∘ p))

/-- Averaging preserves every pointwise lower bound. -/
theorem le_symmetrize {V : Type*} {k : ℕ}
    (f : (Fin k → V) → ℚ) (r : Fin k → V) (lower : ℚ)
    (h : ∀ p : Equiv.Perm (Fin k), lower ≤ f (r ∘ p)) :
    lower ≤ symmetrize f r := by
  have hc : (0 : ℚ) < Fintype.card (Equiv.Perm (Fin k)) := by
    exact_mod_cast Fintype.card_pos
  apply (le_div_iff₀ hc).mpr
  simpa [mul_comm] using
    (sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin k)))) (fun p _ => h p))

end RootNormalization
