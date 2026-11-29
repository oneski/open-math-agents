import FormalConjectures.ErdosProblems.«23»

/-! Exact finite checks on the rooted coefficient conventions in the source
of arXiv:2606.28041v1. These examples concern the coefficient construction. -/
namespace RootCoefficientAudit
open Finset SimpleGraph

/-- Place the two ordered endpoints of the only edge uniformly in nine
positions. The first seven positions are the root tuple. Count a hit when
it induces the empty type or one specified labeling of the single-edge type. -/
def hits (a b : Fin 7) : ℕ :=
  ∑ i : Fin 9, ∑ j : Fin 9,
    if i ≠ j ∧ (7 ≤ i.val ∨ 7 ≤ j.val ∨
      (i.val = a.val ∧ j.val = b.val) ∨ (i.val = b.val ∧ j.val = a.val))
    then 1 else 0

/-- The exact-label normalization picks up 32 of 72 equally likely placements
for every choice of the canonical single edge. -/
theorem singleEdge_missing_mass : ∀ a b : Fin 7, a ≠ b → hits a b = 32 := by
  decide +kernel

theorem total_placements :
    (∑ i : Fin 9, ∑ j : Fin 9, if i ≠ j then 1 else 0) = 72 := by decide

/-- The path 0--1--2 and seven isolated vertices. -/
def pathLow : SimpleGraph (Fin 10) :=
  SimpleGraph.fromRel fun i j => (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

def pathHigh : SimpleGraph (Fin 10) := pathLow.comap Fin.rev

/-- These graphs differ only in their vertex names. -/
def reverseIso : pathHigh ≃g pathLow where
  toEquiv := Fin.revPerm
  map_rel_iff' := Iff.rfl

/-- Least vertex outside an ordered pair. This is the first canonical anchor
for the empty induced eight-vertex graph in the producer's tie-breaking rule. -/
def firstAnchor (i j : Fin 10) : Fin 10 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

/-- The eight-root Boolean rule outputs adjacency to canonical anchor zero.
For each edge of these paths the other eight vertices form an empty graph. -/
def firstAnchorCount (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : ℕ :=
  ∑ i, ∑ j, if G.Adj i j ∧
    (G.Adj i (firstAnchor i j) ↔ G.Adj j (firstAnchor i j)) then 1 else 0

instance : DecidableRel pathLow.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∨ _)))
instance : DecidableRel pathHigh.Adj := fun i j => inferInstanceAs
  (Decidable (pathLow.Adj i.rev j.rev))

theorem low_count : firstAnchorCount pathLow = 0 := by decide +kernel
theorem high_count : firstAnchorCount pathHigh = 4 := by decide +kernel

/-- Aggregate over all eight choices of which remaining anchor comes first. -/
def allAnchorsCount (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj] : ℕ :=
  ∑ i, ∑ j, ∑ a, if G.Adj i j ∧ a ≠ i ∧ a ≠ j ∧
    (G.Adj i a ↔ G.Adj j a) then 1 else 0

theorem low_all_anchors : allAnchorsCount pathLow = 28 := by decide +kernel
theorem high_all_anchors : allAnchorsCount pathHigh = 28 := by decide +kernel

end RootCoefficientAudit
