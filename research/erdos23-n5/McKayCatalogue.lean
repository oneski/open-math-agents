import FormalConjectures.ErdosProblems.«23»

/-! The six 23-vertex entries of McKay's minbip23_20x.g6. For 0 ≤ a < b
the graph6 bit for {a,b} is stored at little-endian index b(b-1)/2 + a.
The six entries appear in archive order. -/
namespace McKayCatalogue
open Finset SimpleGraph

def masks : Fin 6 → ℕ := ![7060489879472281777395315826471766195081165553969002287371933717519925248, 13579192412377042421334240560804068160657432441576564146393620868456513536, 22855143925584028451460144499512221893163859669865481700358249686001254400, 31689383461971634194437195869710463543169980839074609498179725878197485568, 6953512760086338114101452033155386923152841564227072634250565908322844672, 109758524489978198539503899044357204788647903507835750225351183644346482763]

def archiveEdges : Fin 6 → ℕ := ![104, 103, 102, 101, 105, 100]

def graph (g : Fin 6) : SimpleGraph (Fin 23) :=
  SimpleGraph.fromRel fun a b => a < b ∧ (masks g).testBit (b.val*(b.val-1)/2+a.val)

instance (g : Fin 6) : DecidableRel (graph g).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∨ _)))

def labeling : Fin 6 → Fin 23 → Fin 23 :=
  ![![11, 12, 13, 14, 0, 7, 8, 9, 10, 1, 19, 20, 21, 22, 2, 3, 4, 5, 6, 15, 16, 17, 18], ![9, 10, 11, 8, 6, 12, 13, 14, 5, 7, 15, 16, 17, 18, 0, 1, 2, 3, 4, 19, 20, 21, 22], ![11, 12, 8, 6, 7, 13, 14, 5, 10, 9, 15, 16, 17, 18, 0, 1, 2, 3, 4, 19, 20, 21, 22], ![13, 9, 6, 7, 8, 14, 5, 12, 11, 10, 15, 16, 17, 18, 0, 1, 2, 3, 4, 19, 20, 21, 22], ![6, 7, 8, 9, 10, 5, 11, 12, 13, 14, 15, 16, 17, 18, 0, 1, 2, 3, 4, 19, 20, 21, 22], ![0, 9, 8, 7, 6, 5, 1, 2, 3, 4, 19, 20, 21, 22, 10, 11, 12, 13, 14, 15, 16, 17, 18]]

/-- All entries are bracketed by the same two block graphs up to labeling.
The sparse graph omits a matching between the first two five-element parts. -/
def part (a : Fin 23) : Fin 5 :=
  if a.val < 5 then 0 else if a.val < 10 then 1 else if a.val < 14 then 2
  else if a.val < 19 then 3 else 4

def cycleVertex (x : Fin 5 × Fin 4) (i : Fin 5) : Fin 23 :=
  ![⟨x.1.val, by omega⟩, ⟨5 + (x.1.val+x.2.val+1)%5, by omega⟩,
    ⟨10+x.2.val, by omega⟩, ⟨14+x.1.val, by omega⟩, ⟨19+x.2.val, by omega⟩] i

abbrev cycleEdge (g : Fin 6) (x : Fin 5 × Fin 4) (i : Fin 5) : Sym2 (Fin 23) :=
  s(labeling g (cycleVertex x i), labeling g (cycleVertex x (i+1)))

theorem label_injective : ∀ g, Function.Injective (labeling g) := by decide +kernel

theorem edge_totals : ∀ g, (∑ a, ∑ b, if (graph g).Adj a b then 1 else 0) =
    2 * archiveEdges g := by decide +kernel

theorem edge_lower (g : Fin 6) : 100 ≤ (graph g).edgeFinset.card := by
  have twice := (graph g).sum_degrees_eq_twice_card_edges
  have eqdeg (a : Fin 23) : (∑ b, if (graph g).Adj a b then 1 else 0) = (graph g).degree a := by
    simp [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, sum_boole]
  have h := edge_totals g
  simp_rw [eqdeg] at h
  have lo : ∀ i : Fin 6, 100 ≤ archiveEdges i := by decide
  have := lo g
  omega

theorem cycle_edges : ∀ g x i, cycleEdge g x i ∈ (graph g).edgeSet := by
  change ∀ g x i, (graph g).Adj _ _
  decide +kernel

private theorem base_disjoint : ∀ (p q : Fin 5 × Fin 4) (i j : Fin 5),
    s(cycleVertex p i,cycleVertex p (i+1)) = s(cycleVertex q j,cycleVertex q (j+1)) → p=q := by
  decide +kernel

open scoped Classical in
/-- The twenty explicit five-cycles force at least twenty distinct missing edges. -/
theorem twenty_missing (g : Fin 6) (H : SimpleGraph (Fin 23)) (hb : H.IsBipartite) :
    20 ≤ ((graph g).edgeFinset \ H.edgeFinset).card := by
  classical
  obtain ⟨c⟩ := hb
  have odd : ∀ f : Fin 5 → Fin 2, ∃ i : Fin 5, f i = f (i+1) := by decide
  have miss (p : Fin 5 × Fin 4) : ∃ i, cycleEdge g p i ∉ H.edgeSet := by
    obtain ⟨i, hi⟩ := odd (fun j => c (labeling g (cycleVertex p j)))
    exact ⟨i, fun h => c.valid h hi⟩
  choose idx hi using miss
  have size : 20 = (univ : Finset (Fin 5 × Fin 4)).card := by decide
  rw [size]
  apply Finset.card_le_card_of_injOn (fun p => cycleEdge g p (idx p))
  · intro p _
    exact mem_sdiff.mpr ⟨mem_edgeFinset.mpr (cycle_edges g p (idx p)),fun h => hi p (mem_edgeFinset.mp h)⟩
  · intro p _ q _ he
    apply base_disjoint p q (idx p) (idx q)
    simp only [cycleEdge, Sym2.eq_iff] at he
    simpa only [Sym2.eq_iff, (label_injective g).eq_iff] using he

/-- A particular optimal bipartition for each of the six graphs. -/
def sideMask : Fin 6 → ℕ := ![493442, 7893152, 7890464, 7887904, 7895072, 491582]

def side (g : Fin 6) (v : Fin 23) : Bool := (sideMask g).testBit v.val

def kept (g : Fin 6) : SimpleGraph (Fin 23) where
  Adj u v := (graph g).Adj u v ∧ side g u ≠ side g v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (g : Fin 6) : DecidableRel (kept g).Adj :=
  fun _ _ => inferInstanceAs (Decidable ((graph g).Adj _ _ ∧ side g _ ≠ side g _))

theorem kept_bipartite (g : Fin 6) : (kept g).IsBipartite := by
  let e : Bool ≃ Fin 2 := Fintype.equivFin Bool
  exact ⟨SimpleGraph.Coloring.mk (fun v => e (side g v)) (fun h he => h.2 (e.injective he))⟩

theorem twenty_suffice : ∀ g, ((graph g).edgeFinset \ (kept g).edgeFinset).card = 20 := by
  decide +kernel

/-- This is the numerical exclusion used in the McKay route. The remaining
classification obligation is exhaustiveness of the six representatives. -/
theorem sparse_excludes_catalogue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (small : G.edgeFinset.card ≤ 99)
    (g : Fin 6) : IsEmpty (G ≃g graph g) := by
  constructor
  intro e
  have h := e.card_edgeFinset_eq
  have low := edge_lower g
  omega

end McKayCatalogue
