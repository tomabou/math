import GMP.Near.Aggregate.Resolve

/-!
# Common initialization for all numerical states

Building the union graph and building the ordinary lists are one
checked program. The latter reads the actual graph registrations
including all duplicates. These same records supply the small lists.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins

variable {k : ℕ} {E : Type}

abbrev Axes := Array Radix.Key × ℕ × ℕ
abbrev Raw (k : ℕ) (E : Type) := Source k × Axes × E
abbrev Initial (p : Method k) (E : Type) := (Source k × p.State) × Graph × Memory E

def feed (g : Graph) (r : Axes) : Feed := ((g,r.1),r.2)

def prepare (p : Method k) (v : Raw k E) : Run (Initial p E) :=
  Cost.bind (p.build v.1) fun g =>
  keep (v.1,g.2) (bootstrap (feed g.1 v.2.1,v.2.2))

theorem checkedPrepare (p : Method k) : Checked Bit (prepare (E := E) p) := by
  have move : Move Bit (fun z : (Axes × E) × Source k × Graph × p.State =>
      ((z.2.1,z.2.2.2),feed z.2.2.1 z.1.1,z.1.2)) := by
    unfold feed
    certify_cost
  exact .pipe (.input .swap (.frame p.checkedBuild)) (.input move (.frame checkedBootstrap))

structure Admissible (s : Source k) (r : Axes) : Prop where
  positive : 0 < r.2.2
  size : r.1.size = s.2.2.size
  ranks : ∀ i < r.1.size, ∀ t < 4, axis (r.1[i]?.getD (0,0,0,0)) t < r.2.1

structure Formed (p : Method k) (C : ℕ) (s : Source k) (r : Axes) (N : Network) : Prop
    extends Linked p C s N where
  layout : Layout N.g s.2.2.size N.height (C*s.1.2.2.2)
  count : Near.count N.g ≤ C*(s.1.2.1+s.2.2.size*width s.1.1/s.1.2.2.2+1)*s.1.2.2.1^2
  registrations : N.g.2.2.size ≤ C*s.2.2.size*width s.1.1
  suitable : Suitable (feed N.g r)

def material (s : Source k) (r : Axes) (N : Network) (C D : ℕ) :=
  C*(s.1.1+s.2.2.size*width s.1.1+count N.g+s.1.2.1+1) + D*overhead (feed N.g r)+1

variable {f : Bool} {p : Method k} {s : Source k} {r : Axes} {C : ℕ}

theorem form (method : Near.Correct f p C) (ready : Ready s) (axes : Admissible s r) :
    ∃ N, Formed p C s r N ∧
      (p.build s).2 ≤ C*(s.1.1+s.2.2.size*width s.1.1+count N.g+s.1.2.1+1) := by
  obtain ⟨layout,n,z,cost,_⟩ := method.result _ ready
  obtain ⟨rank,shape⟩ := Union.shape_of_layout layout
  let N : Network := ⟨_,_,rank,shape⟩
  refine ⟨N,⟨⟨rfl,rfl⟩,layout,n,z,⟨axes.positive,?_,axes.ranks⟩⟩,cost⟩
  change ∃ h b, Layout N.g r.1.size h b
  rw [axes.size]
  exact ⟨_,_,layout⟩

theorem prepare_spec {a : Access E} {g : Gate E} {rates : Rates} {S : Snapshot E} {e : E}
    (cost : Bins.Bounds a g rates) (method : Near.Correct f p C)
    (ready : Ready s) (axes : Admissible s r) (valid : S.valid e) (c : Cuts) :
    let z := prepare p (s,r,e)
    ∃ N, Formed p C s r N ∧ z.1.1 = (s,(p.build s).1.2) ∧ z.1.2.1 = N.g ∧
      z.1.2.2.1.2 = e ∧ Booted (feed N.g r) S c z.1.2.2 ∧
      z.2+memoryBank S rates.inner z.1.2.2 ≤ S.bank e+material s r N C rates.start := by
  obtain ⟨N,built,time⟩ := form method ready axes
  obtain ⟨eq,out,boot,pay⟩ := cost.initial _ S c e built.suitable valid
  simp only [prepare,Cost.bind,keep,← built.graph]
  refine ⟨N,built,trivial,eq,out,boot,?_⟩
  unfold material
  omega

end GMP.Near.Aggregate
