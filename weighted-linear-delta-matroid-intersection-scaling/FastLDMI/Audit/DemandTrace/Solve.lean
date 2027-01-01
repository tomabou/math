import FastLDMI.Audit.DemandTrace.Bind
import FastLDMI.Audit.Harvest.Array

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

open Sum

def opposite (k : Axes T I) : Replay (Platter.opposite k) :=
  view k (fun i => retag (inl i)) fun j =>
  view j
    (fun i => link (retag (inr i : I ⊕ I)) (fun z => retag (inr z)))
    (fun i => link (retag (inl i : I ⊕ I)) (fun z => retag (inr z)))

def report (j : Batch.Result T I) : Replay (Platter.report j) :=
  link (second j) fun u =>
  link (second u) fun b =>
  link (lt b 1) fun v =>
  test v (fun _ => literal none) (fun _ => retag (some j))

variable (c : Device T I K n)

/-- Use the same named dispatcher in the argument of Report as in the
executed code. The concrete query has definitionally the same body. -/
def dispatchQuery (v : Platter.View (Axes T I) K) (live : Finset T) (g : ℕ) := do
  let H ← Pulse.fst v
  let x ← Pulse.snd v
  let s ← Pulse.fst x
  let y ← Pulse.snd x
  let B ← Pulse.fst y
  let z ← Pulse.snd y
  let goal ← Pulse.join live g
  let r ← Pulse.join z goal
  let w ← Pulse.join B r
  let arg ← Pulse.join s w
  dispatch c s H arg

def query (v : Platter.View (Axes T I) K) (live : Finset T) (g : ℕ) :
    Report c (Platter.Concrete.query c.terms c.pairs c.settings.axis c.valid c.width v live g) := by
  change Report c (dispatchQuery c v live g)
  refine after (first v) ?_
  intro H
  refine after (second v) ?_
  intro x
  refine after (first x) ?_
  intro s
  refine after (second x) ?_
  intro y
  refine after (first y) ?_
  intro B
  refine after (second y) ?_
  intro z
  refine after (pair live g) ?_
  intro goal
  refine after (pair z goal) ?_
  intro r
  refine after (pair B r) ?_
  intro w
  refine after (pair s w) ?_
  intro arg
  exact batch c s H arg

def enter (x : Cache.Rig.Exposed T I K) :
    Report c (Platter.Concrete.search c.settings c.terms c.pairs c.valid c.width x) := by
  refine after (first x) ?_
  intro X
  refine after (second x) ?_
  intro p
  refine after (first p) ?_
  intro A
  refine after (second p) ?_
  intro l
  refine after (first l) ?_
  intro z
  refine after (second l) ?_
  intro r
  refine after (first r) ?_
  intro live
  refine after (second r) ?_
  intro u
  refine after (first u) ?_
  intro g
  refine after (tab c.settings.axis opposite) ?_
  intro m
  refine chain (form c m X A z g) ?_
  intro v
  refine chain (query c v live g) ?_
  intro b
  exact localStep c (report b)

def solve (x : Cache.Rig.Exposed T I K) : Run T I K (Marked.Answer T I) :=
  (enter c x).run

theorem solve_exact (x : Cache.Rig.Exposed T I K) :
    Exact c (solve c x) (Platter.Concrete.search c.settings c.terms c.pairs c.valid c.width x) :=
  (enter c x).ok

end
end FastLDMI.Audit.DemandTrace
