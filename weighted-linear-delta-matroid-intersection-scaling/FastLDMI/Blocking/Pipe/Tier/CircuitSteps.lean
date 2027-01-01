import FastLDMI.Blocking.Pipe.Tier.CircuitRun

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

variable {q : Room d} {s : Table q I K} {b₀ b₁ : Memo X I K}
    {Y G : Type} {P : Pad I → Y → Prop} {Q : Pad I → G → Prop}
    {z : Result (Table q I K × Y)}


/-- Upper envelope for the grammar dispatches. A production consumes
at most two tokens (the duel and a pivot/flat detail), one answer,
and a return flag for each child. Products of fields here account
for pattern matching only. No vector data are read in this step. -/
def parseNode (z : Result (Table q I K × Y)) : Result (Table q I K × Y) :=
  ⟨z.value,2*tokenRead 6 + 3*readNode 4 + lowerRead + 2*backPath +
    callWith 8 + z.cost + produce 2⟩

/-- One local case dispatch and its bounded-size record operations. -/
def dispatch (z : Result (Table q I K × Y)) : Result (Table q I K × Y) :=
  ⟨z.value,3*readNode 4 + fields 8 + 2*formNode 4 +
    callWith 8 + z.cost + produce 2⟩

theorem Run.parseNode (h : Run R s b₀ P z n) :
    Run R s b₀ P (Wire.parseNode z) (n+1) := by
  refine ⟨h.ext,h.store,h.post,h.growth.trans (by simp [Nat.add_assoc]),?_⟩
  have t := h.time
  simp only [Wire.parseNode,add_mul,one_mul]
  unfold rate at *
  scalar_charges

theorem Run.dispatch (h : Run R s b₀ P z n) :
    Run R s b₀ P (Wire.dispatch z) (n+1) := by
  refine ⟨h.ext,h.store,h.post,h.growth.trans (by simp [Nat.add_assoc]),?_⟩
  have t := h.time
  simp only [Wire.dispatch,add_mul,one_mul]
  unfold rate at *
  scalar_charges

/-- Directory lookup, mask pointer tag and payload. A pin emits a leaf.
We budget the allocation on both branches. -/
def fetch (a : X) (s : Table q I K) : Result (Table q I K × ℕ) :=
  let v := follow s.pad (s.mask (s.names.key a))
  ⟨({s with pad := v.1},v.2),fields 10 + test1 + readNode 1 +
    fields 2 + formNode 1 + push1 + arith1 + storeFields 2 + produce 2⟩

theorem Stores.fetch (h : Stores R s b₀) (a : X) :
    Run R s b₀ (isMask (b₀.hold a) R) (Wire.fetch a s) 1 := by
  have t : Describes R s.pad (s.mask (s.names.key a)) (b₀.hold a) := by
    rw [h.key];exact h.mask _
  obtain ⟨e,g,u⟩ := t.follow_ok
  exact ⟨e,h.grow e,u,g,by simp only [Wire.fetch,rate];scalar_charges⟩


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
