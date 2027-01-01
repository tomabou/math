import FastLDMI.Blocking.Pipe.Tier.LiteSelector

/-! In-place replacement on a short address list. The unary map is idempotent, so repeated addresses may be kept without deduplication. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable {f : X → X} {l : List X}

def swapTo (a b i : X) := if i = b then a else i
def bump (a b : X) (f : X → X) (i : X) := Function.update f i (swapTo a b (f i))

theorem swap_idem (a b i : X) : swapTo a b (swapTo a b i) = swapTo a b i := by
  unfold swapTo;grind

def spread (a b : X) (l : List X) (f : X → X) :=
  l.foldl (bump a b) f

theorem spread_at (a b : X) (l : List X) (f : X → X) (i : X) :
    spread a b l f i = if i ∈ l then swapTo a b (f i) else f i := by
  induction l generalizing f with
  | nil => simp [spread]
  | cons k l ih =>
    change spread a b l (bump a b f k) i = _
    rw [ih]
    by_cases h : i = k
    · subst k
      simp [bump,swap_idem]
    simp [bump,h]

theorem spread_complete (a b : X) (l : List X) (f : X → X)
    (g : ∀ i ∉ l, f i = i) (i : X) :
    spread a b (b::l) f i = swapTo a b (f i) := by
  rw [spread_at]
  split
  · rfl
  next h =>
    simp only [List.mem_cons,not_or] at h
    rw [g i h.2]
    exact (if_neg h.1).symm

def replaceCost (n : ℕ) :=
  callWith 4+produce 1+test1+n*(test1+readNode 2+fetch1+test1+store1+pass1)

theorem replace_bound (n : ℕ) : replaceCost n ≤ 16*(n+1) := by
  unfold replaceCost
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

