import FastLDMI.Blocking.Pipe.Tier.CircuitSteps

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


def emit (i : I) (s : Table q I K) : Result (Table q I K × ℕ) :=
  ⟨({s with pad := s.pad.singleton i},s.pad.next),
    fields 4 + formNode 1 + push1 + arith1 + storeFields 2 + produce 2⟩

def combine (n m : ℕ) (s : Table q I K) : Result (Table q I K × ℕ) :=
  ⟨({s with pad := s.pad.unite n m},s.pad.next),
    fields 5 + 2*test1 + formNode 2 + push1 + arith1 + storeFields 2 + produce 2⟩

theorem Stores.emit (h : Stores R s b₀) (g : R.Admits ψ) (a : i ∈ R.vertices) :
    Run R s b₀ (isMask (fiber R.vertices ψ i) R) (Wire.emit i s) 1 := by
  have e := s.pad.append_ext (.atom i) trivial
  exact ⟨e,h.grow e,branch _ g a,le_rfl,by simp only [Wire.emit,rate];scalar_charges⟩

theorem Stores.combine (h : Stores R s b₀) (a : Mask R s.pad n U) (b : Mask R s.pad m V) :
    Run R s b₀ (isMask (U ∪ V) R) (Wire.combine n m s) 1 := by
  obtain ⟨e,l,u⟩ := unite a b
  exact ⟨e,h.grow e,u,l.le,by simp only [Wire.combine,rate];scalar_charges⟩

variable [Fintype X]

/-- The key is read before combining the two classes. Only the new
class representative's mask field is modified. -/
def write (a b : X) (n : ℕ) (s : Table q I K) : Result (Table q I K × Unit) :=
  let k := s.names.key a
  let r := Directory.combine q s.names.table a b
  ⟨({s with names := ⟨r.value,(s.names.good.combine a b).funded⟩,mask := Function.update s.mask k (.ref n)},()),
    fields 9 + test1 + callWith 3 + r.cost + formNode 1 + storeFields 2 + produce 2⟩

theorem Stores.write (h : Stores R s b₀) (a b : X)
    (u : Mask R s.pad n (b₀.joined a b U)) :
    Run R s (b₀.link a b U) (trivialOut I) (Wire.write a b n s) 1 := by
  have t := s.names.good.combine a b
  have e := t.value
  have l := t.cost
  refine ⟨.refl _,⟨?_,h.used,h.val,?_⟩,trivial,Nat.le_succ _,
    by simp only [Wire.write,Registry.credit,rate];scalar_charges⟩
  · exact e.trans (congrArg (fun z => fuse z a b) h.key)
  intro j
  simp only [Wire.write,h.key,Memo.link,Function.update_apply]
  split
  · exact .ref u
  exact h.mask _


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
