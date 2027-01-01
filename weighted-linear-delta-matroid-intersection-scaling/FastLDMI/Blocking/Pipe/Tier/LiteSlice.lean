import FastLDMI.Blocking.Pipe.Tier.LiteSplitLane

/-! The front driver needs just one page of each row. Erase and scaled subtraction on these pages leave all other coordinates implicitly zero. -/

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

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

variable {sl : Lane I K} {ρ : (I → K) → I → K} {b₀ : Mini I K}

def slice (H : Finset I) (x : I → K) := (Page.ofRow H x).data

theorem hit (m : k ∈ H) (x : I → K) : slice H x k = x k := Page.access m
theorem miss (m : k ∉ H) (x : I → K) : slice H x k = 0 := if_neg m
theorem clipped (H : Finset I) (x : I → K) : Agrees H (slice H x) x :=
  fun _ m => hit m _

theorem square (w : Zone I X K) (i : I) : slice w.H (w.diag i) = w.diag i := by
  funext j
  by_cases m : j ∈ w.H
  · exact hit m _
  simp [miss m,Zone.diag,block,m]

def localClear (H : Finset I) (b : Mini I K) : Result (I → K) :=
  ⟨erase b.right.bits b.x,localOps 5 1 1+callWith 2+
    H.card*(readNode 2+fetch1+fetch1+test1+store1+pass1)⟩

theorem localClear_ok (H : Finset I) (l : Lane I K) :
    (localClear H (Mini.store H (slice H) l)).value = slice H l.screen := by
  funext i
  by_cases m : i ∈ H
  · simp only [localClear,Mini.store,Tag.project,Lane.screen,hit m,erase,mem_inter,m,true_and]
  simp [localClear,Mini.store,Tag.project,miss m,erase,m]

theorem localClear_cost (H : Finset I) (l : Mini I K) :
    (localClear H l).cost ≤ 32*(H.card+1) := by
  simp only [localClear,localOps];scalar_charges

def localBlend (H : Finset I) (x y : I → K) (k : I) : Result (I → K) :=
  ⟨later x y k,localOps 5 1 1+2*directRow+arith1+callWith 3+
    H.card*(readNode 2+2*directRow+2*arith1+store1+pass1)⟩

theorem localBlend_ok (m : k ∈ H) (x y : I → K) :
    (localBlend H (slice H x) (slice H y) k).value = slice H (later x y k) := by
  funext i
  by_cases n : i ∈ H
  · exact ((clipped H x).later (clipped H y) m i n).trans (hit n _).symm
  simp [localBlend,later,miss n]

theorem localBlend_cost (H : Finset I) (x y : I → K) (k : I) :
    (localBlend H x y k).cost ≤ 64*(H.card+1) := by
  simp only [localBlend,localOps,directRow];scalar_charges

def localResidue (H : Finset I) (x y : I → K) (k : I) : Result (I → K) :=
  let z := if y k = 0 then localBlend H x y k else localBlend H y x k
  ⟨z.value,directRow+test1+callWith 4+z.cost+produce 1⟩

theorem localResidue_ok (m : k ∈ H) (x y : I → K) :
    (localResidue H (slice H x) (slice H y) k).value = slice H (Lane.residue x y k) := by
  simp only [localResidue,Lane.residue,Lane.pivoting,Lane.waiting,hit m]
  split <;> exact localBlend_ok m .. 

theorem localResidue_cost (H : Finset I) (x y : I → K) (k : I) :
    (localResidue H x y k).cost ≤ 96*(H.card+1) := by
  simp only [localResidue,directRow]
  split
  · have := localBlend_cost H x y k;scalar_charges
  have := localBlend_cost H y x k;scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

