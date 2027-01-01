import FastLDMI.Audit.Closures.Interval
import FastLDMI.Blocking.Pipe.Tier.Emit
import FastLDMI.Blocking.Pipe.Tier.ClipTime

/-!
# Two counter implementations for the tree level

The support scan starts by clearing the mask via the existing scalar
loop. A successful direction appends references to a column and a row.
Each occurrence of a three-unit node access is a counter step.
-/
namespace FastLDMI.Audit.Intervals
open MM MM.Schur Blocking.Tree Blocking.Tree.Tier
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Control
noncomputable section
variable {K : Type} {N m k : ℕ}

def marks (s : Latch (Fin N)) (Q : Finset (Fin N)) :=
  over (s.scatter Q []) fun i (f : Finset (Fin N) × ℕ) =>
    let h := i ∈ Q ∧ s.lock i ∧ s.arm i ∈ Q
    let u := if h then insert i (insert (s.arm i) f.1) else f.1
    let p := if i ∈ Q ∧ s.paid i then f.2+1 else f.2
    ⟨(u,p),callWith 3+fields 2+fields 3+5*fetch1+
      3*test1+3*arith1+test1+(if h then 2*store1 else pass1)+
      test1+test1+(if i ∈ Q ∧ s.paid i then arith1 else pass1)+produce 2⟩

theorem marks_ok (s : Latch (Fin N)) (Q : Finset (Fin N)) :
    marks s Q = s.scatter Q (List.finRange N) := by
  apply realize
  · rfl
  intro i l
  rw [Latch.scatter]
  simp only [Result.mk.injEq,true_and]
  rw [show readNode 2 = 3 from rfl]
  omega

open Sweep

def spots (N m : ℕ) (E D : Sq K k) (b : Flags k) :=
  over (Result.mk ([] : List (Spot N k K)) (readNode 0+formNode 0+produce 1))
    fun p y =>
      let w := callWith 6+arith1+test1+fetch1+test1+produce 1
      if h : m+p.val < N ∧ b p then
        ⟨spot E D h.1 :: y,w+2*fetch1+formNode 3+formNode 2⟩
      else ⟨y,w+pass1⟩

theorem spots_ok (N m : ℕ) (E D : Sq K k) (b : Flags k) :
    spots N m E D b = Sweep.emit N m E D b (List.finRange k) := by
  apply realize
  · rfl
  intro p l
  rw [Sweep.emit]
  dsimp only
  split <;> simp only [Result.mk.injEq,true_and,show readNode 2 = 3 from rfl] <;> omega

end
end FastLDMI.Audit.Intervals
