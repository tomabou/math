import FastLDMI.Execution.Control.ScaleRoom
import FastLDMI.Blocking.Pipe.Scalar.PathActions

/-! Calls pass one scalar per argument. Returns transfer a fixed number of references or scalar registers. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Control

def transfer (args : List ℕ) : Sheet :=
  args.map (fun x => (.load,[x])) ++ args.map (fun x => (.store,[x])) ++ [(.jump,[])]

theorem transfer_cost (args : List ℕ) :
    (transfer args).length = callWith args.length := by
  simp [transfer,callWith,fields,sendArgs,fetch1,pass1]

theorem transfer_bound {args : List ℕ} (h : ∀ x ∈ args, x ≤ b) :
    Within b (transfer args) := by
  rw [transfer]
  refine within_join.mpr ⟨within_join.mpr ⟨?_,?_⟩,by simp [Within]⟩
  all_goals
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    simpa using h x hx

def deliver (n : ℕ) := mark
  (List.replicate n .load ++ List.replicate n .store ++ [.jump])

theorem deliver_cost (n : ℕ) : (deliver n).length = produce n := by
  simp [deliver,mark,produce,fields,fetch1,returnArgs,store1,pass1]

theorem deliver_bound (n b : ℕ) : Within b (deliver n) := bare b _

end FastLDMI.Steps.Arithmetic
