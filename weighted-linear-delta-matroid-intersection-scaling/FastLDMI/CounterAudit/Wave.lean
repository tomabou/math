import FastLDMI.CounterAudit.Run
import FastLDMI.Arms.DNS.BFS

/-! Run breadth-first search with precomputed size, fuel and explicit successor and predecessor. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

def budget (a m : ℕ) : Steps.Evaluation ℕ :=
  let t := 24*a
  let z := t+15
  ⟨z*m+1,[.literal,.load,.arithmetic,.literal,.arithmetic,.load,.arithmetic,.literal,.arithmetic,
    .store]⟩

theorem budget_ok (a m : ℕ) : (budget a m).Emits (fuel a m) 10 := by
  refine ⟨?_,rfl⟩
  simp only [budget,fuel,fuelPer]
  ring

def successor (n : ℕ) : Steps.Evaluation ℕ :=
  ⟨n+1,[.load,.literal,.arithmetic,.store]⟩

variable [DecidableEq V]

def wave (N : V → List V) : ℕ → (V → Stamp V) → ℕ →
    List (V × V) → List (V × V) → Measured (V → Stamp V)
  | 0,F,_,_,_ => ⟨F,waveStep⟩
  | _+1,F,_,[],[] => ⟨F,waveStep⟩
  | b+1,F,n,[],z::l =>
    let k := previous (b+1)
    let j := successor n
    let t := wave N k.value F j.value (z::l) []
    ⟨t.result,t.time+(11+k.events.length+j.events.length)⟩
  | b+1,F,n,(x,y)::c,d =>
    let k := previous (b+1)
    if (F y).seen then
      let t := wave N k.value F n c d
      ⟨t.result,t.time+(15+k.events.length)⟩
    else
      let q := outgoing y (N y) d
      let t := wave N k.value (enter F x y n) n c q.result
      ⟨t.result,t.time+q.time+(33+k.events.length)⟩

theorem wave_ok (N : V → List V) (b : ℕ) (F : V → Stamp V) (n : ℕ)
    (c d : List (V × V)) : wave N b F n c d = bfs N b F n c d := by
  induction b generalizing F n c d with
  | zero => rfl
  | succ b ih =>
    cases c with
    | nil =>
      cases d with
      | nil => rfl
      | cons z l =>
        simp only [wave,previous,successor,Nat.add_sub_cancel,ih]
        rfl
    | cons p c =>
      obtain ⟨x,y⟩ := p
      simp only [wave,bfs,previous,Nat.add_sub_cancel,ih]
      split <;> rfl

def breadth (r : V → Bool) (N : V → List V) (a : ℕ) (l : Sized V) :
    Measured (V → Stamp V) :=
  let c := initStamp r l.data
  let p := openEdges r N l.data
  let q := budget a l.size
  let t := wave N q.value c.result 1 p.result []
  ⟨t.result,c.time+p.time+t.time+(14+q.events.length)⟩

theorem breadth_ok (r : V → Bool) (N : V → List V) (a : ℕ) (l : List V) :
    breadth r N a (view l) = DNS.breadth r N a l := by
  rw [breadth,wave_ok,(budget_ok _ _).1,(budget_ok _ _).2]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
