import FastLDMI.Global.Grid.Above

/-! # Recording each selected crossing edge exactly once -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

abbrev Block (W : Type) := (W → Bool) × List (W × W × W)

def seed (a : Axis W) (r : W) := do
  let m ← tab a (fun v => Pulse.equal a v r)
  let l ← ref ([] : List (W × W × W))
  Pulse.join m l

theorem seed_time (a : Axis W) (r : W) :
    (seed a r).time ≤ 20+a.len*7 := by
  have p := tab_le (p:=fun v => Pulse.equal a v r) a (n:=3) (fun _ => le_rfl)
  rw [seed,bind_time,bind_time]
  change _ + 1 + (1+1+4) ≤ _
  omega

def extend (z : Block W) (e u v : W) := do
  let s ← Pulse.fst z
  let l ← Pulse.snd z
  let s' ← put s v true
  let p ← Pulse.join u v
  let q ← Pulse.join e p
  let l' ← cons q l
  Pulse.join s' l'

def chooseEdge (B : Numeric.Tree T W) (z : Block W) (e : W) := do
  let u ← Pulse.read B.src e
  let v ← Pulse.read B.dst e
  let s ← Pulse.fst z
  let t ← Pulse.read s u
  test t (fun _ => extend z e u v) (fun _ => extend z e v u)

def add (a : Axis W) (B : Numeric.Tree T W) (z : Block W) (_ : W) := do
  let s ← Pulse.fst z
  let o ← Spans.first a B s
  Pulse.cases o (fun _ => ref z) (chooseEdge B z)

theorem choose_time (B : Numeric.Tree T W) (z : Block W) (e : W) :
    (chooseEdge B z e).time ≤ 60 := by
  simp only [chooseEdge,bind_time,test_time,extend,put,Pulse.join,Pulse.fst,Pulse.snd,
    Pulse.read,Pulse.cons,ite_self]
  decide

theorem add_time (a : Axis W) (B : Numeric.Tree T W) (z : Block W) (i : W) :
    (add a B z i).time ≤ 80+a.len*56 := by
  have c := first_le a B z.1
  simp only [add,bind_time,bind_val,Pulse.fst]
  cases h : (Spans.first a B z.1).val with
  | none => simp only [Pulse.cases,ref_time]; omega
  | some e => simp only [Pulse.cases]; have := choose_time B z e; omega

structure Packed (B : Numeric.Tree T W) (r : W) (z : Block W) : Prop where
  trail : Trail B z.1 z.2
  root : z.1 r = true

structure Added (B : Numeric.Tree T W) (r : W) (z z' : Block W) : Prop where
  packed : Packed B r z'
  count : (missing B z'.1).card ≤ (missing B z.1).card - 1
  length : z'.2.length ≤ z.2.length + 1

variable {z : Block W}

theorem append (k : Packed B r z) (g : B.Link e u v)
    (old : z.1 u = true) (new : z.1 v = false) :
    Added B r z (extend z e u v).val := by
  have eq : (extend z e u v).val.1 = Function.update z.1 v true := rfl
  refine ⟨⟨.more k.trail g old new,?_⟩,?_,le_rfl⟩
  · simp only [eq,Function.update_apply,k.root,ite_self]
  have q : missing B (extend z e u v).val.1 = (missing B z.1).erase v := by
    rw [eq]; ext j
    by_cases a : j = v
    · simp [a,missing]
    simp [missing,a,Function.update_of_ne a]
  rw [q,card_erase_of_mem (show v ∈ missing B z.1 from mem_filter.mpr ⟨g.rev.first,new⟩)]

end
end FastLDMI.Global.Sweep
