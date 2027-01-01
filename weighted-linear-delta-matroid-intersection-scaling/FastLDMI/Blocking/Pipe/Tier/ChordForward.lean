import FastLDMI.Blocking.Pipe.Tier.ChordTips

/-! # Build the tip table and common zero mask in creation order -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}


structure Table (I : Type) where
  size : ℕ
  tips : ℕ → Option I
  marks : ℕ → Bool

/-- The mutable tables grow by one cell each on return from the suffix.
The functions beyond the occupied prefix are never read. -/
def forward : Circuit I → Result (Table I)
  | [] => ⟨⟨0,fun _ => none,fun _ => false⟩, readNode 0 + 3*store1 + produce 3⟩
  | e::g =>
    let p := forward g
    let z := p.value
    let t := tip z.tips e
    ⟨⟨z.size+1,Function.update z.tips z.size t.value,z.marks⟩,
      readNode 2 + callWith 1 + p.cost + fields 3 + callWith 2 + t.cost +
      arith1 + 2*store1 + produce 3⟩

theorem eval_low (l : a < g.length) :
    Circuit.eval (e::g) a = Circuit.eval g a := by
  rw [Circuit.eval,if_neg l.ne]

theorem eval_high (e : Gate I) (g : Circuit I) :
    Circuit.eval (e::g) g.length = e.run (Circuit.eval g) := by
  rw [Circuit.eval,if_pos rfl]

theorem tracks_low {t : ℕ → Option I} (h : Tracks (e::g) t) :
    Tracks g t := by
  intro a l
  have r := h a (by simpa using l.trans (Nat.lt_succ_self g.length))
  rw [eval_low l] at r
  exact r

theorem forward_ok (h : Circuit.sound g) :
    (forward g).value.size = g.length ∧ Tracks g (forward g).value.tips ∧
      (forward g).value.marks = fun _ => false := by
  induction g with
  | nil => exact ⟨rfl,fun _ p => by simp at p,rfl⟩
  | cons e g ih =>
    obtain ⟨s,t,v⟩ := ih h.2
    simp only [forward,s,v,List.length_cons]
    refine ⟨trivial,?_,trivial⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
    · rw [eval_low l,Function.update_of_ne l.ne]
      exact t i l
    rw [eval_high,Function.update_self]
    exact tip_ok t h.1

theorem forward_cost (g : Circuit I) :
    (forward g).cost ≤ 54*g.length+12 := by
  induction g with
  | nil => simp only [forward,List.length_nil];scalar_charges
  | cons e g ih =>
    have := tip_cost (forward g).value.tips e
    simp only [forward,List.length_cons]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
