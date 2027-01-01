import FastLDMI.TS2.Launch.Cell

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Launch

open Recursive Activation Gauge Current
variable {m : ℕ} {K : Type} [Field K]
    {L M R : Matrix (Space m) (Space m) K} {B G Q : PairTable m K}
    {S : Chart (Nodes m) (Fin m) K} {α g : Labels m → K} {d : Axis (Space m)}
    {x y z : Store (Space m) K} {l u : ℤ}

open Pulse (ref read test tab fill test_val test_time tab_val tab_le fill_val fill_time
  cell equal fadd fsub fmul intAdd bind_time bind_val ref_val ref_time)

theorem level_time (d : Axis (Space m)) (p : Space m → Space m) (q : Space m → ℤ)
    (l : ℤ) (i : Space m) :
    (level d p q l i).time ≤ 20 := by
  simp only [level,bind_time,bind_val,test_time,equal,Pulse.read,ref_time]
  split <;> decide

theorem emit_time (d : Axis (Space m)) (p : Space m → Space m)
    (M : Matrix (Space m) (Space m) K) (h : Space m) (r : Space m → K)
    (i j : Space m) : (emit d p M h r i j).time ≤ 100 := by
  simp only [emit,bind_time,bind_val,test_time,equal,Pulse.read,ref_time,flag,gate,cell,
    fadd,fmul,fsub,ite_self]
  split
  · decide
  split <;> decide

def write (d : Axis (Space m)) (p : Space m → Space m) (x : Store (Space m) K)
    (h : Space m) (l : ℤ) (r : Space m → K) := do
  let a ← ref x.m
  let b ← ref x.nodes
  let s ← ref x.q
  let M ← ref x.B
  let q ← tab d (level d p s l)
  let B ← fill d d (emit d p M h r)
  let e ← ref (Bed.mk a q B)
  ref (Store.mk e b)

theorem write_val (d : Axis (Space m)) (x : Store (Space m) K) (l : ℤ) (r : Space m → K) :
    (write d mate x (main m) l r).val = fresh x l r := by
  have e : (fill d d (emit d mate x.B (main m) r)).val =
      cut x.B + Gauge.spoke (main m) r := by
    ext i j; simp [fill_val,emit_val]
  simp only [write,bind_val,ref_val,e,tab_val,level_val]
  rfl

theorem write_time (d : Axis (Space m)) (p : Space m → Space m)
    (x : Store (Space m) K) (h : Space m) (l : ℤ) (r : Space m → K) :
    (write d p x h l r).time ≤ 150*(d.len+1)^2 := by
  have a := tab_le d (level_time d p x.q l)
  have b := fill_time d d (emit_time d p x.B h r)
  simp only [write,bind_time,bind_val,ref_val,ref_time]
  nlinarith [Nat.zero_le d.len,Nat.zero_le (d.len^2)]

end Launch

end
end FastLDMI.TS2
