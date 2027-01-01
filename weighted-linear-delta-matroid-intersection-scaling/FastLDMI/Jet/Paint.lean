import FastLDMI.Jet.Range

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Jet
open Global.Finder Heavy Drift
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g x : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d : Finset V} {l m n L γ : ℕ}
    {w : Problem s B f h q a}
    {u : Record V K} {M : Machine V K} {J : List V}

variable {R b c b' c' : ℕ} {z₁ : First (F s B h f) R}
    {r : Guide s B f h u J}

variable {z z' : Rod V K} {P T D : List (Rod V K)}


open Pulse

def check (x y a : ℤ) (m : ℕ) := do
  let u ← le m 0
  let p ← intEq x y
  let r ← intEq x a
  let b ← either p r
  both u b

theorem check_val (x y a : ℤ) (m : ℕ) :
    (check x y a m).val ↔ m = 0 ∧ (x = y ∨ x = a) := by
  simp only [check,bind_val,both_val,either_val,le,intEq,decide_eq_true_eq,Nat.le_zero]

theorem check_le (x y a : ℤ) (m : ℕ) : (check x y a m).time ≤ 20 := by
  simp only [check,bind_time,le,intEq,either,both,test_time,ref_time,ite_self];decide

def mk (w : Bool) (r t : ℤ) (m k : ℕ) (c : V → K) :=
  Pulse.join w r >>= fun _ => Pulse.join t m >>= fun _ => Pulse.join k c >>= fun _ =>
    ref (Band.mk w r t m k c)

def paint (s : Slots V) (h : V) (q : V → ℤ) (a : ℤ) (z : Rod V K) (l : ℕ) := do
  let i ← ref z.start
  let j ← ref z.stop
  let k ← ref z.key
  let c ← ref z.coeff
  let x ← read q i
  let y ← read q h
  let m ← bucket l
  let b ← check x y a l
  test b (fun _ => mk false x x m k c) (fun _ => do
    let h ← ref s.height
    let r ← read h j
    let t ← read h i
    let u ← scalar .ofNat r
    let v ← scalar .ofNat t
    mk true u v m k c)

theorem paint_val :
    (paint s h q a z l).val = item s h q a z l := by
  simp only [paint,bind_val,ref_val,test_val,check_val,Pulse.read,item,endpoint]
  split <;> rfl

theorem paint_le :
    (paint s h q a z l).time ≤ 100+20*l := by
  simp only [paint,bind_time,test_time,mk,ref_time,Pulse.join,Pulse.scalar,Pulse.read]
  have := bucket_le l
  have := check_le (q z.start) (q h) a l
  simp only [ref_val,bind_val,Pulse.read]
  split <;> omega


end
end FastLDMI.Jet
