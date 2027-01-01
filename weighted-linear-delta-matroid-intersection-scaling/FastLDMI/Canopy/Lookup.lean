import FastLDMI.Canopy.Track
import FastLDMI.Pulse.Index

/-! # Logarithmic search and a single physical matrix lookup -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]

def check (v : Axis V) (M : Fin (k+1) → V → V) (i j : V) (r : Fin (k+1)) := do
  let m ← read M r
  let x ← read m i
  let y ← read m j
  let z ← le r.val 0
  let q ← equal v x y
  let f ← Pulse.neg q
  either z f

def locate (v : Axis V) (M : Fin (k+1) → V → V) (i j : V) := greatest (check v M i j)

theorem locate_val [Fintype V] (v : Axis V) {s : Fin k → Event V K}
    {P : Input V K} {D : Finset V} (w : Unroll.Path P D s) (i j : V) :
    (locate v (groups w) i j).val = atTime w i j := by
  apply greatest_val
  intro a
  simp only [check,bind_val,Pulse.read,le,equal,either_val,neg_val,
    groups,decide_eq_true_eq,before_iff]
  simp only [Fin.ext_iff,Fin.val_zero,Nat.le_zero_eq]
  <;> rfl

theorem locate_le (v : Axis V) (M : Fin (k+1) → V → V) (i j : V)
    (g : k < 2^h) : (locate v M i j).time ≤ 16+h*67 := by
  apply greatest_le (n:=27) _ g
  intro r
  simp only [check,bind_time,Pulse.read,le,equal,Pulse.neg,either,
    test_time,ref_time,ite_self]
  decide

variable [DecidableEq K]

def leaf (z : Twig V K) (i j : V) := do
  let a ← eval (K:=K) (.atom .unpack) z
  view a (fun _ => ref 0) (fun b =>
    view b (fun r => do
      let J ← snd r
      cell J i j) (fun _ => ref 0))

theorem leaf_val (z : Twig V K) (i j : V) :
    (leaf z i j).val = match z with
      | .pair _ J => J i j
      | _ => 0 := by cases z <;> rfl

theorem leaf_le (z : Twig V K) (i j : V) : (leaf z i j).time ≤ 30 := by
  cases z <;> simp [leaf,eval,Micro.Code.time,Micro.Atom.time,view,unpack,Sum.elim,snd]

def lookup (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) (B : Matrix V V K)
    (r : Fin (k+1)) (i j : V) := do
  let m ← ref Y.m
  let x ← read m i
  let y ← read m j
  let t ← equal v x y
  test t (fun _ => do
    let c ← ref Y.nodes
    let z ← read c x
    leaf z i j) (fun _ => do
    let p ← Pulse.restrict k r.val
    Pulse.cases p (fun _ => cell B i j) (fun a => do
      let e ← read s a
      let b ← ref e.low
      let A ← ref b.B
      cell A i j))

theorem lookup_val (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) (B : Matrix V V K)
    (r : Fin (k+1)) (i j : V) : (lookup v s Y B r i j).val = gate s Y B r i j := by
  simp only [lookup,bind_val,ref_val,Pulse.read,equal,test_val,decide_eq_true_eq,leaf_val,
    restrict_val,cases_val,cell_val,gate]
  split
  · rfl
  by_cases g : r.val < k
  · simp only [dif_pos g]
  simp only [dif_neg g]

theorem lookup_le (v : Axis V) (s : Fin k → Event V K) (Y : Stripe V K) (B : Matrix V V K)
    (r : Fin (k+1)) (i j : V) : (lookup v s Y B r i j).time ≤ 52 := by
  simp only [lookup,bind_time,ref_time,ref_val,Pulse.read,equal,test_time,restrict_time,cases_time,cell_time]
  have := leaf_le (Y.nodes (Y.m i)) i j
  split
  · omega
  split <;> omega

end FastLDMI.Harvest.Code
