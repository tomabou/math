import FastLDMI.Global.Press.Main

/-! # Sparse per-label programs for physical functionals -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

def hit (s : Slots V) (q : V → ℤ) (i : V) (w : Heavy.Band V K) := do
  let b ← ref w.priority
  let lo ← ref w.lo
  let hi ← ref w.hi
  let z ← test b (fun _ => do
    let t ← ref s.height
    let n ← Pulse.read t i
    ref (n : ℤ)) (fun _ => Pulse.read q i)
  let a ← intLE lo z
  let d ← intLE z hi
  both a d

theorem hit_val (s : Slots V) (q : V → ℤ) (i : V) (w : Heavy.Band V K) :
    (hit s q i w).val = w.contains s q i := by
  apply Bool.eq_iff_iff.mpr
  simp [hit,test_val,both_val,Pulse.read,intLE,Heavy.Band.contains]

theorem hit_le (s : Slots V) (q : V → ℤ) (i : V) (w : Heavy.Band V K) :
    (hit s q i w).time ≤ 28 := by
  simp only [hit,test_time,bind_time,ref_time,Pulse.read,intLE,both,ite_self]
  split <;> decide

def accept (s : Slots V) (q : V → ℤ) (i : V) (w : Heavy.Band V K)
    (l : List (Heavy.Band V K)) := do
  let z ← hit s q i w
  test z (fun _ => Pulse.cons w l) (fun _ => ref l)

def filterBands (s : Slots V) (q : V → ℤ) (i : V) (l : List (Heavy.Band V K)) :=
  roll l ref [] (accept s q i)

theorem filter_val (s : Slots V) (q : V → ℤ) (i : V) (l : List (Heavy.Band V K)) :
    (filterBands s q i l).val = l.filter (fun w => w.contains s q i) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    change (accept s q i w (filterBands s q i l).val).val = _
    simp only [accept,bind_val,test_val,hit_val,Pulse.cons,ref_val,ih,List.filter_cons]

theorem filter_le (s : Slots V) (q : V → ℤ) (i : V) (l : List (Heavy.Band V K)) :
    (filterBands s q i l).time ≤ 3+l.length*43 := by
  refine roll_le (n:=1) (m:=36) _ _ _ (fun _ => le_rfl) ?_
  intro w l
  simp only [accept,bind_time,test_time,Pulse.cons,ref_time]
  have := hit_le s q i w
  split <;> omega

end
end FastLDMI.Global.Press
