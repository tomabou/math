import FastLDMI.Global.Seek.Test

/-! # Scalar tests on a paired tile and a crossing contact -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}


def pair (v : Axis V) (C : Finset V) (A B : Matrix V V K) := do
  let s ← collect v C
  every s fun i => every s fun j => do
    let x ← cell B i j
    let y ← cell A i j
    same x y

theorem pair_val (v : Axis V) (C : Finset V) (A B : Matrix V V K) :
    (pair v C A B).val ↔ ∀ i ∈ C, ∀ j ∈ C, B i j = A i j := by
  simp [pair,collect_val,every_val,same_val,v.contains]

theorem pair_time (v : Axis V) (A B : Matrix V V K) (c : C.card = 2) :
    (pair v C A B).time ≤ 160+v.len*27 := by
  have j := (collected v C).1
  have t : (collect v C).val.length = 2 := by rw [← List.toFinset_card_of_nodup j.1,j.2,c]
  unfold pair
  rw [bind_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right (collect_le ..) 1) (every_time _ (n:=65) ?_))
  · rw [t];omega
  intro i
  apply le_trans (every_time _ (n:=22) (fun j => le_rfl))
  rw [t]

def leading (x : Bed V K) (i j : V) := do
  let q ← ref x.q
  let z ← Pulse.read q i
  let w ← Pulse.read q j
  let t ← intAdd z w
  let b ← intEq t 0
  test b (fun _ => do
    let A ← ref x.B
    cell A i j)
    (fun _ => ref 0)

theorem leading_val (x : Bed V K) (i j : V) :
    (leading x i j).val = tight x.q x.B i j := by
  simp [leading,tight_apply,Pulse.read,intAdd,intEq,test_val]

theorem leading_time (x : Bed V K) (i j : V) : (leading x i j).time ≤ 29 := by
  simp only [leading,bind_time,ref_time,Pulse.read,intEq,intAdd,test_time,cell_time]
  split <;> decide

def compare (x y : Bed V K) (i j : V) := do
  let a ← leading y i j
  let b ← leading x i j
  same a b

theorem compare_val (x y : Bed V K) (i j : V) :
    (compare x y i j).val ↔ tight y.q y.B i j = tight x.q x.B i j := by
  simp [compare,leading_val,same_val]

theorem compare_time (x y : Bed V K) (i j : V) :
    (compare x y i j).time ≤ 66 := by
  simp only [compare,bind_time,same,fsub,fzero]
  have := leading_time x i j; have := leading_time y i j;omega

def corner (e : U → V) (x y : Bed V K) (i j : U) := do
  let r ← Pulse.read e i
  let s ← Pulse.read e j
  let b ← compare x y r s
  let c ← compare x y s r
  Pulse.both b c

theorem corner_time (e : U → V) (x y : Bed V K) (i j : U) :
    (corner e x y i j).time ≤ 145 := by
  simp only [corner,bind_time,bind_val,Pulse.read,Pulse.both,test_time,ref_time,ite_self]
  have := compare_time x y (e i) (e j)
  have := compare_time x y (e j) (e i);omega

end
end FastLDMI.Global.Seek
