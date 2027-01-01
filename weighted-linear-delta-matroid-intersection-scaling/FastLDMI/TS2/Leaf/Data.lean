import FastLDMI.TS2.Leaf.Bud

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Leaf

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

def make (K : Type) [Field K] (k i j : Fin n) := do
  let a ← Pulse.equal (Strip.fin n) i j
  let b ← Pulse.equal (Strip.fin n) i k
  let y ← test a (fun _ => ref (1:K)) (fun _ => ref 0)
  let u ← Pulse.neg b
  Pulse.join y u

theorem make_val (K : Type) [Field K] (k i j : Fin n) :
    (make K k i j).val = data K k i j := by
  apply Prod.ext
  · simp [make,data,bind_val,Pulse.equal,test_val,Matrix.one_apply,Pulse.join]
  apply Bool.eq_iff_iff.mpr
  simp [make,data,bind_val,Pulse.neg_val,Pulse.equal,Pulse.join]

theorem make_time (K : Type) [Field K] (k i j : Fin n) : (make K k i j).time = 20 := by
  simp only [make,bind_time,Pulse.equal,test_time,ref_time,Pulse.neg,Pulse.join,ite_self]

def draw (K : Type) [Field K] (k : Fin n) (s : Bool) :=
  tab (Strip.fin n) fun i => tab (Strip.fin n) fun j =>
    test s (fun _ => make K k i j) (fun _ => make K k j i)

theorem draw_time (K : Type) [Field K] (k : Fin n) (s : Bool) :
    (draw K k s).time ≤ 4+n*(8+n*26) := by
  refine (tab_le _ (n:=4+n*26) ?_).trans ?_
  · intro i
    refine (tab_le _ (n:=22) ?_).trans ?_
    · intro j
      simp only [test_time,make_time,ite_self]
      exact le_rfl
    rw [Strip.fin_len]
  rw [Strip.fin_len]
  linarith

def priority (k : Fin n) := tab (Strip.fin n) fun i => do
  let b ← Pulse.equal (Strip.fin n) i k
  test b (fun _ => ref (0:ℕ)) (fun _ => ref 1)

theorem priority_val (k : Fin n) : (priority k).val = height k := by
  ext i
  simp only [priority,tab_val,bind_val,Pulse.equal,test_val,decide_eq_true_eq,ref_val,height]

theorem priority_time (k : Fin n) : (priority k).time ≤ 4+n*11 := by
  refine (tab_le _ (n:=7) ?_).trans ?_
  · intro i
    simp only [bind_time,Pulse.equal,test_time,ref_time,ite_self]
    exact le_rfl
  rw [Strip.fin_len]

end Leaf

end
end FastLDMI.TS2
