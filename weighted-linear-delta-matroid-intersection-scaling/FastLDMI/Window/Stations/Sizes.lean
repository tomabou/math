import FastLDMI.Window.Stations.Count

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Numeric Distance
noncomputable section
namespace Stations
open MM (Result)
open Arms.Dag (steps)
variable {T I V W K : Type} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] [DecidableEq W]
    {B : Numeric.Tree T W} {D : MatrixD V W} {u : Axis T} {v : Axis V} {w : Axis W}
    {P Q : Finset W} {l : Finset T} {i j : V} {a e : W}
    {N n d M b h κ : ℕ} {q r : W → ℕ} {f : W → Option ℕ}
open Pulse

def assess (w : Axis W) (v : Axis V) (u : Axis T) (M : ℕ)
    (B : Numeric.Tree T W) (D : MatrixD V W) (l : Finset T) := do
  let a ← sumOn u l fun _ => ref 1
  let large ← lt (128*M) a
  test large (fun _ => do
    let s ← elements v
    tab w (count w v B D s)) (fun _ => tab w fun _ => ref 0)

theorem assess_val (w : Axis W) (v : Axis V) (u : Axis T) (M : ℕ)
    (B : Numeric.Tree T W) (D : MatrixD V W) (l : Finset T) :
    (assess w v u M B D l).val = if 128*M < l.card then Distance.size B D else fun _ => 0 := by
  simp [assess,sumOn_val,test_val,Pulse.lt,elements_val,tab_val,count_val]

theorem assess_bound (w : Axis W) (v : Axis V) (u : Axis T) (M : ℕ)
    (B : Numeric.Tree T W) (D : MatrixD V W) (l : Finset T) :
    (assess w v u M B D l).time ≤
      30+u.len*17+v.len*5+w.len*(9+30*w.len+v.len*38+4) := by
  have z := sumOn_le u l (f:=fun _ => ref 1) (n:=1) fun _ => le_rfl
  have g := elements_time v
  have y := tab_le w (count_time w v B D (elements v).val)
  have q := tab_le w (p:=fun _ => ref 0) (n:=1) (fun _ => le_rfl)
  simp only [assess,bind_time,test_time,lt]
  split
  · omega
  have a : w.len*5 ≤ w.len*(9+30*w.len+v.len*38+4) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem assess_cost (W : w.len ≤ 2*N) (V : v.len ≤ N) (U : u.len ≤ N)
    (pos : 0 < N) (M : ℕ) (B : Numeric.Tree T _) (D : MatrixD _ _) (l : Finset T) :
    (assess w v u M B D l).time ≤ 300*N^2 := by
  apply le_trans (assess_bound w v u M B D l)
  have a : N ≤ N^2 := Nat.le_self_pow (by decide) _
  apply le_trans (b:=30+N*17+N*5+2*N*(9+30*(2*N)+N*38+4))
  · gcongr
  ring_nf;omega

end Stations

end
end FastLDMI.Gliding
