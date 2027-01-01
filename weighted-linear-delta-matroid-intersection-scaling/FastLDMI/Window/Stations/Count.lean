import FastLDMI.Window.Stations.Limits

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

def radius (D : MatrixD V W) (a : W) (j : Option ℕ) (i : V) : Pulse Bool :=
  Pulse.cases j (fun _ => ref true) fun u => do
    let r ← Pulse.read D i
    let q ← Pulse.read r a
    let t ← plus u u
    lt q t

theorem radius_ok (D : MatrixD V W) (a : W) (j : Option ℕ) (i : V) :
    (radius D a j i).val = true ↔ ∀ b, j = some b → D i a < b+b := by
  cases j <;> simp [radius,Pulse.cases,Pulse.read,lt,plus,Pulse.link]

theorem radius_cost (D : MatrixD V W) (a : W) (j : Option ℕ) (i : V) :
    (radius D a j i).time ≤ 18 := by cases j <;> exact Nat.le_of_ble_eq_true rfl

def elements (v : Axis V) := mask v fun _ => ref true

theorem elements_val (v : Axis V) : (elements v).val = univ := by
  ext; simp [elements,mask_val,Axis.mem_bits]

theorem elements_time (v : Axis V) : (elements v).time ≤ 4+v.len*5 :=
  mask_le v (n:=1) (fun _ => le_rfl)

def count (w : Axis W) (v : Axis V) (B : Numeric.Tree T W)
    (D : MatrixD V W) (s : Finset V) (a : W) : Pulse ℕ := do
  let u ← invoke (limits B a w.indices)
  countOn v s (radius D a u)

theorem count_val (w : Axis W) (v : Axis V) (B : Numeric.Tree T W)
    (D : MatrixD V W) (a : W) : (count w v B D univ a).val = Distance.size B D a := by
  simp only [count,bind_val,invoke_val,(limits_ok B a w.indices).1,countOn_val,
    Distance.size,reach]
  congr 1
  ext
  simp only [Finset.mem_filter,radius_ok,near_iff w]

theorem count_time (w : Axis W) (v : Axis V) (B : Numeric.Tree T W)
    (D : MatrixD V W) (s : Finset V) (a : W) :
    (count w v B D s a).time ≤ 9+30*w.len+v.len*38 := by
  rw [count,bind_time,invoke_time]
  apply le_trans (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_left (limits_ok _ _ _).2 _) _)
    (countOn_le v s (radius_cost _ _ _)))
  rw [←show w.len = w.indices.length from rfl]
  omega

end Stations

end
end FastLDMI.Gliding
