import FastLDMI.Batched.Fill

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}

def multiply (T : MM.Seed) (g : Rack.Guide V) (R : Fin m → W)
    (Y : Fin k → Term V W K) := do
  let a ← front R Y
  let b ← rear g Y
  invoke (T.run g.len a b)

theorem block_val (h : Kernel T K g.len d b) (p : m ≤ g.len) (e : L.length ≤ d)
    (R : Fin m → W) (i : Fin m) (j : Fin g.len) :
    (multiply T g R L.get).val i j = effects L (R i) (g.keys j) := by
  rw [multiply,bind_val,bind_val,invoke,effects_at]
  dsimp only
  rw [(h.ok p e ..).1]
  rfl

theorem block_le (h : Kernel T K g.len d b) (p : m ≤ g.len) (e : k ≤ d)
    (R : Fin m → W) (Y : Fin k → Term V W K) :
    (multiply T g R Y).time ≤ (80+b)*g.len^2 := by
  have i := e.trans h.small
  have y := h.dim.trans_le h.small
  rw [multiply,bind_time,bind_time,invoke]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right (front_le ..) _)
    (Nat.add_le_add (Nat.add_le_add_right (rear_le ..) _) (Nat.add_le_add_left
      (h.ok p e (front R Y).val (rear g Y).val).2 _)))
  nlinarith

def extend (g : Rack.Guide V) (u : Fin g.len → K) (j : V) := do
  let k ← read g.slot j
  let p ← restrict g.len k.val
  Pulse.cases p (fun _ => ref 0) (fun i => read u i)

theorem extend_get (g : Rack.Guide V) (u : Fin g.len → K)
    {i : Fin g.len} (a : g.slot j = i.castSucc) :
    (extend g u j).val = u i := by
  simp only [extend,bind_val,Pulse.read,a,restrict_val,Fin.val_castSucc,dif_pos i.isLt,Pulse.cases]

theorem extend_le (g : Rack.Guide V) (u : Fin g.len → K) (j : V) :
    (extend g u j).time ≤ 18 := by
  simp only [extend,bind_time,Pulse.read,restrict_time,Pulse.cases_time]
  split <;> simp [Pulse.read]


end
end FastLDMI.Batched
