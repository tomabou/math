import FastLDMI.TS2.Refill.Tips

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Refill

open Compress Projection
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {L : List (Fin m)} {v : Fin m → ℕ}

def divide (a : Axis (Fin m)) (G : Matrix (Fin m) (Fin m) K) (i j : Fin m) := do
  let d ← cell G i i
  let x ← Pulse.finv d
  let v ← cell G i j
  let h ← Pulse.fmul x v
  let b ← Pulse.equal a i j
  test b (fun _ => Pulse.fsub h 1) (fun _ => ref h)

theorem divide_time (a : Axis (Fin m)) (G : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (divide a G i j).time ≤ 37 := by
  simp only [divide,bind_time,cell_time,Pulse.fmul,Pulse.equal,test_time,Pulse.fsub,ref_time]
  have := Pulse.finv_le (cell G i i).val
  split <;> omega

theorem divide_val (a : Axis (Fin m)) (G : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    (divide a G i j).val = normalized G i j := by
  simp [divide,normalized,cell_val,Pulse.finv_val,Pulse.fmul,Pulse.equal,test_val,
    Pulse.fsub,Star.unitVec,Pi.single_apply,eq_comm]
  split <;> simp

def normalize (a : Axis (Fin m)) (G : Matrix (Fin m) (Fin m) K) := fill a a (divide a G)

theorem normalize_time (a : Axis (Fin m)) (G : Matrix (Fin m) (Fin m) K) :
    (normalize a G).time ≤ 6+m*(8+m*41) := by
  refine (fill_time _ _ (divide_time a G)).trans ?_
  rw [Axis.length_eq,Fintype.card_fin]

theorem normalize_val (a : Axis (Fin m)) (G : Matrix (Fin m) (Fin m) K) :
    (normalize a G).val = normalized G := by
  ext i j
  exact divide_val ..

end Refill

end
end FastLDMI.TS2
