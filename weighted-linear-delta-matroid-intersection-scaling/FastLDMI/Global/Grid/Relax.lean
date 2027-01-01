import FastLDMI.Global.Grid.Trail

/-! # A single in-place relaxation and two sweeps -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

def shorten (B : Numeric.Tree T W) (δ : W → ℕ) (e : W) := do
  let l ← Pulse.read B.len e
  let i ← Pulse.read B.src e
  let j ← Pulse.read B.dst e
  let f ← Pulse.read δ i
  let g ← Pulse.read δ j
  let z ← plus f g
  minus l z

theorem shorten_val (B : Numeric.Tree T W) (δ : W → ℕ) (e : W) :
    (shorten B δ e).val = (B.shorten δ).len e := rfl

def one (d : W → ℕ) (x y : W) (k : ℕ) := do
  let a ← Pulse.read d x
  let b ← Pulse.read d y
  let z ← plus b k
  let v ← low a z
  put d x v

/-- The active row is owned by the caller. The inward writes are undone
only by the subsequent outward relaxations along the same edge. -/
def bothWays (B : Numeric.Tree T W) (δ : W → ℕ) :
    List (W × W × W) → (W → ℕ) → Pulse (W → ℕ)
  | [],d => do
    let _ ← ref false
    ref d
  | g::l,d => do
    let _ ← ref true
    let (e,p) ← Pulse.join g.1 g.2
    let v ← Pulse.snd p
    let u ← Pulse.fst p
    let k ← shorten B δ e
    let rest ← ref l
    let y ← one d u v k
    let z ← bothWays B δ l y
    one z v u k

theorem bothWays_cost (B : Numeric.Tree T W) (δ : W → ℕ)
    (p : List (W × W × W)) (d : W → ℕ) :
    (bothWays B δ p d).time ≤ 3+p.length*100 := by
  induction p generalizing d with
  | nil => exact le_rfl
  | cons x l ih =>
    simp only [bothWays,bind_time,bind_val,ref_time,ref_val,Pulse.join,Pulse.fst,Pulse.snd,
      List.length_cons,Nat.succ_mul]
    have h := ih (one d x.2.1 x.2.2 (shorten B δ x.1).val).val
    rw [show (shorten B δ x.1).time = 29 from rfl]
    have f (d : W → ℕ) (u v : W) (n : ℕ) : (one d u v n).time = 22 := rfl
    rw [f,f]
    omega

theorem at_row (d : W → ℕ) (x y : W) (k : ℕ) :
    (one d x y k).val x = min (d x) (d y+k) := Function.update_self .. 

theorem off_row (d : W → ℕ) (x y : W) (k : ℕ) (r : w ≠ x) :
    (one d x y k).val w = d w := Function.update_of_ne r _ _

theorem bothWays_val (B : Numeric.Tree T W) (δ : W → ℕ) (l : List (W × W × W))
    (e u v : W) (d : W → ℕ) :
    let k := (B.shorten δ).len e
    (bothWays B δ ((e,u,v)::l) d).val =
      (one (bothWays B δ l (one d u v k).val).val v u k).val := rfl

end
end FastLDMI.Global.Sweep
