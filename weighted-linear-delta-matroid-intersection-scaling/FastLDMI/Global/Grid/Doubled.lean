import FastLDMI.Global.Grid.Project

/-! # Executing a whole numerical motion in doubled lengths -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

def lengths (a : Axis W) (δ : W → ℕ) := tab a fun i => do
  let x ← Pulse.read δ i
  plus x x

theorem lengths_val (a : Axis W) (δ : W → ℕ) : (lengths a δ).val = double δ := by
  funext i
  exact (two_mul (δ i)).symm

theorem lengths_time (a : Axis W) (δ : W → ℕ) :
    (lengths a δ).time ≤ 4+a.len*11 :=
  tab_le (n:=7) a (fun _ => le_rfl)

def refresh (a : Axis W) (B : Numeric.Tree T W) := do
  let s ← ref B.verts
  let e ← ref B.edges
  let l ← ref B.src
  let r ← ref B.dst
  let h ← ref B.shade
  let b ← ref B.side
  let p ← ref B.pos
  let x ← ref B.len
  let y ← lengths a x
  ref (Numeric.Tree.mk s e l r h b p y)

theorem refresh_val (a : Axis W) (B : Numeric.Tree T W) :
    (refresh a B).val = twice B := by simp only [refresh,bind_val,ref_val,lengths_val]; rfl

def doubled (a : Axis W) (v : Axis V) (B : Numeric.Tree T W) (seed : T)
    (δ : W → ℕ) (D : MatrixD V W) := do
  let w ← Pulse.read B.pos seed
  let b ← refresh a B
  let t ← lengths a δ
  run a v b w t D

theorem doubled_time (a : Axis W) (v : Axis V) (seed : T) (δ : W → ℕ) (D : MatrixD V W)
    (h : B.Shape) (n : 0 < N) (u : a.len ≤ 2*N) (f : v.len ≤ N) :
    (doubled a v B seed δ D).time ≤ 2000*N^2 := by
  have c := run_time a v (double δ) D (twice_shape h) ((twice_shape h).placed seed) n u f
  have b := lengths_time a δ
  have x : (refresh a B).time ≤ 22+a.len*11 := by
    have := lengths_time a B.len
    simp only [refresh,bind_time,bind_val,ref_time,ref_val]
    omega
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  simp only [doubled,bind_time,bind_val,Pulse.read,refresh_val,lengths_val,twice] at *
  omega

theorem doubled_ok (a : Axis W) (v : Axis V) (seed : T) (δ : W → ℕ) (D : MatrixD V W)
    (h : B.Shape) (z : B.Legal δ) (t : ∀ i, Distance.Label (twice B) (D i)) :
    ∀ i j, j ∈ B.verts → (doubled a v B seed δ D).val i j =
      shift (twice B) (double δ) D i j := by
  simp only [doubled,bind_val,Pulse.read,refresh_val,lengths_val]
  exact run_ok a v (double δ) D (twice_shape h) ((twice_shape h).placed seed) (twice_legal z) t

end
end FastLDMI.Global.Sweep
